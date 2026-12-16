module

public import QuantumImmanantPetz.Recovery

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! A positive vector strictly decreased by a nonnegative matrix gives
a finite certificate for the interior of the reciprocal determinant.
The minimum principle below also handles reducible matrices. -/

variable {I : Type} [Fintype I] {A B : Matrix I I ℝ} {v : I → ℝ}

def inside (B : Matrix I I ℝ) (v : I → ℝ) : Prop :=
  (∀ i, 0 < v i) ∧ ∀ i, (∑ j, B i j * v j) < v i

theorem inside_smaller (hab : ∀ i j, A i j ≤ B i j) (hv : inside B v) : inside A v :=
  ⟨hv.1, fun i => lt_of_le_of_lt
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hab i j) (hv.1 j).le) (hv.2 i)⟩

variable [DecidableEq I]

theorem minimum_principle (hb : ∀ i j, 0 ≤ B i j) (hv : inside B v)
    (x : I → ℝ) (hx : ∀ i, 0 ≤ ((1-B) *ᵥ x) i) (k : I) : 0 ≤ x k := by
  by_contra! hk
  obtain ⟨i, _, hi⟩ := exists_min_image univ (fun j => x j / v j) ⟨k,mem_univ k⟩
  let m := x i / v i
  have hm : m < 0 := (hi k (mem_univ k)).trans_lt (div_neg_of_neg_of_pos hk (hv.1 k))
  have e : m * v i = x i := div_mul_cancel₀ _ (hv.1 i).ne'
  have hl : x i < ∑ j, B i j * x j := by
    calc
      x i = m * v i := e.symm
      _ < m * ∑ j, B i j * v j := mul_lt_mul_of_neg_left (hv.2 i) hm
      _ ≤ _ := by
        rw [mul_sum]
        refine sum_le_sum fun j _ => ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (hv.1 j)).mp (hi j (mem_univ j))) (hb i j)
  have he := hx i
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at he
  exact hl.not_ge (sub_nonneg.mp he)

theorem inside_unit (hb : ∀ i j, 0 ≤ B i j) (hv : inside B v) : IsUnit (1-B).det := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  obtain ⟨x,hx,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply hx
  funext i
  have hl := minimum_principle hb hv x (fun k => by rw [he]; exact le_rfl) i
  have hr := minimum_principle hb hv (-x) (fun k => by
    rw [Matrix.mulVec_neg,he,neg_zero]
    exact le_rfl) i
  exact le_antisymm (neg_nonneg.mp hr) hl

theorem inverse_nonneg (hb : ∀ i j, 0 ≤ B i j) (hv : inside B v) (i j : I) :
    0 ≤ (1-B)⁻¹ i j := by
  apply minimum_principle hb hv (fun k => (1-B)⁻¹ k j) _ i
  intro k
  change 0 ≤ ((1-B) * (1-B)⁻¹) k j
  rw [Matrix.mul_nonsing_inv _ (inside_unit hb hv), Matrix.one_apply]
  split <;> norm_num

theorem inverse_entry (hb : ∀ i j, 0 ≤ B i j) (hv : inside B v) (i j : I) :
    B i j ≤ (1-B)⁻¹ i j := by
  let M := (1-B)⁻¹
  have e : M - B*M = 1 := by
    have h := Matrix.mul_nonsing_inv (1-B) (inside_unit hb hv)
    rwa [Matrix.sub_mul, Matrix.one_mul] at h
  have f (k l : I) : M k l - (∑ t, B k t * M t l) = (1 : Matrix I I ℝ) k l :=
    congrFun (congrFun e k) l
  have u (k l t : I) : 0 ≤ B k t * M t l := mul_nonneg (hb k t) (inverse_nonneg hb hv t l)
  have hj : 1 ≤ M j j := by
    have h := f j j
    rw [Matrix.one_apply_eq] at h
    exact h.ge.trans (sub_le_self _ (sum_nonneg fun t _ => u j j t))
  have h₀ : 0 ≤ (1 : Matrix I I ℝ) i j := by
    rw [Matrix.one_apply]
    split <;> norm_num
  exact (le_mul_of_one_le_right (hb i j) hj).trans
    ((single_le_sum (fun t _ => u i j t) (mem_univ j)).trans
      (sub_nonneg.mp (h₀.trans_eq (f i j).symm)))

theorem row_ratio (hb : ∀ i j, 0 ≤ B i j) (hv : inside B v) (i : I)
    (he : ∀ k, k ≠ i → ∀ j, A k j = B k j) :
    (1-A).det = (1 + ∑ j, (B i j - A i j) * (1-B)⁻¹ j i) * (1-B).det := by
  let C := (1-A)*(1-B)⁻¹
  have hC : C*(1-B) = 1-A := by
    unfold C
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (inside_unit hb hv), Matrix.mul_one]
  have eq : (1-B).updateRow i (∑ k, C i k • (1-B) k) = 1-A := by
    ext k j
    by_cases h : k = i
    · subst k
      rw [Matrix.updateRow_self, Finset.sum_apply]
      exact congrFun (congrFun hC i) j
    · rw [Matrix.updateRow_ne h, Matrix.sub_apply, Matrix.sub_apply, he k h j]
  have hd : C i i = 1 + ∑ j, (B i j - A i j) * (1-B)⁻¹ j i := by
    have e : C = 1 + (B-A)*(1-B)⁻¹ := by
      unfold C
      rw [show 1-A = (1-B)+(B-A) by abel, Matrix.add_mul,
        Matrix.mul_nonsing_inv _ (inside_unit hb hv)]
    rw [e, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply]
    rfl
  have h := Matrix.det_updateRow_sum (1-B) i (C i)
  rw [eq, smul_eq_mul, hd] at h
  exact h

end QuantumImmanantPetz
