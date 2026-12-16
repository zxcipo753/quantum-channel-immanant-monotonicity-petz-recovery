module

public import QuantumImmanantPetz.Interior

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Replacing one row at a time gives a product of real factors at least
one. An increased entry with a positive reverse entry gives a strict
factor, even if the reverse entry in the original array was zero. -/

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I ℝ} {v : I → ℝ}

theorem det_ratio_rows (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j)
    (hv : inside B v) (s : Finset I) (he : ∀ k, k ∉ s → ∀ j, A k j = B k j) :
    ∃ q : ℝ, 1 ≤ q ∧ (1-A).det = q * (1-B).det := by
  induction s using Finset.induction_on generalizing B with
  | empty =>
    have e := Matrix.ext (fun i j => he i (notMem_empty _) j)
    exact ⟨1, le_rfl, by rw [e,one_mul]⟩
  | insert i s _ ih =>
    let C := B.updateRow i (A i)
    have h₁ (k j : I) : A k j ≤ C k j := by
      unfold C
      by_cases h : k = i
      · subst k
        simp
      · rw [Matrix.updateRow_ne h]
        exact hab k j
    have h₂ (k j : I) : C k j ≤ B k j := by
      unfold C
      by_cases h : k = i
      · subst k
        rw [Matrix.updateRow_self]
        exact hab i j
      · simp [h]
    have h₃ (k : I) (hk : k ∉ s) (j : I) : A k j = C k j := by
      unfold C
      by_cases h : k = i
      · subst k
        simp
      · rw [Matrix.updateRow_ne h]
        exact he k (by simp [h,hk]) j
    obtain ⟨q,hq,eq⟩ := ih h₁ (inside_smaller h₂ hv) h₃
    have hb (k j : I) := (ha k j).trans (hab k j)
    have h₄ := row_ratio (A := C) hb hv i (fun k hk j => by
      unfold C
      rw [Matrix.updateRow_ne hk])
    refine ⟨q * (1 + ∑ j, (B i j - C i j) * (1-B)⁻¹ j i), one_le_mul_of_one_le_of_one_le hq
      (le_add_of_nonneg_right (sum_nonneg fun j _ =>
        mul_nonneg (sub_nonneg.mpr (h₂ i j)) (inverse_nonneg hb hv j i))), ?_⟩
    rw [eq,h₄,mul_assoc]

theorem det_ratio (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j)
    (hv : inside B v) : ∃ q : ℝ, 1 ≤ q ∧ (1-A).det = q * (1-B).det :=
  det_ratio_rows ha hab hv univ (fun i hi => False.elim (hi (mem_univ i)))

theorem inside_det_pos (hb : ∀ i j, 0 ≤ B i j) (hv : inside B v) : 0 < (1-B).det := by
  obtain ⟨q,hq,eq⟩ := det_ratio (A := 0) (fun _ _ => le_rfl) hb hv
  rw [sub_zero, Matrix.det_one] at eq
  exact pos_of_mul_pos_right (by rw [← eq]; exact zero_lt_one : 0 < q * (1-B).det) (zero_le_one.trans hq)

theorem det_decreasing (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j)
    (hv : inside B v) : (1-B).det ≤ (1-A).det := by
  obtain ⟨q,hq,eq⟩ := det_ratio ha hab hv
  rw [eq]
  exact le_mul_of_one_le_left (inside_det_pos (fun i j => (ha i j).trans (hab i j)) hv).le hq

theorem reciprocal_rigid (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j)
    (hv : inside B v) (hs : ∀ i j, 0 < B i j → 0 < B j i) :
    (1-A).det⁻¹ = (1-B).det⁻¹ ↔ A = B := by
  rw [inv_inj]
  refine ⟨fun he => Matrix.ext fun i j => ?_, fun e => by rw [e]⟩
  by_contra h
  have hlt := (hab i j).lt_of_ne h
  have hb (k l : I) := (ha k l).trans (hab k l)
  let C := B.updateRow i (A i)
  have h₁ (k l : I) : A k l ≤ C k l := by
    unfold C
    by_cases hk : k = i
    · subst k
      simp
    · rw [Matrix.updateRow_ne hk]
      exact hab k l
  have h₂ (k l : I) : C k l ≤ B k l := by
    unfold C
    by_cases hk : k = i
    · subst k
      rw [Matrix.updateRow_self]
      exact hab i l
    · simp [hk]
  have hc := det_decreasing ha h₁ (inside_smaller h₂ hv)
  rw [he, row_ratio (A := C) hb hv i (fun k hk l => by
    unfold C
    rw [Matrix.updateRow_ne hk])] at hc
  have hp : 0 < ∑ l, (B i l - C i l) * (1-B)⁻¹ l i := by
    apply (sum_pos_iff_of_nonneg (fun l _ =>
      mul_nonneg (sub_nonneg.mpr (h₂ i l)) (inverse_nonneg hb hv l i))).mpr
    refine ⟨j,mem_univ _,?_⟩
    unfold C
    rw [Matrix.updateRow_self]
    exact mul_pos (sub_pos.mpr hlt)
      ((hs i j ((ha i j).trans_lt hlt)).trans_le (inverse_entry hb hv j i))
  exact hc.not_gt (lt_mul_of_one_lt_left (inside_det_pos hb hv) (lt_add_of_pos_right _ hp))

theorem interior_point (hb : ∀ i j, 0 ≤ B i j) :
    ∃ z v : I → ℝ, (∀ i, 0 < z i) ∧ inside (Matrix.diagonal z * B) v := by
  let z := fun i => (1 + ∑ j, B i j)⁻¹
  have hp (i : I) : 0 < 1 + ∑ j, B i j :=
    add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => hb i _)
  refine ⟨z,fun _ => 1,fun i => inv_pos.mpr (hp i),fun _ => zero_lt_one,fun i => ?_⟩
  simp only [Matrix.diagonal_mul, mul_one, ← mul_sum]
  exact (inv_mul_lt_iff₀ (hp i)).mpr (by rw [mul_one]; exact lt_add_of_pos_left _ zero_lt_one)

variable {X Y E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    {ρ : I → Matrix X X ℂ} {V : E → Matrix Y X ℂ} {a : ℝ}

theorem determinant_decoder (x : X) (hr : ∀ i, (ρ i).PosSemidef) (hv : TP V)
    (h : a ∈ Set.Ioo (0:ℝ) 1) {z : I → ℝ} (hz : ∀ i, 0 < z i)
    (hi : inside (Matrix.diagonal z * quantumArray a (outputs V ρ)) v) :
    (1 - Matrix.diagonal z * quantumArray a ρ).det⁻¹ =
      (1 - Matrix.diagonal z * quantumArray a (outputs V ρ)).det⁻¹ ↔
      ∃ R : E ⊕ Y → Matrix X Y ℂ, TP R ∧ ∀ i, push R (push V (ρ i)) = ρ i := by
  let M := Matrix.diagonal z * quantumArray a ρ
  let N := Matrix.diagonal z * quantumArray a (outputs V ρ)
  have hm (i j : I) : 0 ≤ M i j := by
    unfold M
    rw [Matrix.diagonal_mul]
    exact mul_nonneg (hz i).le (qOverlap_nonneg (hr i) (hr j) a)
  have hn (i j : I) : M i j ≤ N i j := by
    unfold M N
    rw [Matrix.diagonal_mul, Matrix.diagonal_mul]
    exact mul_le_mul_of_nonneg_left (quantum_dpi (hr i) (hr j) hv h) (hz i).le
  have hs (i j : I) : 0 < N i j → 0 < N j i := by
    unfold N
    rw [Matrix.diagonal_mul, Matrix.diagonal_mul, mul_pos_iff_of_pos_left (hz i),
      mul_pos_iff_of_pos_left (hz j)]
    exact qOverlap_reverse h (push_psd V (hr i)) (push_psd V (hr j))
  constructor
  · intro e
    have eq := (reciprocal_rigid hm hn hi hs).mp e
    apply quantum_decoder x hr hv h
    ext i j
    have e' := congrFun (congrFun eq i) j
    unfold M N at e'
    rw [Matrix.diagonal_mul, Matrix.diagonal_mul] at e'
    exact mul_left_cancel₀ (hz i).ne' e'
  · rintro ⟨R,hR,e⟩
    rw [quantum_converse hr hv hR e h]

end QuantumImmanantPetz
