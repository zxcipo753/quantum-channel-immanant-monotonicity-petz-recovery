module

public import QuantumImmanantPetz.UniformRecovery
public import QuantumImmanantPetz.OrbitCorners

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Every permutation that changes a block crosses the partition
at least twice. This also works when labels are repeated. -/

variable {I : Type} [Fintype I] [DecidableEq I]

theorem second_crossing (f : I → ℝ) (g : Perm I) {i : I} (hi : f i ≠ f (g i)) :
    ∃ j, j ≠ i ∧ f j ≠ f (g j) := by
  by_contra! h
  have e : ∑ j ∈ univ.erase i, f j = ∑ j ∈ univ.erase i, f (g j) :=
    sum_congr rfl fun j hj => h j (mem_erase.mp hj).1
  have he := Equiv.sum_comp g f
  rw [← add_sum_erase univ (fun j => f (g j)) (mem_univ i),
    ← add_sum_erase univ f (mem_univ i), e] at he
  exact hi (add_right_cancel he).symm

theorem block_permanent_bound {A B : Matrix I I ℝ} (p : I → ℝ) {v : ℝ} (hv : 0 ≤ v)
    (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, 0 ≤ B i j) (hu : ∀ i j, B i j ≤ 1)
    (he : ∀ i j, p i = p j → A i j = B i j) (hc : ∀ i j, p i ≠ p j → B i j ≤ v) :
    B.permanent - A.permanent ≤ (Fintype.card I).factorial * v^2 := by
  rw [permanent_sum, permanent_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _ : Perm I, v^2 := by
      refine sum_le_sum fun g _ => ?_
      by_cases h : ∀ i, p i = p (g i)
      · have e : term A g = term B g := prod_congr rfl fun i _ => he i (g i) (h i)
        rw [e, sub_self]
        exact sq_nonneg _
      push Not at h
      obtain ⟨i,hi⟩ := h
      obtain ⟨j,hij,hj⟩ := second_crossing p g hi
      apply (sub_le_self _ (term_nonneg ha g)).trans
      rw [term,← mul_prod_erase _ _ (mem_univ i),
        ← mul_prod_erase _ _ (mem_erase.mpr ⟨hij,mem_univ j⟩),← mul_assoc,pow_two]
      exact (mul_le_of_le_one_right (mul_nonneg (hb _ _) (hb _ _))
        (prod_le_one₀ (fun _ _ => hb _ _) (fun _ _ => hu _ _))).trans
        (mul_le_mul (hc i _ hi) (hc j _ hj) (hb _ _) hv)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]

def flagIndex : Fin 4 → ℝ := ![0,0,1,1]

def flagged (x y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,x,y,y; x,1,y,y; y,y,1,x; y,y,x,1]

theorem flag_entry {x y : ℝ} (i j : Fin 4) :
    (flagIndex i = flagIndex j → flagged x 0 i j = flagged x y i j) ∧
    (flagIndex i ≠ flagIndex j → flagged x y i j = y) := by
  fin_cases i <;> fin_cases j <;> norm_num [flagIndex,flagged]

theorem flag_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    4*y^2 ≤ (flagged x y).permanent - (flagged x 0).permanent := by
  have hp (i j : Fin 4) : 0 ≤ flagged x 0 i j := by
    fin_cases i <;> fin_cases j <;> norm_num [flagged] <;> exact hx
  have hm (i j : Fin 4) : flagged x 0 i j ≤ flagged x y i j := by
    fin_cases i <;> fin_cases j <;> norm_num [flagged] <;> exact hy
  have hd (b : ℝ) (i : Fin 4) : flagged x b i i = 1 := by fin_cases i <;> rfl
  have h := total_loss hp hm (hd 0) (hd y)
  have e : ∑ p ∈ arrows (Fin 4), pairLoss (flagged x 0) (flagged x y) p.1 p.2 = 8*y^2 := by
    rw [arrows, sum_filter, Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_four,flagged,pairLoss]
    ring
  rw [e] at h
  linarith only [h]

end QuantumImmanantPetz
