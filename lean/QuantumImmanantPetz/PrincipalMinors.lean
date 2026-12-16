module

public import QuantumImmanantPetz.PhasedPermanent

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

open Equiv.Perm

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Pasting identity rows outside the principal set gives a block triangular
matrix with the desired principal minor as its determinant. -/
def retainRows (M : Matrix I I ℂ) (s : Finset I) : Matrix I I ℂ :=
  Matrix.of fun i j => if i ∈ s then M i j else (1 : Matrix I I ℂ) i j

theorem retainRows_det (M : Matrix I I ℂ) (s : Finset I) :
    (retainRows M s).det = (M.submatrix (fun x : s => x.val) (fun x : s => x.val)).det := by
  let p := fun x : I => x ∈ s
  let q := fun x : I => ¬p x
  let N := retainRows M s
  have h₁ : N.toBlock p p = M.submatrix (fun x : s => x.val) (fun x : s => x.val) := by
    ext i j
    exact ite_eq_left i.property
  have h₂ : N.toBlock q p = 0 := by
    ext i j
    have h : i.val ≠ j.val := fun e => i.property (e.symm ▸ j.property)
    rw [Matrix.toBlock_apply]
    change retainRows M s i.val j.val = _
    rw [retainRows,Matrix.of_apply,ite_eq_right i.property,Matrix.one_apply,ite_eq_right h,
      Matrix.zero_apply]
  have h₃ : N.toBlock q q = 1 := by
    ext i j
    change retainRows M s i.val j.val = _
    rw [retainRows,Matrix.of_apply,ite_eq_right i.property,Matrix.one_apply,Matrix.one_apply]
    simp only [Subtype.val_inj]
  change N.det = _
  rw [Matrix.det_toBlock N p, h₂, h₃]
  trans ((N.toBlock p p).det * (1 : Matrix {i // ¬p i} {i // ¬p i} ℂ).det)
  · convert Matrix.det_fromBlocks_zero₂₁ (N.toBlock p p) (N.toBlock p (fun i => ¬p i)) 1
  · rw [Matrix.det_one, mul_one]
    convert congrArg Matrix.det h₁

theorem principal_det (M : Matrix I I ℂ) (s : Finset I) :
    principalSum true M s = (retainRows M s).det := by
  rw [← (principal_full _).2,principalSum,principalSum]
  have e : pinnedPerms (univ : Finset I) = univ := by
    ext g
    rw [pinned_iff]
    exact iff_of_true (subset_univ _) (mem_univ _)
  rw [e]
  calc
    _ = ∑ g ∈ pinnedPerms s, cycleTerm true (retainRows M s) univ g := by
      refine sum_congr rfl fun g hg => ?_
      unfold cycleTerm
      apply congrArg (parityWeight true g * ·)
      calc
        _ = ∏ i ∈ s, retainRows M s i (g i) :=
          prod_congr rfl fun i hi => (ite_eq_left hi).symm
        _ = _ := by
          refine prod_subset (subset_univ _) fun i _ hi => ?_
          have hf := notMem_support.mp (fun h => hi (pinned_iff.mp hg h))
          rw [hf,retainRows,Matrix.of_apply,ite_eq_right hi,Matrix.one_apply_eq]
    _ = _ := by
      refine sum_subset (subset_univ _) fun g _ hg => ?_
      rw [pinned_iff] at hg
      obtain ⟨i,hi,hn⟩ := not_subset.mp hg
      have hs : retainRows M s i (g i) = 0 := by
        rw [retainRows,Matrix.of_apply,ite_eq_right hn,Matrix.one_apply,
          ite_eq_right (mem_support.mp hi).symm]
      rw [cycleTerm,prod_eq_zero (mem_univ i) hs,mul_zero]

theorem principal_pos {M : Matrix I I ℂ} (h : M.PosDef) (s : Finset I) :
    0 < (principalSum true M s).re := by
  rw [principal_det,retainRows_det]
  have hp := h.submatrix (show Function.Injective (fun x : s => x.val) from Subtype.val_injective)
  have hn := ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit).ne_zero
  exact (Complex.pos_iff.mp (lt_of_le_of_ne hp.posSemidef.det_nonneg (Ne.symm hn))).1

end QuantumImmanantPetz
