module

public import QuantumImmanantPetz.CommonChannel

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {I X Y E : Type}

def part (M : Matrix (I × Y) (I × Y) ℂ) (i j : I) :=
  M.submatrix (Prod.mk i) (Prod.mk j)

theorem part_star (M : Matrix (I × Y) (I × Y) ℂ) (i j : I) :
    part Mᴴ i j = (part M j i)ᴴ := rfl

theorem part_gram [Fintype X] (M : Matrix X (I × Y) ℂ) (i j : I) :
    part (Mᴴ*M) i j = (cols M i)ᴴ * cols M j := rfl

variable [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]

theorem part_bound {M : Matrix (I × Y) (I × Y) ℂ} (h : (1-Mᴴ*M).PosSemidef) (i j : I) :
    (1-(part M i j)ᴴ*part M i j).PosSemidef := by
  let A := fun k => (part M k j)ᴴ * part M k j
  have he : part (Mᴴ*M) j j = ∑ k, A k := by
    ext u v
    change (Mᴴ*M) (j,u) (j,v) = _
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
    rfl
  have h₁ : (1 - ∑ k, A k).PosSemidef := by
    have hl : part (1-Mᴴ*M) j j = (1 : Matrix Y Y ℂ) - part (Mᴴ*M) j j := by
      have inj : Function.Injective (Prod.mk j : Y → I × Y) := fun _ _ e => congrArg Prod.snd e
      have ho : part (1 : Matrix (I × Y) (I × Y) ℂ) j j = 1 :=
        Matrix.submatrix_one _ inj
      exact congrArg (· - part (Mᴴ*M) j j) ho
    rw [he] at hl
    rw [← hl]
    exact h.submatrix _
  have h₂ : (∑ k ∈ univ.erase i, A k).PosSemidef :=
    Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_conjTranspose_mul_self _
  rw [← add_sum_erase _ A (mem_univ i)] at h₁
  simpa only [← sub_sub, sub_add_cancel] using h₁.add h₂

theorem part_contractive {M : Matrix (I × Y) (I × Y) ℂ} (h : contractive M) (i j : I) :
    contractive (part M i j) := by
  have h' := part_bound h.adjoint.1 j i
  rw [part_star, Matrix.conjTranspose_conjTranspose] at h'
  exact ⟨part_bound h.1 i j, h'⟩

omit [DecidableEq I] [DecidableEq Y] in
theorem part_trace (M S : Matrix (I × Y) (I × Y) ℂ) :
    (M*S).trace.re = ∑ i, ∑ j, (part M i j * part S j i).trace.re := by
  simp_rw [← Complex.re_sum]
  apply congrArg Complex.re
  rw [Matrix.trace, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.trace]
  rw [sum_comm]
  rfl

variable [Fintype X] [DecidableEq X] [Fintype E]
    {V : E → Matrix Y X ℂ} {ρ : I → Matrix X X ℂ}

omit [Fintype I] [DecidableEq I] in
theorem part_residue (V : E → Matrix Y X ℂ) (hr : ∀ i, (ρ i).PosSemidef) (p : I → ℝ) (i j : I) :
    let W := weigh p (blockW V ρ)
    let L := weigh p (blockL V ρ)
    part (Wᴴ*W-Lᴴ*L) i j =
      ((Real.sqrt (p i) * Real.sqrt (p j) : ℝ) : ℂ) • residue V (ρ i) (ρ j) := by
  intro W L
  have hw : (cols (blockW V ρ) i)ᴴ * cols (blockW V ρ) j =
      root (push V (ρ i)) * root (push V (ρ j)) := by
    change (root (push V (ρ i)))ᴴ * root (push V (ρ j)) = _
    rw [root_star (push_psd V (hr i))]
  have hl : (cols (blockL V ρ) i)ᴴ * cols (blockL V ρ) j = push V (root (ρ i) * root (ρ j)) := by
    ext u v
    rw [Matrix.mul_apply, Fintype.sum_prod_type, push, Matrix.sum_apply]
    refine sum_congr rfl fun e _ => ?_
    change ((root (ρ i) * (V e)ᴴ)ᴴ * (root (ρ j) * (V e)ᴴ)) u v = _
    rw [Matrix.conjTranspose_mul, root_star (hr i), Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  change part (Wᴴ*W) i j - part (Lᴴ*L) i j = _
  unfold W L
  rw [part_gram, part_gram, col_product, col_product, hw, hl, ← smul_sub]
  rfl

theorem residue_star (V : E → Matrix Y X ℂ) {A B : Matrix X X ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (residue V A B)ᴴ = residue V B A := by
  rw [residue, residue, Matrix.conjTranspose_sub, push_star, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, root_star (push_psd V ha), root_star (push_psd V hb),
    root_star ha, root_star hb]

def gain (a : ℝ) (V : E → Matrix Y X ℂ) (A B : Matrix X X ℂ) : ℝ :=
  qOverlap a (push V A) (push V B) - qOverlap a A B

theorem both_directions {A B : Matrix X X ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hA : A.trace = 1) (hB : B.trace = 1) (hv : TP V) {a : ℝ} (h : a ∈ Set.Ioo (0:ℝ) 1)
    {U : Matrix Y Y ℂ} (hu : contractive U) :
    (residue V A B * U).trace.re ≤
      transferConst a * Real.sqrt (min (gain a V A B) (gain a V B A)) := by
  apply (le_abs_self _).trans
  rcases le_total (gain a V A B) (gain a V B A) with hle|hle
  · rw [min_eq_left hle]
    exact quantitative_transfer hv ha hb hA hB hu h
  · rw [min_eq_right hle]
    have e := quantitative_transfer hv hb ha hB hA hu.adjoint h
    rw [← residue_star V ha hb, ← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose,
      Complex.star_def, Complex.conj_re, Matrix.trace_mul_comm U] at e
    exact e

end QuantumImmanantPetz
