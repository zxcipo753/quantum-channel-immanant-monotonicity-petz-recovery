module

public import QuantumImmanantPetz.WeightedInverse

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! A single positive weight controls both the operator norm of
√A T and the Hilbert–Schmidt norm of A T after inverse weighting. -/

variable {X Y J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype J] {A : Matrix X X ℂ} {T : Matrix X Y ℂ} {Z : Matrix Y Y ℂ}

omit [DecidableEq X] [DecidableEq Y] in
theorem hs_zero {M : Matrix X Y ℂ} (h : hs M = 0) : M = 0 := by
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  apply Complex.ext
  · exact h
  · exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self M).trace_nonneg).2.symm

omit [DecidableEq X] in
theorem hs_weighted (M : Matrix X Y ℂ) (N : Matrix Y J ℂ)
    {s : ℝ} (h : (1 - (s:ℂ) • (Mᴴ*M)).PosSemidef) :
    s*hs (M*N) ≤ hs N := by
  have e := psd_trace_re (h.conjTranspose_mul_mul_same N)
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.trace_sub,Complex.sub_re,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul] at e
  rw [hs,hs,Matrix.conjTranspose_mul]
  simpa only [Matrix.mul_assoc] using sub_nonneg.mp e

theorem column_cost (ha : A.PosSemidef) (ht : shortMap T) :
    hs (root A*T) ≤ nuclear (A*T) := by
  have h := nuclear_test (A*T) ht.adjoint
  rw [hs,Matrix.conjTranspose_mul,root_star ha,← Matrix.mul_assoc,Matrix.mul_assoc Tᴴ,
    root_sq ha,Matrix.mul_assoc,Matrix.trace_mul_comm Tᴴ]
  exact (le_abs_self _).trans h

def columnWeight (u : ℝ) (A : Matrix X X ℂ) (T : Matrix X Y ℂ) :=
  (((u / nuclear (A*T) : ℝ):ℂ)) • ((root A*T)ᴴ*(root A*T) + modulus (A*T))

theorem columnWeight_psd {u : ℝ} (hu : 0 ≤ u) (A : Matrix X X ℂ) (T : Matrix X Y ℂ) :
    (columnWeight u A T).PosSemidef :=
  ((Matrix.posSemidef_conjTranspose_mul_self _).add (modulus_psd _)).smul
    (Complex.zero_le_real.mpr (div_nonneg hu (nuclear_nonneg _)))

theorem columnWeight_trace {u : ℝ} (hu : 0 ≤ u) (ha : A.PosSemidef) (ht : shortMap T) :
    (columnWeight u A T).trace.re ≤ 2*u := by
  rw [columnWeight,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul,Matrix.trace_add,
    Complex.add_re]
  change u/nuclear (A*T)*(hs (root A*T)+nuclear (A*T)) ≤ _
  rcases (nuclear_nonneg (A*T)).eq_or_lt with h|h
  · rw [← h,div_zero,zero_mul]
    positivity
  rw [div_mul_eq_mul_div,div_le_iff₀ h]
  linarith only [mul_le_mul_of_nonneg_left (column_cost ha ht) hu]

theorem weight_components {u : ℝ} (hu : 0 ≤ u) (h : (Z-columnWeight u A T).PosSemidef) :
    let s := ((u / nuclear (A*T) : ℝ):ℂ)
    (Z-s • ((root A*T)ᴴ*(root A*T))).PosSemidef ∧
      (Z-s • modulus (A*T)).PosSemidef := by
  intro s
  have hs : 0 ≤ s := Complex.zero_le_real.mpr (div_nonneg hu (nuclear_nonneg _))
  have hl := h.add ((modulus_psd (A*T)).smul hs)
  have hr := h.add ((Matrix.posSemidef_conjTranspose_mul_self (root A*T)).smul hs)
  have e : columnWeight u A T = s • ((root A*T)ᴴ*(root A*T)) + s • modulus (A*T) :=
    smul_add _ _ _
  rw [e,← sub_sub,sub_add_cancel] at hl
  rw [e,add_comm (s • _),← sub_sub,sub_add_cancel] at hr
  exact ⟨hl,hr⟩

theorem weighted_column_left {u : ℝ} (hu : 0 ≤ u) (ha : A.PosSemidef)
    (ht : shortMap T) (hz : Z.PosSemidef) (h : (Z-columnWeight u A T).PosSemidef)
    (N : Matrix Y J ℂ) :
    u * hs (root A*T*invRoot Z*N) ≤ nuclear (A*T)*hs N := by
  rcases (nuclear_nonneg (A*T)).eq_or_lt with e|e
  · have h₁ := hs_zero (le_antisymm ((column_cost ha ht).trans e.ge) (hs_nonneg _))
    rw [h₁,Matrix.zero_mul,Matrix.zero_mul,← e,zero_mul,hs,Matrix.mul_zero,
      Matrix.trace_zero,Complex.zero_re,mul_zero]
  have k := score_bound hz (weight_components hu h).1
  have hh : (root A*T*invRoot Z)ᴴ*(root A*T*invRoot Z) =
      invRoot Z*((root A*T)ᴴ*(root A*T))*invRoot Z := by
    rw [Matrix.conjTranspose_mul,invRoot_star hz]
    simp only [Matrix.mul_assoc]
  rw [← hh] at k
  have m := hs_weighted _ N k
  rw [div_mul_eq_mul_div,div_le_iff₀ e,mul_comm (hs N)] at m
  exact m

theorem weighted_column_right {u : ℝ} (hu : 0 ≤ u) (hz : Z.PosSemidef)
    (h : (Z-columnWeight u A T).PosSemidef) :
    u * hs (invRoot Z*(A*T)ᴴ) ≤ nuclear (A*T)^2 := by
  have e : hs (invRoot Z*(A*T)ᴴ) =
      (invRoot Z*invRoot Z*(modulus (A*T)*modulus (A*T))).trace.re := by
    rw [modulus_sq,hs,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      invRoot_star hz,Matrix.mul_assoc (A*T),Matrix.trace_mul_comm (A*T)]
    simp only [Matrix.mul_assoc]
  rw [e]
  rcases (nuclear_nonneg (A*T)).eq_or_lt with he|he
  · have hp := (modulus_psd (A*T)).trace_nonneg
    have hf : (modulus (A*T)).trace = 0 := Complex.ext he.symm (Complex.nonneg_iff.mp hp).2.symm
    have hm := root_sq (modulus_psd (A*T))
    have hv : root (modulus (A*T)) = 0 := by
      apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      rw [root_star (modulus_psd _),hm,hf]
    rw [hv,Matrix.zero_mul] at hm
    rw [← hm,Matrix.zero_mul,Matrix.mul_zero,Matrix.trace_zero,Complex.zero_re,mul_zero,← he]
    norm_num
  have m := weighted_square hz (modulus_psd (A*T)) (div_nonneg hu he.le) (weight_components hu h).2
  rw [div_mul_eq_mul_div,div_le_iff₀ he] at m
  rw [sq]
  exact m

end QuantumImmanantPetz
