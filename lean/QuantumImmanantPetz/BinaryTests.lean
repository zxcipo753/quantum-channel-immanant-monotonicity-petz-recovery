module

public import QuantumImmanantPetz.BinaryAlignment

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Separate the two column errors with a single test on the output.
Their sum is small by polar alignment. A second test, composed with
the separating contraction, controls the difference. -/

variable {Y J : Type} [Fintype Y] [Fintype J]

def corr (P : Matrix Y Y ℂ) (F : Matrix J Y ℂ) (Z : Matrix Y J ℂ) : ℝ :=
  (Pᴴ * (Z*F)).trace.re

theorem corr_cycle (P : Matrix Y Y ℂ) (F : Matrix J Y ℂ) (Z : Matrix Y J ℂ) :
    corr P F Z = (F*Pᴴ*Z).trace.re := by
  rw [corr,← Matrix.mul_assoc,Matrix.trace_mul_cycle]

theorem corr_shift (H P : Matrix Y Y ℂ) (F : Matrix J Y ℂ) (Z : Matrix Y J ℂ) :
    corr (H*P) F Z = corr P F (Hᴴ*Z) := by
  simp only [corr,Matrix.conjTranspose_mul,Matrix.mul_assoc]

variable [DecidableEq Y] [DecidableEq J] {U : Matrix J Y ℂ} {S : Matrix Y Y ℂ}
    {W : Matrix Y (Fin 2 × Y) ℂ} {F : Matrix J (Fin 2 × Y) ℂ} {Z : Matrix Y J ℂ}

theorem corr_total (hu : Uᴴ*U = 1) (he : F*Wᴴ = U*S) (hz : shortMap Z) :
    |corr (cols W 0) (cols F 0) Z + corr (cols W 1) (cols F 1) Z| ≤ traceSize S := by
  have h : contractive (Z*U) := hz.comp (iso_short hu)
  rw [corr_cycle,corr_cycle,← Complex.add_re,← Matrix.trace_add,← Matrix.add_mul,
    ← two_cols,he,Matrix.mul_assoc,Matrix.trace_mul_comm U,Matrix.mul_assoc]
  exact traceSize_test _ h

theorem corr_residual (P : Fin 2 → Matrix Y Y ℂ) (hz : shortMap Z) :
    (|corr (P 0) (cols F 0) Z|+|corr (P 1) (cols F 1) Z|)^2 ≤
      (hs (P 0) + hs (P 1)) * hs F := by
  have h : (∑ i, |corr (P i) (cols F i) Z|)^2 ≤ (∑ i, hs (P i)) * ∑ i, hs (cols F i) := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => hs_nonneg _)
      (fun _ _ => hs_nonneg _) ?_
    intro i _
    rw [sq_abs]
    exact (hs_pair _ _).trans (mul_le_mul_of_nonneg_left (hz.hs_le _) (hs_nonneg _))
  simpa only [Fin.sum_univ_two,hs_two] using h

theorem corr_separate (hu : Uᴴ*U = 1) (he : F*Wᴴ = U*S) (hz : shortMap Z)
    {H : Matrix Y Y ℂ} (hh : contractive H) {d k : ℝ} (hf : hs F ≤ d)
    (hs' : traceSize S ≤ 2*d)
    (hp : hs (cols W 0-H*cols W 0) + hs (cols W 1+H*cols W 1) ≤ 4*k) (i : Fin 2) :
    |corr (cols W i) (cols F i) Z| ≤ 2*d + Real.sqrt (d*k) := by
  let P : Fin 2 → Matrix Y Y ℂ := ![cols W 0-H*cols W 0,cols W 1+H*cols W 1]
  have hp' : hs (P 0)+hs (P 1) ≤ 4*k := hp
  have h₁ := (corr_total hu he hz).trans hs'
  have h₂ := (corr_total hu he ((show shortMap Hᴴ from hh.adjoint).comp hz)).trans hs'
  have hd := (hs_nonneg F).trans hf
  have hk : 0 ≤ k := by linarith only [hp',hs_nonneg (P 0),hs_nonneg (P 1)]
  have h₃ : |corr (P 0) (cols F 0) Z| + |corr (P 1) (cols F 1) Z| ≤
      2 * Real.sqrt (d*k) := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (corr_residual P hz).trans ?_
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hd hk)]
    calc
      _ ≤ 4*k*d := mul_le_mul hp' hf (hs_nonneg _) (by positivity)
      _ = _ := by ring
  have e₀ : corr (P 0) (cols F 0) Z = corr (cols W 0) (cols F 0) Z -
      corr (cols W 0) (cols F 0) (Hᴴ*Z) := by
    rw [← corr_shift]
    change corr (cols W 0-H*cols W 0) _ _ = _
    rw [corr,Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re]
    rfl
  have e₁ : corr (P 1) (cols F 1) Z = corr (cols W 1) (cols F 1) Z +
      corr (cols W 1) (cols F 1) (Hᴴ*Z) := by
    rw [← corr_shift]
    change corr (cols W 1+H*cols W 1) _ _ = _
    rw [corr,Matrix.conjTranspose_add,Matrix.add_mul,Matrix.trace_add,Complex.add_re]
    rfl
  rw [e₀,e₁] at h₃
  have ht {x y r : ℝ} (h : |x| + |y| ≤ r) : |x-y| ≤ r := (abs_sub _ _).trans h
  obtain ⟨h₄,h₅⟩ := abs_le.mp (ht h₃)
  obtain ⟨h₆,h₇⟩ := abs_le.mp h₁
  obtain ⟨h₈,h₉⟩ := abs_le.mp h₂
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> apply abs_le.mpr <;> constructor <;>
    linarith only [h₄,h₅,h₆,h₇,h₈,h₉]

end QuantumImmanantPetz
