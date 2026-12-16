module

public import QuantumImmanantPetz.PhasedDeterminant
public import QuantumImmanantPetz.Increase

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The covariance and the Hermitian test matrix at a positive diagonal
argument. A phase of zero encodes an omitted pair. -/

variable {I : Type} [Fintype I] [DecidableEq I]
    {u : Matrix I I ℂ} {A B : Matrix I I ℝ} {b : ℝ} {z : I → ℝ}

def covariance (u : Matrix I I ℂ) (A : Matrix I I ℝ) :=
  phaseMatrix (fun _ => 1) 1 u A

def rescaleEdges (z : I → ℝ) (A : Matrix I I ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => (Real.sqrt (z i)*Real.sqrt (z j))*A i j

def gaussianTest (b : ℝ) (z : I → ℝ) (u : Matrix I I ℂ) (A : Matrix I I ℝ) :=
  let D := Matrix.diagonal (fun i => (Real.sqrt (z i) : ℂ))
  (1 : Matrix I I ℂ) - (b:ℂ) • (D * covariance u A * D)

omit [Fintype I] [DecidableEq I] in
theorem rescale_symm (z : I → ℝ) (h : A.IsSymm) : (rescaleEdges z A).IsSymm := by
  ext i j
  change Real.sqrt (z j)*Real.sqrt (z i)*A j i = Real.sqrt (z i)*Real.sqrt (z j)*A i j
  rw [h.apply,mul_comm (Real.sqrt (z j))]

theorem gaussian_form (hz : ∀ i, 0 < z i) (b : ℝ) (u : Matrix I I ℂ) (A : Matrix I I ℝ) :
    gaussianTest b z u A =
      phaseMatrix (fun i => 1-b*z i) (-b) u (rescaleEdges z A) := by
  ext i j
  simp only [gaussianTest,Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_diagonal,
    Matrix.diagonal_mul,smul_eq_mul,covariance,phaseMatrix,Matrix.of_apply,Matrix.one_apply]
  by_cases h : i = j
  · subst j
    simp only [↓reduceIte,Complex.ofReal_one,mul_one,Complex.ofReal_sub,Complex.ofReal_mul]
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (hz i).le]
  · simp only [ite_eq_right h,rescaleEdges,Matrix.of_apply]
    push_cast
    ring

theorem gaussian_growth (hu : u.IsHermitian) (hp : phaseCondition b u)
    (hA : A.IsSymm) (hB : B.IsSymm) (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j)
    (hz : ∀ i, 0 < z i) (hb : b ≠ 0)
    (hP : (gaussianTest b z u A).PosDef) (hQ : (gaussianTest b z u B).PosDef) :
    (gaussianTest b z u A).det.re⁻¹ ≤ (gaussianTest b z u B).det.re⁻¹ ∧
      ∀ i j, i ≠ j → u i j ≠ 0 → A i j < B i j →
        (gaussianTest b z u A).det.re⁻¹ < (gaussianTest b z u B).det.re⁻¹ := by
  have h (i j : I) : 0 < Real.sqrt (z i)*Real.sqrt (z j) :=
    mul_pos (Real.sqrt_pos.2 (hz i)) (Real.sqrt_pos.2 (hz j))
  have h₀ (i j : I) : 0 ≤ rescaleEdges z A i j := mul_nonneg (h i j).le (ha i j)
  have h₁ (i j : I) : rescaleEdges z A i j ≤ rescaleEdges z B i j :=
    mul_le_mul_of_nonneg_left (hab i j) (h i j).le
  rw [gaussian_form hz] at hP hQ
  rw [gaussian_form hz,gaussian_form hz]
  exact ⟨phase_det_monotone hu hp h₀ h₁ hP hQ,fun i j hij he hc =>
    phase_det_edge hu hp hb (rescale_symm z hA) (rescale_symm z hB) h₀ h₁ hP hQ hij he
      (mul_lt_mul_of_pos_left hc (h i j))⟩

theorem covariance_growth (hu : u.IsHermitian) (hp : phaseCondition 1 u)
    (hA : A.IsSymm) (hB : B.IsSymm) (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j) :
    (covariance u A).permanent.re ≤ (covariance u B).permanent.re ∧
      ∀ i j, i ≠ j → u i j ≠ 0 → A i j < B i j →
        (covariance u A).permanent.re < (covariance u B).permanent.re := by
  have m := (phasePermanent_growth hu hp hA hB ha hab univ).2
  have h := (sum_nonneg fun c hc => sub_nonneg.mpr
    (cycle_mass_bounds hu hp ha hab (mem_filter.mp hc).2.isCycle).2).trans m
  rw [phasePermanent,phasePermanent,(principal_full _).1,(principal_full _).1] at h
  refine ⟨sub_nonneg.mp h,fun i j hij he hc => sub_pos.mp ?_⟩
  exact (mul_pos (Complex.normSq_pos.mpr he) (sub_pos.mpr
    (pow_lt_pow_left₀ hc (ha i j) (by decide : (2:ℕ) ≠ 0)))).trans_le
      (phase_permanent_edge hu hp hA hB ha hab hij)

end QuantumImmanantPetz
