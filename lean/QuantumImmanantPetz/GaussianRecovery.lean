module

public import QuantumImmanantPetz.GaussianTests

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {I X Y E : Type} [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    {ρ : I → Matrix X X ℂ} {V : E → Matrix Y X ℂ} {u : Matrix I I ℂ}

theorem observed_exact (x : X) (hr : ∀ i, (ρ i).PosSemidef) (hv : TP V)
    (f : Matrix I I ℝ → ℝ)
    (h : ∀ i j, i ≠ j → u i j ≠ 0 →
      quantumArray (1/2) ρ i j < quantumArray (1/2) (outputs V ρ) i j →
      f (quantumArray (1/2) ρ) < f (quantumArray (1/2) (outputs V ρ)))
    (ho : ∀ i j, u i j = 0 → quantumArray (1/2) ρ i j = quantumArray (1/2) (outputs V ρ) i j) :
    f (quantumArray (1/2) ρ) = f (quantumArray (1/2) (outputs V ρ)) ↔
    ∃ R : E ⊕ Y → Matrix X Y ℂ, TP R ∧ ∀ i, push R (push V (ρ i)) = ρ i := by
  have hm : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  constructor
  · intro he
    apply quantum_decoder x hr hv hm
    ext i j
    by_cases hij : i = j
    · subst j
      change qOverlap (1/2) (ρ i) (ρ i) = qOverlap (1/2) (push V (ρ i)) (push V (ρ i))
      rw [qOverlap_self (hr i),qOverlap_self (push_psd V (hr i)),push_trace hv]
    by_cases he' : u i j = 0
    · exact ho i j he'
    exact (quantum_dpi (hr i) (hr j) hv hm).eq_or_lt.resolve_right
      (fun hl => (h i j hij he' hl).ne he)
  · rintro ⟨R,hR,he⟩
    exact congrArg f (quantum_converse hr hv hR he hm)

theorem phased_optical_exact (x : X) (hr : ∀ i, (ρ i).PosSemidef) (hv : TP V)
    (hu : u.IsHermitian) (hp : phaseCondition 1 u)
    (ho : ∀ i j, u i j = 0 → quantumArray (1/2) ρ i j = quantumArray (1/2) (outputs V ρ) i j) :
    let A := quantumArray (1/2) ρ
    let B := quantumArray (1/2) (outputs V ρ)
    (covariance u A).permanent.re ≤ (covariance u B).permanent.re ∧
    ((covariance u A).permanent.re = (covariance u B).permanent.re ↔
      ∃ R : E ⊕ Y → Matrix X Y ℂ, TP R ∧ ∀ i, push R (push V (ρ i)) = ρ i) := by
  intro A B
  have hA : A.IsSymm := Matrix.ext fun i j => midpoint_symmetric ρ j i
  have hB : B.IsSymm := Matrix.ext fun i j => midpoint_symmetric (outputs V ρ) j i
  have h := covariance_growth hu hp hA hB (fun i j => qOverlap_nonneg (hr i) (hr j) _)
    (fun i j => quantum_dpi (hr i) (hr j) hv (by norm_num))
  exact ⟨h.1,observed_exact x hr hv (fun M => (covariance u M).permanent.re) h.2 ho⟩

theorem gaussian_exact (x : X) (hr : ∀ i, (ρ i).PosSemidef) (hv : TP V)
    (hu : u.IsHermitian) {b : ℝ} (hb : b ≠ 0) (hp : phaseCondition b u)
    {z : I → ℝ} (hz : ∀ i, 0 < z i)
    (ho : ∀ i j, u i j = 0 → quantumArray (1/2) ρ i j = quantumArray (1/2) (outputs V ρ) i j)
    (hP : (gaussianTest b z u (quantumArray (1/2) ρ)).PosDef)
    (hQ : (gaussianTest b z u (quantumArray (1/2) (outputs V ρ))).PosDef) :
    let A := quantumArray (1/2) ρ
    let B := quantumArray (1/2) (outputs V ρ)
    (gaussianTest b z u A).det.re⁻¹ ≤ (gaussianTest b z u B).det.re⁻¹ ∧
    ((gaussianTest b z u A).det.re⁻¹ = (gaussianTest b z u B).det.re⁻¹ ↔
      ∃ R : E ⊕ Y → Matrix X Y ℂ, TP R ∧ ∀ i, push R (push V (ρ i)) = ρ i) := by
  intro A B
  have hA : A.IsSymm := Matrix.ext fun i j => midpoint_symmetric ρ j i
  have hB : B.IsSymm := Matrix.ext fun i j => midpoint_symmetric (outputs V ρ) j i
  have h := gaussian_growth hu hp hA hB (fun i j => qOverlap_nonneg (hr i) (hr j) _)
    (fun i j => quantum_dpi (hr i) (hr j) hv (by norm_num)) hz hb hP hQ
  exact ⟨h.1,observed_exact x hr hv (fun M => (gaussianTest b z u M).det.re⁻¹) h.2 ho⟩

end QuantumImmanantPetz
