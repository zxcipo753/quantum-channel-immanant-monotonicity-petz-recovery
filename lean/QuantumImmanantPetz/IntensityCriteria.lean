module

public import QuantumImmanantPetz.PhotonCounts

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder


/-! The universal comparisons stated directly as Gaussian expectations.
No finiteness assumption on the inverse moment is needed. -/

variable {I : Type} [Fintype I] [DecidableEq I]
  {u : Matrix I I ℂ} {b : ℝ} {s : I → ℝ}

omit [Fintype I] in
theorem observation_congr {r t : Matrix I I ℝ → Matrix I I ℝ → Prop}
    (h : ∀ A B, (covariance u A).PosSemidef → (covariance u B).PosSemidef →
      (r A B ↔ t A B)) :
    universalObservation u r ↔ universalObservation u t := by
  constructor
  · intro g X Y E _ _ _ _ _ ρ V hr ht hv A B ha hb
    exact (h A B ha hb).mp (g X Y E ρ V hr ht hv ha hb)
  · intro g X Y E _ _ _ _ _ ρ V hr ht hv A B ha hb
    exact (h A B ha hb).mpr (g X Y E ρ V hr ht hv ha hb)

theorem intensity_phase (hu : u.IsHermitian) (hb : b = 1 ∨ b = -1) :
    (∀ z : I → ℝ, (∀ i, 0 < z i) →
      universalObservation u (fun A B =>
        (gaussianTest b z u A).PosDef → (gaussianTest b z u B).PosDef →
        intensityTransform b z (covariance u A) ≤ intensityTransform b z (covariance u B))) ↔
      phaseCondition b u := by
  rw [← gaussian_phase_iff hu hb,universalGaussian]
  refine forall_congr' fun z => forall_congr' fun hz => observation_congr ?_
  intro A B ha hc
  refine forall_congr' fun hA => forall_congr' fun hB => ?_
  rw [gaussian_expectation ha (fun i => (hz i).le) hb hA,
    gaussian_expectation hc (fun i => (hz i).le) hb hB]

theorem positive_moment_phase (hu : u.IsHermitian) :
    (∀ (J : Type) [Fintype J] [DecidableEq J] (f : J → I),
      universalObservation u (fun A B =>
        intensityMoment f (covariance u A) ≤ intensityMoment f (covariance u B))) ↔
      phaseCondition 1 u := by
  rw [← moments_phase_iff hu,universalMoments]
  refine forall_congr' ?_
  intro J
  refine forall_congr' ?_
  intro iJ
  refine forall_congr' ?_
  intro dJ
  refine forall_congr' fun f => observation_congr ?_
  intro A B ha hb
  rw [gaussian_repetition f ha,gaussian_repetition f hb]

theorem negative_moment_phase (hu : u.IsHermitian) (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) 1) :
    universalObservation u (fun A B =>
      intensityInverseMoment s (covariance u A) ≤ intensityInverseMoment s (covariance u B)) ↔
      phaseCondition (-1) u := by
  rw [← inverse_phase_iff hu hs,universalInverse]
  apply observation_congr
  intro A B ha hb
  rw [inverse_expectation ha (fun i => (hs i).1),inverse_expectation hb (fun i => (hs i).1)]

end QuantumImmanantPetz
