module

public import QuantumImmanantPetz.PhaseCoefficients

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! A universal comparison ranges over actual quantum experiments.
For necessity it suffices to test diagonal states and a neighborhood
of the identity array. -/

variable {I : Type} [Fintype I] [DecidableEq I]

def universalObservation (u : Matrix I I ℂ) (r : Matrix I I ℝ → Matrix I I ℝ → Prop) : Prop :=
  ∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → TP V →
    let A := quantumArray (1/2) ρ
    let B := quantumArray (1/2) (outputs V ρ)
    (covariance u A).PosSemidef → (covariance u B).PosSemidef →
    r A B

def universalBunch (u : Matrix I I ℂ) : Prop :=
  universalObservation u (fun A B =>
    (covariance u A).permanent.re ≤ (covariance u B).permanent.re)

def universalGaussian (b : ℝ) (u : Matrix I I ℂ) : Prop :=
  ∀ z : I → ℝ, (∀ i, 0 < z i) →
    universalObservation u (fun A B =>
      (gaussianTest b z u A).PosDef → (gaussianTest b z u B).PosDef →
      (gaussianTest b z u A).det.re⁻¹ ≤ (gaussianTest b z u B).det.re⁻¹)

variable {u : Matrix I I ℂ} {b : ℝ}

omit [Fintype I] in
theorem observe_diagonal {r : Matrix I I ℝ → Matrix I I ℝ → Prop}
    (h : universalObservation u r) {X : Type} [Fintype X] [DecidableEq X]
    {P : Matrix I X ℝ} {T : Matrix X X ℝ} (hp : Stoch P) (ht : Stoch T)
    (h₀ : (covariance u (overlaps (1/2) P)).PosSemidef)
    (h₁ : (covariance u (overlaps (1/2) (P*T))).PosSemidef) :
    r (overlaps (1/2) P) (overlaps (1/2) (P*T)) := by
  have e := h _ _ _ (fun i => diagonalState (P i)) (stochasticKraus T)
    (fun i => diagonal_psd (hp i)) (fun i => diagonal_trace (hp i)) (stochastic_tp ht)
  dsimp only at e
  rw [diagonal_array hp,diagonal_output hp ht] at e
  exact e h₀ h₁

theorem bunch_phase_iff (hu : u.IsHermitian) : universalBunch u ↔ phaseCondition 1 u := by
  constructor
  · intro h
    apply local_phase_necessary (alt := false) (dominant_open 1 1 u)
      (diagonal_dominant zero_lt_one _ _) hu zero_lt_one
    intro X _ _ P T hp ht ha hb
    have h₀ : (covariance u (overlaps (1/2) P)).PosDef :=
      dominant_posDef hu (half_overlap_symm P) ha
    have h₁ : (covariance u (overlaps (1/2) (P*T))).PosDef :=
      dominant_posDef hu (half_overlap_symm _) hb
    unfold universalBunch at h
    have e := observe_diagonal h
      hp ht h₀.posSemidef h₁.posSemidef
    rw [probe_eval _ _ _ _ (half_overlap_diag (stoch_mul hp ht)),
      probe_eval _ _ _ _ (half_overlap_diag hp),(principal_full _).1,(principal_full _).1]
    change (-1:ℝ) * (covariance u (overlaps (1/2) (P*T))).permanent.re ≤
      (-1:ℝ) * (covariance u (overlaps (1/2) P)).permanent.re
    exact mul_le_mul_of_nonpos_left e (by norm_num)
  · intro h X Y E _ _ _ _ _ ρ V hr _ hv A B _ _
    have hA : A.IsSymm := Matrix.ext fun i j => midpoint_symmetric ρ j i
    have hB : B.IsSymm := Matrix.ext fun i j => midpoint_symmetric (outputs V ρ) j i
    exact (covariance_growth hu h hA hB (fun i j => qOverlap_nonneg (hr i) (hr j) _)
      (fun i j => quantum_dpi (hr i) (hr j) hv (by norm_num))).1

theorem half_test (b : ℝ) (u : Matrix I I ℂ) (A : Matrix I I ℝ) :
    gaussianTest b (fun _ => 1/2) u A =
      probeMatrix true (1-b*(1/2)) (b*(1/2)) u A := by
  rw [gaussian_form (fun _ => by norm_num)]
  ext i j
  by_cases h : i = j
  · subst j
    simp [probeMatrix,phaseMatrix]
  · simp only [probeMatrix,phaseMatrix,Matrix.of_apply,ite_eq_right h,rescaleEdges,
      Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
    push_cast
    ring

theorem phase_scale_back (h : phaseCondition (b*(1/2)) u) : phaseCondition b u := by
  intro c hc hn
  have e := h c hc hn
  rw [cycleCoefficient,mul_pow,mul_right_comm] at e
  exact nonneg_of_mul_nonneg_left e (pow_pos (by norm_num : (0:ℝ) < 1/2) _)

theorem gaussian_phase_iff (hu : u.IsHermitian) (hb : b = 1 ∨ b = -1) :
    universalGaussian b u ↔ phaseCondition b u := by
  constructor
  · intro h
    have hd : 0 < 1-b*(1/2) := by rcases hb with rfl|rfl <;> norm_num
    apply phase_scale_back
    apply local_phase_necessary (alt := true)
      ((dominant_open 1 1 u).inter (dominant_open (1-b*(1/2)) (-(b*(1/2))) u))
      ⟨diagonal_dominant zero_lt_one _ _,diagonal_dominant hd _ _⟩ hu hd
    intro X _ _ P T hp ht ha hb'
    have h₀ := dominant_posDef hu (half_overlap_symm P) ha.1
    have h₁ := dominant_posDef hu (half_overlap_symm (P*T)) hb'.1
    have h₂ : (gaussianTest b (fun _ => 1/2) u (overlaps (1/2) P)).PosDef := by
      rw [half_test]
      exact dominant_posDef hu (half_overlap_symm P) ha.2
    have h₃ : (gaussianTest b (fun _ => 1/2) u (overlaps (1/2) (P*T))).PosDef := by
      rw [half_test]
      exact dominant_posDef hu (half_overlap_symm (P*T)) hb'.2
    have e := observe_diagonal (h (fun _ => 1/2) (fun _ => by norm_num)) hp ht
      h₀.posSemidef h₁.posSemidef h₂ h₃
    have ep (M : Matrix I I ℂ) (hM : M.PosDef) : 0 < M.det.re := by
      rw [← (principal_full M).2]
      exact principal_pos hM _
    have he := (inv_le_inv₀ (ep _ h₂) (ep _ h₃)).mp e
    rw [half_test,half_test] at he
    rw [probe_eval _ _ _ _ (half_overlap_diag (stoch_mul hp ht)),
      probe_eval _ _ _ _ (half_overlap_diag hp),(principal_full _).2,(principal_full _).2]
    exact mul_le_mul_of_nonneg_left he zero_le_one
  · intro h z hz X Y E _ _ _ _ _ ρ V hr _ hv A B _ _ hP hQ
    have hA : A.IsSymm := Matrix.ext fun i j => midpoint_symmetric ρ j i
    have hB : B.IsSymm := Matrix.ext fun i j => midpoint_symmetric (outputs V ρ) j i
    have hn : b ≠ 0 := by rcases hb with rfl|rfl <;> norm_num
    exact (gaussian_growth hu h hA hB (fun i j => qOverlap_nonneg (hr i) (hr j) _)
      (fun i j => quantum_dpi (hr i) (hr j) hv (by norm_num)) hz hn hP hQ).1

end QuantumImmanantPetz
