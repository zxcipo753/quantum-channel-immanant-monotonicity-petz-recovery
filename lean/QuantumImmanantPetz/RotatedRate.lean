module

public import QuantumImmanantPetz.RotatedChannel

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

open scoped Real

variable {I X Y E : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] {V : E → Matrix Y X ℂ}
    {ρ : I → Matrix X X ℂ} {p : I → ℝ} {a : ℝ}

theorem rotated_sixteenth (x : X) (j : I × Y) (hr : ∀ i, (ρ i).PosSemidef)
    (ht : ∀ i, (ρ i).trace = 1) (hv : TP V) (h : a ∈ Set.Ioo (0:ℝ) 1)
    (hp : ∀ i, 0 < p i) (hw : ∑ i, p i = 1) (t : ℝ) (i : I) :
    let D := (quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent
    let K := Real.sqrt (6 * Real.sqrt (2 * transferConst a) *
      ((Fintype.card I).choose 2 : ℝ) ^ (3/8:ℝ))
    let R := rotatedChannel x V (mix p ρ) t
    p i * traceSize (push R (push V (ρ i)) - ρ i) ≤
      2 * Real.cosh (π*t) * (K * D ^ (1/16:ℝ)) := by
  intro D K R
  let S := mix p ρ
  let A := (p i : ℂ) • ρ i
  let U := (p i : ℂ) • scoreMatrix S (ρ i)
  let W := pull (reverseChannel x V S) U
  have hs : S.PosSemidef := mix_psd hp hr
  have ht' : S.trace = 1 := mixture_trace ht hw
  have hu : Uᴴ = U := ((score_psd hs (hr i)).smul
    (Complex.zero_le_real.mpr (hp i).le)).isHermitian.eq
  have hw' : Wᴴ = W := by unfold W; rw [← pull_adjoint,hu]
  have ea : sandwich S U = A := by
    unfold U A
    rw [sandwich,Matrix.mul_smul,Matrix.smul_mul]
    exact congrArg ((p i : ℂ) • ·) (score_member hp hr i)
  have eb : sandwich (push V S) W = push V A := by
    rw [← ea]
    exact reverse_sandwich x V hs U
  obtain ⟨T,hT,hk⟩ := prior_comparison x j hr ht hv h hp hw i
  have z := balance_reverse hT hv hs ht' hu (score_effect hp hr i) hw' ea eb
  have d := rotated_distance x hv hs ht' t U ea
  unfold A at z d
  rw [push_smul,push_smul,← smul_sub,traceSize_scale _ (hp i).le] at z d
  have hD : 0 ≤ D := sub_nonneg.mpr (quantum_permanent hr hv h)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  apply d.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (Real.cosh_pos _).le)
  exact Real.sqrt_le_iff.mpr ⟨by positivity,z.trans hk⟩

theorem rotated_rate (x : X) (j : I × Y) (hr : ∀ i, (ρ i).PosSemidef)
    (ht : ∀ i, (ρ i).trace = 1) (hv : TP V) (h : a ∈ Set.Ioo (0:ℝ) 1)
    (hp : ∀ i, 0 < p i) (hw : ∑ i, p i = 1) (t : ℝ) :
    let D := (quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent
    let K := Real.sqrt (6 * Real.sqrt (2 * transferConst a) *
      ((Fintype.card I).choose 2 : ℝ) ^ (3/8:ℝ))
    let R := rotatedChannel x V (mix p ρ) t
    TP R ∧ ∀ i,
      p i * traceSize (push R (push V (ρ i)) - ρ i) ≤
        2 * Real.cosh (π*t) * (K * D ^ (1/16:ℝ)) ∧
      p i * traceSize (push R (push V (ρ i)) - ρ i) ≤
        2 * Real.cosh (π*t) * (max 1 K * D ^ (1/24:ℝ)) := by
  intro D K R
  have hR : TP R := rotated_tp x V (mix_psd hp hr) t
  have hD : 0 ≤ D := sub_nonneg.mpr (quantum_permanent hr hv h)
  have hc : 1 ≤ Real.cosh (π*t) := Real.one_le_cosh _
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  refine ⟨hR,fun i => ?_⟩
  have z := rotated_sixteenth x j hr ht hv h hp hw t i
  refine ⟨z,?_⟩
  rcases le_total D 1 with hle|hge
  · exact z.trans (mul_le_mul_of_nonneg_left (mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow_of_exponent_ge' hD hle (by norm_num) (by norm_num))
      (by positivity) (hK.trans (le_max_right _ _))) (by positivity))
  · have hcap : traceSize (push R (push V (ρ i)) - ρ i) ≤ 2 :=
      state_cap (push_psd R (push_psd V (hr i))) (by rw [push_trace hR,push_trace hv,ht])
        (hr i) (ht i)
    have h₁ := one_le_mul_of_one_le_of_one_le (le_max_left 1 K)
      (Real.one_le_rpow hge (by norm_num : (0:ℝ) ≤ 1/24))
    calc
      _ ≤ 1*2 := mul_le_mul (prior_le_one hp hw i) hcap (traceSize_nonneg _) zero_le_one
      _ ≤ _ := by
        rw [one_mul,mul_assoc]
        exact le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le hc h₁)

end QuantumImmanantPetz
