module

public import QuantumImmanantPetz.LaplaceWeights

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Tonelli's theorem identifies the inverse determinant integral
with the inverse intensity moment, including infinite values. -/

open MeasureTheory
open scoped ENNReal Real

variable {I : Type} [Fintype I] [DecidableEq I]
    {u : Matrix I I ℂ} {A : Matrix I I ℝ} {s : I → ℝ}

def intensityInverseMoment (s : I → ℝ) (H : Matrix I I ℂ) :=
  ∫⁻ x : I → ℂ, ENNReal.ofReal (complexGaussian x) * inverseProduct s (intensity H x)

def intensityMixture (s : I → ℝ) (H : Matrix I I ℂ) (x : I → ℂ) (z : I → ℝ) :=
  ENNReal.ofReal (complexGaussian x) * ENNReal.ofReal (laplaceKernel s (intensity H x) z)

omit [DecidableEq I] in
theorem gaussian_nonneg (x : I → ℂ) : 0 ≤ complexGaussian x := by
  unfold complexGaussian
  positivity

theorem intensity_measurable (s : I → ℝ) (H : Matrix I I ℂ) :
    Measurable (Function.uncurry (intensityMixture s H)) := by
  have hc : Continuous (fun p : (I → ℂ) × (I → ℝ) =>
      Real.exp (-(∑ i, p.2 i * intensity H p.1 i))) := by
    unfold intensity
    fun_prop
  have hm : Measurable (inverseWeight s) :=
    Finset.measurable_fun_prod (f := fun i (z : I → ℝ) => z i ^ (s i-1) / Real.Gamma (s i))
      univ fun i _ => ((measurable_pi_apply i).pow_const (s i-1)).div_const _
  exact (complexGaussian_continuous.comp continuous_fst).measurable.ennreal_ofReal.mul
    (hc.measurable.mul (hm.comp measurable_snd)).ennreal_ofReal

theorem inverse_slice (hc : (covariance u A).PosSemidef) {z : I → ℝ}
    (hz : z ∈ orthant I) :
    (∫⁻ x, intensityMixture s (covariance u A) x z) = inverseIntegrand s u A z := by
  let H := covariance u A
  let f := fun x => complexGaussian x * Real.exp (-(∑ i, z i * intensity H x i))
  have he : (∫ x, f x) = (gaussianTest (-1) z u A).det.re⁻¹ := by
    have h := gaussian_expectation hc (z := z) (fun i => (hz i).le)
      (Or.inr rfl) (minus_posDef hc z)
    simpa only [intensityTransform,neg_one_mul] using h
  have hi : Integrable f := Integrable.of_integral_ne_zero (by
    rw [he]; exact (inv_pos.mpr (minus_det_pos hc z)).ne')
  have hp (x : I → ℂ) : 0 ≤ f x := mul_nonneg (gaussian_nonneg x) (Real.exp_pos _).le
  have e (x : I → ℂ) :
      intensityMixture s H x z = ENNReal.ofReal (f x * inverseWeight s z) := by
    unfold intensityMixture laplaceKernel f
    rw [mul_assoc,ENNReal.ofReal_mul (gaussian_nonneg x)]
  change (∫⁻ x, intensityMixture s H x z) = _
  have em (x : I → ℂ) := ENNReal.ofReal_mul (hp x) (q := inverseWeight s z)
  simp_rw [e,em]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hp),he,
    inverseIntegrand,ENNReal.ofReal_mul (inv_pos.mpr (minus_det_pos hc z)).le]

theorem inverse_expectation (hc : (covariance u A).PosSemidef) (hs : ∀ i, 0 < s i) :
    intensityInverseMoment s (covariance u A) = inverseMoment s u A := by
  let H := covariance u A
  let f := intensityMixture s H
  have he (x : I → ℂ) : ENNReal.ofReal (complexGaussian x) * inverseProduct s (intensity H x) =
      ∫⁻ z in orthant I, f x z := by
    unfold f intensityMixture
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      laplace_extended hs (show ∀ i, 0 ≤ intensity H x i from fun _ => sq_nonneg _)]
  change (∫⁻ x, ENNReal.ofReal (complexGaussian x) * inverseProduct s (intensity H x)) = _
  simp_rw [he]
  rw [lintegral_lintegral_swap (intensity_measurable s H).aemeasurable,inverseMoment]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (orthant_open I).measurableSet] with z hz
  exact inverse_slice hc hz

end QuantumImmanantPetz
