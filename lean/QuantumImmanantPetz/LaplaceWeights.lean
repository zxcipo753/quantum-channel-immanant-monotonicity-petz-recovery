module

public import QuantumImmanantPetz.GaussianExpectation

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Inverse powers as positive Laplace mixtures. A zero coordinate
is handled by decreasing a positive shift to zero, so the formula
also records the extended value at a singular intensity. -/

open MeasureTheory Filter
open scoped ENNReal Topology

variable {I : Type} [Fintype I] {s y : I → ℝ}

def laplaceKernel (s y z : I → ℝ) :=
  Real.exp (-(∑ i, z i * y i)) * inverseWeight s z

def inverseProduct (s y : I → ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (∏ i, y i ^ s i))⁻¹

theorem laplace_positive (hs : ∀ i, 0 < s i) (hy : ∀ i, 0 < y i) :
    (∫⁻ z in orthant I, ENNReal.ofReal (laplaceKernel s y z)) = inverseProduct s y := by
  let f := fun i (v : ℝ) => v^(s i-1) * Real.exp (-(y i*v)) / Real.Gamma (s i)
  have e (i : I) : (∫ v in Set.Ioi (0:ℝ), f i v) = (y i ^ s i)⁻¹ := by
    unfold f
    rw [integral_div,Real.integral_rpow_mul_exp_neg_mul_Ioi (hs i) (hy i),
      mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos (hs i)).ne',one_div,Real.inv_rpow (hy i).le]
  have hf (z : I → ℝ) : laplaceKernel s y z = ∏ i, f i (z i) := by
    rw [laplaceKernel,inverseWeight,← sum_neg_distrib,Real.exp_sum,← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    unfold f
    rw [mul_comm (y i)]
    ring
  have he : (∫ z in orthant I, laplaceKernel s y z) = (∏ i, y i ^ s i)⁻¹ := by
    have hm : orthant I = Set.univ.pi (fun _ : I => Set.Ioi (0:ℝ)) := by
      ext z
      simp [orthant,Set.mem_pi]
    simp_rw [hf]
    rw [hm,volume_pi,Measure.restrict_pi_pi,integral_fintype_prod_eq_prod f]
    simp_rw [e,prod_inv_distrib]
  have hp : 0 < ∏ i, y i ^ s i := prod_pos fun i _ => Real.rpow_pos_of_pos (hy i) _
  have hi : IntegrableOn (laplaceKernel s y) (orthant I) :=
    Integrable.of_integral_ne_zero (by rw [he]; exact (inv_pos.mpr hp).ne')
  have hn : 0 ≤ᵐ[volume.restrict (orthant I)] laplaceKernel s y := by
    filter_upwards [ae_restrict_mem (orthant_open I).measurableSet] with z hz
    exact mul_nonneg (Real.exp_pos _).le (inverseWeight_pos hs hz).le
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,he,ENNReal.ofReal_inv_of_pos hp]
  rfl

theorem laplace_extended (hs : ∀ i, 0 < s i) (hy : ∀ i, 0 ≤ y i) :
    (∫⁻ z in orthant I, ENNReal.ofReal (laplaceKernel s y z)) = inverseProduct s y := by
  by_cases h : ∀ i, 0 < y i
  · exact laplace_positive hs h
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hz : y i = 0 := le_antisymm hi (hy i)
  have hp : inverseProduct s y = ∞ := by
    have he : ∏ j, y j ^ s j = 0 := prod_eq_zero (mem_univ i)
      (by rw [hz,Real.zero_rpow (hs i).ne'])
    rw [inverseProduct,he,ENNReal.ofReal_zero,ENNReal.inv_zero]
  apply le_antisymm (by rw [hp]; exact le_top)
  let F := fun a : ℝ => inverseProduct s (fun j => y j + a)
  have hc : Continuous F := by
    unfold F inverseProduct
    apply Continuous.inv
    apply ENNReal.continuous_ofReal.comp
    exact continuous_finsetProd _ fun j _ =>
      (continuous_const.add continuous_id).rpow_const (fun _ => Or.inr (hs j).le)
  have e : F 0 = inverseProduct s y := by simp [F]
  rw [← e]
  apply le_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with a ha
  have h' (k : I) : 0 < y k + a := add_pos_of_nonneg_of_pos (hy k) ha
  unfold F
  rw [← laplace_positive hs h']
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (orthant_open I).measurableSet] with z he
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (inverseWeight_pos hs he).le
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (le_of_lt ha)) (le_of_lt (he j)))

end QuantumImmanantPetz
