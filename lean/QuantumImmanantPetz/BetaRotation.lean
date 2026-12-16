module

public import QuantumImmanantPetz.PetzRate

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Complex Mellin normalization. Substitute u/(1+u) into Euler's beta
integral. Reflection gives an explicit, strictly positive coefficient. -/

open MeasureTheory
open scoped Real

def phaseFactor (t x : ℝ) : ℂ := Complex.exp ((↑(t * Real.log x) : ℂ) * Complex.I)

def rotationCoeff (t : ℝ) := π / Real.cosh (π * t)

theorem coeff_pos (t : ℝ) : 0 < rotationCoeff t :=
  div_pos Real.pi_pos (Real.cosh_pos _)

theorem phaseFactor_norm (t x : ℝ) : ‖phaseFactor t x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phaseFactor_star (t x : ℝ) : star (phaseFactor t x) = phaseFactor (-t) x := by
  rw [phaseFactor,Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    phaseFactor,neg_mul,Complex.ofReal_neg,neg_mul,mul_neg]

theorem phaseFactor_inv (t x : ℝ) : phaseFactor t x * phaseFactor (-t) x = 1 := by
  rw [phaseFactor,phaseFactor,neg_mul,Complex.ofReal_neg,neg_mul,← Complex.exp_add,
    add_neg_cancel,Complex.exp_zero]

theorem phaseFactor_mul (t : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    phaseFactor t (x*y) = phaseFactor t x * phaseFactor t y := by
  unfold phaseFactor
  rw [Real.log_mul hx.ne' hy.ne',mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phaseFactor_div (t : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    phaseFactor t (x/y) = phaseFactor t x * phaseFactor (-t) y := by
  rw [phaseFactor,Real.log_div hx.ne' hy.ne',mul_sub,sub_eq_add_neg,Complex.ofReal_add,
    add_mul,Complex.exp_add,phaseFactor,phaseFactor,neg_mul]

theorem phaseFactor_int (t : ℝ) {f : ℝ → ℝ} (h : IntegrableOn f (Set.Ioi 0)) :
    IntegrableOn (fun v => phaseFactor t v * (f v : ℂ)) (Set.Ioi 0) := by
  unfold IntegrableOn at *
  have m : Measurable (phaseFactor t) := by
    unfold phaseFactor
    fun_prop
  exact h.ofReal.bdd_mul m.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => (phaseFactor_norm t v).le)

private theorem beta_change (z : ℂ) :
    Complex.betaIntegral z (1-z) = ∫ v : ℝ in Set.Ioi 0, (v : ℂ) ^ (z-1) / (1+(v:ℂ)) := by
  let f (v : ℝ) := v/(1+v)
  let d (v : ℝ) := 1/(1+v)^2
  let g (u : ℝ) := (u : ℂ) ^ (z-1) * (1-(u:ℂ)) ^ (1-z-1)
  have hd (v : ℝ) (hv : v ∈ Set.Ioi (0:ℝ)) : HasDerivWithinAt f (d v) (Set.Ioi 0) v := by
    change 0 < v at hv
    have h := (hasDerivAt_id' v).div ((hasDerivAt_id' v).const_add 1)
      (by positivity : (1:ℝ)+v ≠ 0)
    rw [show (1:ℝ)*(1+v)-v*1 = 1 by ring] at h
    exact h.hasDerivWithinAt
  have hin : Set.InjOn f (Set.Ioi 0) := by
    intro x hx y hy h
    change 0 < x at hx
    change 0 < y at hy
    have e := (div_eq_div_iff (by positivity : (1:ℝ)+x ≠ 0)
      (by positivity : (1:ℝ)+y ≠ 0)).mp h
    linarith only [e]
  have him : f '' Set.Ioi 0 = Set.Ioo 0 1 := by
    ext u
    constructor
    · rintro ⟨v,hv,rfl⟩
      change 0 < v at hv
      exact ⟨div_pos hv (by positivity),(div_lt_one (by positivity : (0:ℝ) < 1+v)).mpr
        (by linarith)⟩
    · rintro ⟨hu,hv⟩
      have h := sub_pos.mpr hv
      have hp := div_pos hu h
      refine ⟨u/(1-u),hp,?_⟩
      unfold f
      apply (div_eq_iff (by positivity)).mpr
      field_simp
      ring
  rw [Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    ← him,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hin g]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  change 0 < v at hv
  let u := (1+v)⁻¹
  have hu : 0 < u := by unfold u; positivity
  have h₁ : f v = v*u := div_eq_mul_inv _ _
  have h₂ : 1 - (f v : ℂ) = (u : ℂ) := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub]
    apply congrArg Complex.ofReal
    unfold f u
    field_simp
    ring
  have h₃ : |d v| = u^2 := by
    unfold u d
    rw [abs_of_pos (by positivity),one_div,inv_pow]
  change |d v| • ((f v : ℂ) ^ (z-1) * (1-(f v:ℂ)) ^ (1-z-1)) = _
  rw [h₃,Complex.real_smul,h₂,h₁,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hv.le hu.le,
    mul_assoc,← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.ne'),
    show z-1+(1-z-1) = -1 by ring,Complex.cpow_neg_one,Complex.ofReal_pow]
  have eu : (u : ℂ) = (1+(v:ℂ))⁻¹ := by
    rw [show u = _ from (rfl : u = (1+v)⁻¹),Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_one]
  dsimp only
  rw [div_eq_mul_inv,← eu]
  have hn := Complex.ofReal_ne_zero.mpr hu.ne'
  field_simp

theorem beta_phase (t : ℝ) :
    (∫ v : ℝ in Set.Ioi 0, phaseFactor t v * (layer (1/2) 1 1 v : ℂ)) = (rotationCoeff t : ℂ) := by
  let z := (1:ℂ)/2 + (t:ℂ)*Complex.I
  have hz : 0 < z.re := by norm_num [z]
  have hv : 0 < (1-z).re := by norm_num [z]
  have e : Complex.betaIntegral z (1-z) = (rotationCoeff t : ℂ) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hz hv,Complex.Gamma_mul_Gamma_one_sub,
      show z+(1-z) = 1 by ring,Complex.Gamma_one,div_one,rotationCoeff,Complex.ofReal_div,
      Complex.ofReal_cosh,Complex.ofReal_mul,
      show (π:ℂ)*z = ((π:ℂ)*(t:ℂ))*Complex.I + π/2 by unfold z; ring,
      Complex.sin_add_pi_div_two,Complex.cos_mul_I]
  rw [← e,beta_change]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv'
  change 0 < v at hv'
  have hn := Complex.ofReal_ne_zero.mpr hv'.ne'
  have h : (v : ℂ) ^ (z-1) = phaseFactor t v * (↑(v ^ ((1:ℝ)/2-1)) : ℂ) := by
    rw [show z-1 = (t:ℂ)*Complex.I + (↑((1:ℝ)/2-1) : ℂ) by unfold z; push_cast; ring,
      Complex.cpow_add _ _ hn,Complex.ofReal_cpow hv'.le,Complex.cpow_def_of_ne_zero hn,
      phaseFactor,Complex.ofReal_mul,Complex.ofReal_log hv'.le]
    congr 2
    ring
  dsimp only
  rw [layer,one_mul,Real.rpowIntegrand₀₁_eq_pow_div (by norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1)
    hv'.le (by norm_num : (0:ℝ) ≤ 1/1),div_one,mul_one,Complex.ofReal_div,Complex.ofReal_add,
    Complex.ofReal_one,h,mul_div_assoc,add_comm (1:ℂ)]

theorem mellin_half : mellin (1/2) = π := by
  have h := beta_phase 0
  simp only [phaseFactor,zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_mul,
    integral_complex_ofReal,rotationCoeff,mul_zero,Real.cosh_zero,div_one] at h
  rw [layer_integral (by norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1) zero_le_one zero_le_one,
    ker,Real.one_rpow,Real.one_rpow,one_mul,one_mul] at h
  exact Complex.ofReal_injective h

end QuantumImmanantPetz
