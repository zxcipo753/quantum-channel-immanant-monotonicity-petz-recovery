module

public import QuantumImmanantPetz.RotatedRate

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

open MeasureTheory Filter
open scoped Real Topology

def rotationDensity (t : ℝ) := π / 2 / Real.cosh (π*t)^2

theorem rotationDensity_pos (t : ℝ) : 0 < rotationDensity t :=
  div_pos (half_pos Real.pi_pos) (sq_pos_of_pos (Real.cosh_pos _))

private theorem exp_integral (g : ℝ → ℝ) (a : ℝ) (ha : 0 < a) :
    (∫ t : ℝ, a * (Real.exp (a*t) * g (Real.exp (a*t)))) = ∫ v in Set.Ioi 0, g v := by
  let f := fun x : ℝ => Real.exp x * g (Real.exp x)
  have e : (∫ x, f x) = ∫ v in Set.Ioi 0, g v := integral_comp_exp g
  change (∫ t, a * f (a*t)) = _
  rw [integral_const_mul,Measure.integral_comp_mul_left f a,abs_of_pos (inv_pos.mpr ha),
    smul_eq_mul,e,← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]

private theorem inverse_square_integral :
    (∫ v : ℝ in Set.Ioi 0, ((1+v)^2)⁻¹) = 1 := by
  let g := fun v : ℝ => -(1+v)⁻¹
  have hd (v : ℝ) (hv : v ∈ Set.Ici (0:ℝ)) : HasDerivAt g (((1+v)^2)⁻¹) v := by
    change 0 ≤ v at hv
    have e := (((hasDerivAt_id' v).const_add 1).inv (by positivity : (1:ℝ)+v ≠ 0)).neg
    rwa [neg_div,neg_neg,one_div] at e
  have he : Tendsto g atTop (𝓝 0) := by
    have hl : Tendsto (fun v : ℝ => 1+v) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_id
    simpa only [Function.comp_def,neg_zero] using (tendsto_inv_atTop_zero.comp hl).neg
  have z := integral_Ioi_of_hasDerivAt_of_nonneg' (g' := fun v : ℝ => ((1+v)^2)⁻¹)
    hd (fun _ _ => inv_nonneg.mpr (sq_nonneg _)) he
  simpa [g] using z

theorem rotation_mass : (∫ t : ℝ, rotationDensity t) = 1 := by
  have e (t : ℝ) : rotationDensity t =
      (2*π) * (Real.exp (2*π*t) * ((1+Real.exp (2*π*t))^2)⁻¹) := by
    rw [rotationDensity,Real.cosh_eq,Real.exp_neg,show 2*π*t = π*t + π*t by ring,
      Real.exp_add]
    have hp := Real.exp_pos (π*t)
    field_simp
    ring
  simp_rw [e]
  rw [exp_integral (fun v => ((1+v)^2)⁻¹) (2*π) (by positivity),inverse_square_integral]

theorem rotation_moment :
    (∫ t : ℝ, rotationDensity t * Real.cosh (π*t)) = π / 2 := by
  have e (t : ℝ) : rotationDensity t * Real.cosh (π*t) =
      π * (Real.exp (π*t) * (1+Real.exp (π*t)^2)⁻¹) := by
    rw [rotationDensity,Real.cosh_eq,Real.exp_neg]
    have hp := Real.exp_pos (π*t)
    field_simp
    ring
  simp_rw [e]
  rw [exp_integral (fun v => (1+v^2)⁻¹) π Real.pi_pos,integral_Ioi_inv_one_add_sq,
    Real.arctan_zero,sub_zero]

theorem rotation_density_integrable : Integrable rotationDensity :=
  Integrable.of_integral_ne_zero (by rw [rotation_mass]; exact one_ne_zero)

theorem rotation_moment_integrable :
    Integrable (fun t : ℝ => rotationDensity t * Real.cosh (π*t)) :=
  Integrable.of_integral_ne_zero (by rw [rotation_moment]; positivity)

end QuantumImmanantPetz
