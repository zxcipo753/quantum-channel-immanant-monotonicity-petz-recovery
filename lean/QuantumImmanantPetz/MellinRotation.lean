module

public import QuantumImmanantPetz.BetaRotation

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

open MeasureTheory

def twistedRoot (t x : ℝ) : ℂ := phaseFactor t x * ↑(Real.sqrt x)

private theorem layer_rescale {x y v : ℝ} (hx : 0 < x) (hy : 0 < y) (hv : 0 < v) :
    x/y * layer (1/2) x y (x/y*v) =
      Real.sqrt x * Real.sqrt y * layer (1/2) 1 1 v := by
  have hr : 0 < x/y := div_pos hx hy
  have h : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  rw [layer,layer,Real.rpowIntegrand₀₁_eq_pow_div h (mul_pos hr hv).le hr.le,
    Real.rpowIntegrand₀₁_eq_pow_div h hv.le (by norm_num : (0:ℝ) ≤ 1/1),
    Real.mul_rpow hr.le hv.le,show (1:ℝ)/2-1 = -(1/2) by norm_num,
    Real.rpow_neg hr.le,← Real.sqrt_eq_rpow,Real.sqrt_div hx.le]
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have ht : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have e : x/y*v+x/y = x/y*(v+1) := by ring
  rw [e,div_one,one_mul,mul_one]
  field_simp
  simp only [Real.sq_sqrt hx.le]

theorem layer_rotation (t : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∫ v : ℝ in Set.Ioi 0, phaseFactor t v * (layer (1/2) x y v : ℂ)) =
      (rotationCoeff t : ℂ) * (twistedRoot t x * twistedRoot (-t) y) := by
  have h : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  rcases hy.eq_or_lt with rfl|hy
  · simp [layer,twistedRoot]
  rcases hx.eq_or_lt with rfl|hx
  · have hz (v : ℝ) (hv : 0 < v) : layer (1/2) 0 y v = 0 := by
      rw [layer_eq h le_rfl hy.le hv,harmonic,zero_mul,zero_div,mul_zero]
    calc
      _ = ∫ _v : ℝ in Set.Ioi 0, (0:ℂ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro v hv
        dsimp only
        rw [hz v hv,Complex.ofReal_zero,mul_zero]
      _ = _ := by simp [twistedRoot]
  let f (v : ℝ) := phaseFactor t v * (layer (1/2) x y v : ℂ)
  have e := integral_comp_mul_left_Ioi' f 0 (div_pos hx hy)
  rw [mul_zero,← integral_smul] at e
  rw [← e]
  calc
    _ = ∫ v : ℝ in Set.Ioi 0, (twistedRoot t x * twistedRoot (-t) y) *
        (phaseFactor t v * (layer (1/2) 1 1 v : ℂ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v hv
      have k := congrArg Complex.ofReal (layer_rescale hx hy hv)
      rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul] at k
      dsimp only [f]
      rw [Complex.real_smul,phaseFactor_mul t (div_pos hx hy) hv,phaseFactor_div t hx hy,
        mul_left_comm _ _ (↑(layer (1/2) x y (x/y*v)) : ℂ),k,twistedRoot,twistedRoot]
      ring
    _ = _ := by rw [integral_const_mul,beta_phase,mul_comm]

end QuantumImmanantPetz
