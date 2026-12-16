module

public import QuantumImmanantPetz.ReferenceTail

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! A scalar cutoff argument. When the distance is positive, choose
the cutoff from the distance itself. This also proves the estimate at
zero overlap deficit without division by that deficit. -/

open MeasureTheory
open scoped Real

def referenceEnvelope (p r T v : ℝ) :=
  if v ≤ T then (1/(4*r)) * v ^ (-(1/2):ℝ) else (2/p) * v ^ (-(3/2):ℝ)

theorem reference_envelope_mass {p r u : ℝ} (hu : 0 < u) :
    IntegrableOn (referenceEnvelope p r (u^2)) (Set.Ioi 0) ∧
    (∫ v in Set.Ioi (0:ℝ), referenceEnvelope p r (u^2) v) = u/(2*r) + 4/(p*u) := by
  have h₁ : (-1:ℝ) < -(1/2) := by norm_num
  have h₂ : (-(3/2):ℝ) < -1 := by norm_num
  have ht : 0 < u^2 := by positivity
  have e₁ : Set.EqOn (referenceEnvelope p r (u^2)) (fun v => (1/(4*r)) * v ^ (-(1/2):ℝ))
      (Set.Ioc 0 (u^2)) := fun _ h => ite_eq_left h.2
  have e₂ : Set.EqOn (referenceEnvelope p r (u^2)) (fun v => (2/p) * v ^ (-(3/2):ℝ))
      (Set.Ioi (u^2)) := fun _ h => ite_eq_right (not_le.mpr h)
  have i₁ : IntegrableOn (referenceEnvelope p r (u^2)) (Set.Ioc 0 (u^2)) :=
    (integrableOn_congr_fun e₁ measurableSet_Ioc).mpr
      ((intervalIntegral.intervalIntegrable_rpow' h₁).1.const_mul _)
  have i₂ : IntegrableOn (referenceEnvelope p r (u^2)) (Set.Ioi (u^2)) :=
    (integrableOn_congr_fun e₂ measurableSet_Ioi).mpr
      ((integrableOn_Ioi_rpow_of_lt h₂ ht).const_mul _)
  rw [← Set.Ioc_union_Ioi_eq_Ioi ht.le]
  refine ⟨i₁.union i₂,?_⟩
  rw [setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi i₁ i₂,
    setIntegral_congr_fun measurableSet_Ioc e₁,setIntegral_congr_fun measurableSet_Ioi e₂,
    integral_const_mul,integral_const_mul,← intervalIntegral.integral_of_le ht.le,
    integral_rpow (Or.inl h₁),integral_Ioi_rpow_of_lt h₂ ht,
    show (-(1/2):ℝ)+1 = 1/2 by norm_num,show (-(3/2):ℝ)+1 = -(1/2) by norm_num,
    Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0),sub_zero,Real.rpow_neg ht.le,
    ← Real.sqrt_eq_rpow,Real.sqrt_sq hu.le]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem reference_split {f g : ℝ → ℝ} {p c d : ℝ}
    (hp : 0 < p) (hc : 0 < c) (hd : 0 ≤ d)
    (hf : IntegrableOn f (Set.Ioi 0)) (hg : IntegrableOn g (Set.Ioi 0))
    (h₀ : ∀ v : ℝ, 0 < v → 0 ≤ g v)
    (he : (∫ v in Set.Ioi (0:ℝ), f v) = c*d)
    (h₁ : ∀ v : ℝ, 0 < v → f v ^ 2 ≤ d * (g v * v ^ (-(1/2):ℝ)))
    (h₂ : ∀ v : ℝ, 0 < v → f v ^ 2 ≤ d * ((2/p) * v ^ (-(3/2):ℝ))^2) :
    (c * Real.sqrt d / 2)^3 ≤ 8 * (∫ v in Set.Ioi (0:ℝ), g v) / p := by
  have hn : 0 ≤ ∫ v in Set.Ioi (0:ℝ), g v :=
    setIntegral_nonneg measurableSet_Ioi fun v hv => h₀ v hv
  rcases hd.eq_or_lt with hz|hd'
  · rw [← hz,Real.sqrt_zero,mul_zero,zero_div,zero_pow (by decide : (3:ℕ) ≠ 0)]
    exact div_nonneg (mul_nonneg (by norm_num) hn) hp.le
  let b := Real.sqrt d
  let y := c*b/2
  let u := 4/(p*y)
  let r := u/y
  have hb : 0 < b := Real.sqrt_pos.mpr hd'
  have hy : 0 < y := by unfold y; positivity
  have hu : 0 < u := by unfold u; positivity
  have hr : 0 < r := div_pos hu hy
  have eb : b^2 = d := Real.sq_sqrt hd
  obtain ⟨hi,hm⟩ := reference_envelope_mass (p := p) (r := r) hu
  have h : (∫ v in Set.Ioi (0:ℝ), f v / b) ≤
      ∫ v in Set.Ioi (0:ℝ), r * g v + referenceEnvelope p r (u^2) v := by
    apply setIntegral_mono_on (hf.div_const _) ((hg.const_mul _).add hi) measurableSet_Ioi
    intro v hv
    change 0 < v at hv
    have hgv := h₀ v hv
    change f v / b ≤ r * g v + referenceEnvelope p r (u^2) v
    unfold referenceEnvelope
    split
    · let w := v ^ (-(1/2):ℝ)
      have hw : 0 < w := Real.rpow_pos_of_pos hv _
      have hsq : (f v / b)^2 ≤ g v * w := by
        rw [div_pow,eb,div_le_iff₀ hd',mul_comm]
        exact h₁ v hv
      have he' : 4*r * (f v / b) ≤ 4*r * (r*g v + 1/(4*r)*w) := by
        rw [mul_add,← mul_assoc (4*r) (1/(4*r)),mul_one_div_cancel (by positivity : 4*r ≠ 0),one_mul]
        apply le_of_mul_le_mul_right _ hw
        linarith only [sq_nonneg (2*r*(f v/b)-w),mul_le_mul_of_nonneg_left hsq
          (sq_nonneg (2*r))]
      exact le_of_mul_le_mul_left he' (by positivity)
    · apply le_add_of_nonneg_of_le (mul_nonneg hr.le hgv)
      apply le_of_sq_le_sq _ (by positivity)
      rw [div_pow,eb,div_le_iff₀ hd',mul_comm]
      exact h₂ v hv
  rw [integral_div,he,integral_add (hg.const_mul _) hi,integral_const_mul,hm] at h
  have hy' : c*d/b = 2*y := by rw [← eb]; unfold y; field_simp
  have hu' : 4/(p*u) = y := by unfold u; field_simp
  have hr' : u/(2*r) = y/2 := by unfold r; field_simp
  rw [hy',hu',hr'] at h
  have hz : y ≤ 2*r*(∫ v in Set.Ioi (0:ℝ), g v) := by linarith only [h]
  unfold r u at hz
  field_simp at hz
  change y^3 ≤ _
  rw [le_div_iff₀ hp]
  linarith only [hz]

end QuantumImmanantPetz
