module

public import QuantumImmanantPetz.ThreeCancellation
public import QuantumImmanantPetz.WeightedRecovery

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The two quadratic charges allow arbitrary tests. Independent
rescalings of the two positive inputs remove the charges, and the
two opposite directions cancel the asymmetric powers. -/

open Filter Topology

variable {X Y E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] {V : E → Matrix Y X ℂ} {A B : Matrix X X ℂ} {a : ℝ}

theorem overlap_biscale (ha : A.PosSemidef) (hb : B.PosSemidef)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (a : ℝ) :
    qOverlap a ((s:ℂ) • A) ((t:ℂ) • B) = (s^a*t^(1-a)) * qOverlap a A B := by
  rw [qOverlap,power_scalar ha hs,power_scalar hb ht,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,← Complex.ofReal_mul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  rfl

theorem gain_biscale (V : E → Matrix Y X ℂ) (ha : A.PosSemidef) (hb : B.PosSemidef)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (a : ℝ) :
    gain a V ((s:ℂ) • A) ((t:ℂ) • B) = (s^a*t^(1-a)) * gain a V A B := by
  rw [gain,push_smul,push_smul,overlap_biscale (push_psd V ha) (push_psd V hb) hs ht,
    overlap_biscale ha hb hs ht,← mul_sub]
  rfl

theorem residue_biscale (V : E → Matrix Y X ℂ) (ha : A.PosSemidef) (hb : B.PosSemidef)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    residue V ((s:ℂ) • A) ((t:ℂ) • B) = ((Real.sqrt s*Real.sqrt t : ℝ):ℂ) • residue V A B := by
  rw [residue,push_smul,push_smul,root_scalar (push_psd V ha) hs,root_scalar (push_psd V hb) ht,
    root_scalar ha hs,root_scalar hb ht]
  simp only [residue,Matrix.smul_mul,Matrix.mul_smul,push_smul,smul_smul,
    Complex.ofReal_mul,smul_sub]
  rw [mul_comm (↑(Real.sqrt t) : ℂ)]

theorem energy_transfer (hv : TP V) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : a ∈ Set.Ioo (0:ℝ) 1) {U : Matrix Y Y ℂ}
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hA : s*charge (push V A) U ≤ 1) (hB : t*charge (push V B) Uᴴ ≤ 1) :
    s*t*(residue V A B*U).trace.re^2 ≤
      transferConst a ^ 2 * ((s^a*t^(1-a)) * gain a V A B) := by
  have h₁ := ha.smul (Complex.zero_le_real.mpr hs)
  have h₂ := hb.smul (Complex.zero_le_real.mpr ht)
  have h₃ : charge (push V ((s:ℂ) • A)) U ≤ 1 := by
    rw [push_smul,charge,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
    exact hA
  have h₄ : charge (push V ((t:ℂ) • B)) Uᴴ ≤ 1 := by
    rw [push_smul,charge,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
    exact hB
  have e := pow_le_pow_left₀ (abs_nonneg _) (transfer_test hv h₁ h₂ h₃ h₄ h) 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (sub_nonneg.mpr (quantum_dpi h₁ h₂ hv h)),
    residue_biscale V ha hb hs ht,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,
    Complex.re_ofReal_mul,mul_pow,mul_pow,Real.sq_sqrt hs,Real.sq_sqrt ht] at e
  rw [← gain_biscale V ha hb hs ht]
  exact e

theorem energy_product (hv : TP V) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : a ∈ Set.Ioo (0:ℝ) 1) {U : Matrix Y Y ℂ}
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hA : s*charge (push V A) U ≤ 1) (hB : t*charge (push V B) Uᴴ ≤ 1) :
    s*t*(residue V A B*U).trace.re^4 ≤
      transferConst a ^ 4 * (gain a V A B * gain a V B A) := by
  have e := energy_transfer hv ha hb h hs.le ht.le hA hB
  have k := energy_transfer hv hb ha h ht.le hs.le hB
    (show s*charge (push V A) Uᴴᴴ ≤ 1 by rw [Matrix.conjTranspose_conjTranspose]; exact hA)
  rw [← residue_star V ha hb,← Matrix.conjTranspose_mul,Matrix.trace_conjTranspose,
    Complex.star_def,Complex.conj_re,Matrix.trace_mul_comm U] at k
  have q := mul_le_mul e k (by positivity) ((by positivity : 0 ≤ s*t*(residue V A B*U).trace.re^2).trans e)
  apply le_of_mul_le_mul_left _ (mul_pos hs ht)
  refine le_trans (le_of_eq ?_) (q.trans (le_of_eq ?_))
  · ring
  · have m : s^a*t^(1-a)*(t^a*s^(1-a)) = s*t := by
      rw [show s^a*t^(1-a)*(t^a*s^(1-a)) = s^a*s^(1-a)*(t^a*t^(1-a)) by ring,
        ← Real.rpow_add hs, ← Real.rpow_add ht, add_sub_cancel, Real.rpow_one, Real.rpow_one]
    linear_combination (transferConst a ^ 4 * gain a V A B * gain a V B A) * m

theorem regularize_product {x y z r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ s t : ℝ, 0 < s → 0 < t → s*x ≤ 1 → t*y ≤ 1 → s*t*z ≤ r) :
    z ≤ r*(x*y) := by
  let f := fun u : ℝ => r*((x+u)*(y+u))
  have hf : Continuous f := by unfold f; fun_prop
  have he : f 0 = r*(x*y) := by unfold f; rw [add_zero,add_zero]
  rw [← he]
  apply ge_of_tendsto ((hf.tendsto 0).mono_left nhdsWithin_le_nhds :
    Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with u hu
  have h₁ := add_pos_of_nonneg_of_pos hx hu.1
  have h₂ := add_pos_of_nonneg_of_pos hy hu.1
  have e := h _ _ (inv_pos.mpr h₁) (inv_pos.mpr h₂)
    ((inv_mul_le_iff₀ h₁).mpr (by linarith only [hu.1]))
    ((inv_mul_le_iff₀ h₂).mpr (by linarith only [hu.1]))
  rw [← mul_inv,inv_mul_le_iff₀ (mul_pos h₁ h₂),mul_comm _ r] at e
  exact e

theorem charged_transfer (hv : TP V) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : a ∈ Set.Ioo (0:ℝ) 1) (U : Matrix Y Y ℂ) :
    (residue V A B*U).trace.re^4 ≤
      transferConst a ^ 4 * (gain a V A B * gain a V B A) *
        (charge (push V A) U * charge (push V B) Uᴴ) :=
  regularize_product (charge_nonneg (push_psd V ha) U)
    (charge_nonneg (push_psd V hb) Uᴴ) fun _ _ => energy_product hv ha hb h

end QuantumImmanantPetz
