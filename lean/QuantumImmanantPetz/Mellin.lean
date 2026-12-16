module

public import QuantumImmanantPetz.Spectrum

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

open MeasureTheory

/-! Use Mathlib's scalar Lebesgue integral, including its integrability
and positivity theorems. All sums over eigenvalues are finite. -/

def mellin (a : ℝ) : ℝ := ∫ t in Set.Ioi 0, Real.rpowIntegrand₀₁ a t 1

def density (a t : ℝ) : ℝ := t ^ (a-1) / t

def layer (a x y t : ℝ) : ℝ := y * Real.rpowIntegrand₀₁ a t (x/y)

variable {a x y t : ℝ}

theorem mellin_pos (h : a ∈ Set.Ioo (0 : ℝ) 1) : 0 < mellin a :=
  Real.integral_rpowIntegrand₀₁_one_pos h

theorem layer_integrable (h : a ∈ Set.Ioo (0 : ℝ) 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IntegrableOn (layer a x y) (Set.Ioi 0) :=
  (Real.integrableOn_rpowIntegrand₀₁_Ioi h (div_nonneg hx hy)).const_mul y

theorem layer_eq (h : a ∈ Set.Ioo (0 : ℝ) 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) :
    layer a x y t = density a t * harmonic x y t := by
  rw [layer, Real.rpowIntegrand₀₁_eq_pow_div h ht.le (div_nonneg hx hy), density, harmonic]
  rcases hy.eq_or_lt with rfl | hp
  · simp
  · have hn := add_pos_of_nonneg_of_pos hx (mul_pos ht hp)
    have hd := add_pos_of_pos_of_nonneg ht (div_nonneg hx hp.le)
    field_simp
    ring

theorem layer_integral (h : a ∈ Set.Ioo (0 : ℝ) 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∫ t in Set.Ioi 0, layer a x y t) = ker a x y * mellin a := by
  unfold layer
  rw [integral_const_mul, Real.integral_rpowIntegrand₀₁_eq_rpow_mul_const h (div_nonneg hx hy)]
  rcases hy.eq_or_lt with rfl | hp
  · rw [zero_mul, ker_zero_right h.2, zero_mul]
  · rw [ker, Real.div_rpow hx hp.le, Real.rpow_sub hp, Real.rpow_one, mellin]
    ring

variable {X : Type} [Fintype X] [DecidableEq X] {A B : Matrix X X ℂ}

def integrand (ha : A.PosSemidef) (hb : B.PosSemidef) (a t : ℝ) : ℝ :=
  ∑ i, ∑ j, layer a (levels ha i) (levels hb j) t *
    Complex.normSq (((basis ha)ᴴ * basis hb) i j)

theorem integrand_integrable (h : a ∈ Set.Ioo (0 : ℝ) 1) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    IntegrableOn (integrand ha hb a) (Set.Ioi 0) := by
  unfold IntegrableOn integrand
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (layer_integrable h (level_nonneg ha i) (level_nonneg hb j)).mul_const _

theorem integrand_eq (h : a ∈ Set.Ioo (0 : ℝ) 1) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (ht : 0 < t) : integrand ha hb a t = density a t * minimumTest ha hb t := by
  unfold minimumTest integrand
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [layer_eq h (level_nonneg ha i) (level_nonneg hb j) ht, mul_assoc]

theorem integral_overlap (h : a ∈ Set.Ioo (0 : ℝ) 1) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (∫ t in Set.Ioi 0, integrand ha hb a t) = qOverlap a A B * mellin a := by
  let f := fun i j t => layer a (levels ha i) (levels hb j) t *
    Complex.normSq (((basis ha)ᴴ * basis hb) i j)
  have hi (i j : X) : IntegrableOn (f i j) (Set.Ioi 0) :=
    (layer_integrable h (level_nonneg ha i) (level_nonneg hb j)).mul_const _
  unfold integrand
  rw [integral_finsetSum univ (f := fun i t => ∑ j, f i j t)
    (fun i _ => integrable_finsetSum _ fun j _ => hi i j), qOverlap_spectral ha hb, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum univ (f := f i) (fun j _ => hi i j), sum_mul]
  refine sum_congr rfl fun j _ => ?_
  unfold f
  rw [integral_mul_const, layer_integral h (level_nonneg ha i) (level_nonneg hb j), mul_right_comm]

variable {Y E : Type} [Fintype Y] [DecidableEq Y] [Fintype E] {V : E → Matrix Y X ℂ}

theorem quantum_dpi (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hv : TP V) (h : a ∈ Set.Ioo (0 : ℝ) 1) :
    qOverlap a A B ≤ qOverlap a (push V A) (push V B) := by
  apply le_of_mul_le_mul_right _ (mellin_pos h)
  rw [← integral_overlap h ha hb, ← integral_overlap h (push_psd V ha) (push_psd V hb)]
  apply setIntegral_mono_on (integrand_integrable h ha hb)
    (integrand_integrable h (push_psd V ha) (push_psd V hb)) measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  rw [integrand_eq h ha hb ht, integrand_eq h _ _ ht]
  exact mul_le_mul_of_nonneg_left (test_dpi hv ha hb ht)
    (div_nonneg (Real.rpow_nonneg ht.le _) ht.le)

end QuantumImmanantPetz
