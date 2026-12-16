module

public import QuantumImmanantPetz.CanonicalOptics

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Diagonal congruence by the inverse square roots of the three
positive observation weights leaves positive diagonal parameters. The
common sign is absorbed into all three phases. -/

def triadTest (u v w : ℂ) (a b c x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(a:ℂ),-x*u,-z*star w; -x*star u,(b:ℂ),-y*v; -z*w,-y*star v,(c:ℂ)]

variable {u v w : ℂ}

theorem triad_det (hu : Complex.normSq u = 1) (hv : Complex.normSq v = 1)
    (hw : Complex.normSq w = 1) (a b c x y z : ℝ) :
    (triadTest u v w a b c x y z).det =
    ((a*b*c - c*x^2 - a*y^2 - b*z^2 - 2*(u*v*w).re*x*y*z : ℝ) : ℂ) := by
  have su : u*star u = 1 := by rw [Complex.star_def,Complex.mul_conj,hu,Complex.ofReal_one]
  have sv : v*star v = 1 := by rw [Complex.star_def,Complex.mul_conj,hv,Complex.ofReal_one]
  have sw : w*star w = 1 := by rw [Complex.star_def,Complex.mul_conj,hw,Complex.ofReal_one]
  have e : u*v*w + star u*star v*star w = (↑(2*(u*v*w).re) : ℂ) := by
    simp only [Complex.star_def,← map_mul,Complex.add_conj]
  rw [Matrix.det_fin_three]
  change (a:ℂ)*b*c - (a:ℂ)*(-y*v)*(-y*star v) - (-x*u)*(-x*star u)*c +
    (-x*u)*(-y*v)*(-z*w) + (-z*star w)*(-x*star u)*(-y*star v) -
    (-z*star w)*b*(-z*w) = _
  push_cast at e ⊢
  linear_combination - (c:ℂ)*x^2*su - (a:ℂ)*y^2*sv - (b:ℂ)*z^2*sw - (x:ℂ)*y*z*e

theorem triad_slope (hu : Complex.normSq u = 1) (hv : Complex.normSq v = 1)
    (hw : Complex.normSq w = 1) (h : 0 ≤ (u*v*w).re)
    {a b c x y z X Y Z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hX : x ≤ X) (hY : y ≤ Y) (hZ : z ≤ Z) :
    c*(X^2-x^2)+a*(Y^2-y^2)+b*(Z^2-z^2) ≤
      (triadTest u v w a b c x y z).det.re - (triadTest u v w a b c X Y Z).det.re := by
  rw [triad_det hu hv hw,triad_det hu hv hw,Complex.ofReal_re,Complex.ofReal_re]
  have e := mul_le_mul (mul_le_mul hX hY hy (hx.trans hX)) hZ hz
    (mul_nonneg (hx.trans hX) (hy.trans hY))
  linarith only [mul_le_mul_of_nonneg_left e h]

theorem triad_det_criterion (hu : Complex.normSq u = 1) (hv : Complex.normSq v = 1)
    (hw : Complex.normSq w = 1) :
    (∀ a b c x y z X Y Z : ℝ, 0 < a → 0 < b → 0 < c → 0 ≤ x → 0 ≤ y → 0 ≤ z →
      x ≤ X → y ≤ Y → z ≤ Z →
      0 < (triadTest u v w a b c x y z).det.re →
      0 < (triadTest u v w a b c X Y Z).det.re →
      (triadTest u v w a b c x y z).det.re⁻¹ ≤ (triadTest u v w a b c X Y Z).det.re⁻¹) ↔
    0 ≤ (u*v*w).re := by
  constructor
  · intro h
    by_contra! hn
    let t := -(u*v*w).re / 2
    have ht : 0 < t := by unfold t; linarith only [hn]
    have e₀ : (triadTest u v w 2 2 2 1 1 0).det.re = 4 := by
      rw [triad_det hu hv hw,Complex.ofReal_re]
      ring
    have e₁ : (triadTest u v w 2 2 2 1 1 t).det.re = 4 + 2*t^2 := by
      rw [triad_det hu hv hw,Complex.ofReal_re]
      unfold t
      ring
    have h₀ : 0 < (triadTest u v w 2 2 2 1 1 0).det.re := by rw [e₀]; norm_num
    have h₁ : 0 < (triadTest u v w 2 2 2 1 1 t).det.re := by rw [e₁]; positivity
    have e := (inv_le_inv₀ h₀ h₁).mp (h 2 2 2 1 1 0 1 1 t (by norm_num) (by norm_num)
      (by norm_num) zero_le_one zero_le_one le_rfl le_rfl le_rfl ht.le h₀ h₁)
    rw [e₀,e₁] at e
    linarith only [e,sq_pos_of_pos ht]
  · intro h a b c x y z X Y Z ha hb hc hx hy hz hX hY hZ hp hq
    apply (inv_le_inv₀ hp hq).mpr
    have m := triad_slope (a := a) (b := b) (c := c) hu hv hw h hx hy hz hX hY hZ
    exact sub_nonneg.mp ((add_nonneg (add_nonneg
      (mul_nonneg hc.le (sub_nonneg.mpr (pow_le_pow_left₀ hx hX 2)))
      (mul_nonneg ha.le (sub_nonneg.mpr (pow_le_pow_left₀ hy hY 2))))
      (mul_nonneg hb.le (sub_nonneg.mpr (pow_le_pow_left₀ hz hZ 2)))).trans m)

theorem signed_cycle (u v w : ℂ) (s : ℝ) :
    ((s:ℂ)*u*(s*v)*(s*w)).re = s^3 * (u*v*w).re := by
  rw [show (s:ℂ)*u*(s*v)*(s*w) = ((s^3:ℝ):ℂ)*(u*v*w) by push_cast; ring,
    Complex.re_ofReal_mul]

end QuantumImmanantPetz
