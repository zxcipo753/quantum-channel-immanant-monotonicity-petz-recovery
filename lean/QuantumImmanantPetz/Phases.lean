module

public import QuantumImmanantPetz.Optics

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! A Hermitian triad is specified by its three oriented edge entries.
Both orientations of the long cycle occur, with the opposite contribution
to the determinant test for a negative argument. -/

def triad (a b c : ℂ) := triple a (star a) b (star b) c (star c)

theorem triad_value (a b c : ℂ) :
    (triad a b c).permanent =
      ((1 + Complex.normSq a + Complex.normSq b + Complex.normSq c + 2*(a*b*c).re : ℝ) : ℂ) := by
  unfold triad
  rw [triple_sum, Complex.star_def,
    Complex.mul_conj, Complex.mul_conj, Complex.mul_conj]
  rw [add_assoc _ (a*b*c), ← map_mul, ← map_mul, Complex.add_conj]
  push_cast
  ring

def phased (u v w : ℂ) (x y z : ℝ) := triad (x*u) (y*v) (z*w)

theorem phased_value {u v w : ℂ} (hu : Complex.normSq u = 1) (hv : Complex.normSq v = 1)
    (hw : Complex.normSq w = 1) (x y z : ℝ) :
    (phased u v w x y z).permanent.re =
      1 + x^2 + y^2 + z^2 + 2*(u*v*w).re*x*y*z := by
  have e : (x:ℂ)*u*(y*v)*(z*w) = ((x*y*z : ℝ) : ℂ)*(u*v*w) := by push_cast; ring
  rw [phased, triad_value, Complex.ofReal_re, e, Complex.re_ofReal_mul]
  simp only [Complex.normSq_mul, Complex.normSq_ofReal, hu, hv, hw]
  ring

theorem phase_gain {u v w : ℂ} (hu : Complex.normSq u = 1) (hv : Complex.normSq v = 1)
    (hw : Complex.normSq w = 1) (hp : 0 ≤ (u*v*w).re)
    {x y z X Y Z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hX : x ≤ X) (hY : y ≤ Y) (hZ : z ≤ Z) :
    X^2-x^2 + (Y^2-y^2) + (Z^2-z^2) ≤
      (phased u v w X Y Z).permanent.re - (phased u v w x y z).permanent.re := by
  rw [phased_value hu hv hw, phased_value hu hv hw]
  have h := mul_le_mul (mul_le_mul hX hY hy (hx.trans hX)) hZ hz
    (mul_nonneg (hx.trans hX) (hy.trans hY))
  linarith only [mul_le_mul_of_nonneg_left h hp]

theorem phase_boundary {u v w : ℂ} (hu : Complex.normSq u = 1) (hv : Complex.normSq v = 1)
    (hw : Complex.normSq w = 1) :
    (∀ x y z X Y Z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x ≤ X → y ≤ Y → z ≤ Z →
      X ≤ 1/8 → Y ≤ 1/8 → Z ≤ 1/8 →
      (phased u v w x y z).permanent.re ≤ (phased u v w X Y Z).permanent.re) ↔
    0 ≤ (u*v*w).re := by
  constructor
  · intro h
    by_contra! hn
    let t := min (1/8) (-(u*v*w).re/64)
    have ht : 0 < t := lt_min (by norm_num) (by linarith)
    have e := h (1/8) (1/8) 0 (1/8) (1/8) t (by norm_num) (by norm_num) le_rfl le_rfl le_rfl
      ht.le le_rfl le_rfl (min_le_left _ _)
    rw [phased_value hu hv hw, phased_value hu hv hw] at e
    have hl : t ≤ -(u*v*w).re/64 := min_le_right _ _
    linarith only [e, mul_le_mul_of_nonneg_right hl ht.le, mul_neg_of_neg_of_pos hn ht]
  · intro h x y z X Y Z hx hy hz hX hY hZ _ _ _
    linarith only [phase_gain hu hv hw h hx hy hz hX hY hZ,
      pow_le_pow_left₀ hx hX 2, pow_le_pow_left₀ hy hY 2, pow_le_pow_left₀ hz hZ 2]

def pathTest (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2,1/8,t; 1/8,2,1/8; t,1/8,2]

theorem closing_edge :
    (pathTest (1/1024)).det - (pathTest 0).det = 15/524288 ∧
    (pathTest (1/1024)).det⁻¹ < (pathTest 0).det⁻¹ ∧
    (triple (1/8:ℝ) (1/8) (1/8) (1/8) (-1/1024) (-1/1024)).permanent <
      (triple (1/8:ℝ) (1/8) (1/8) (1/8) 0 0).permanent := by
  norm_num [Matrix.det_fin_three, pathTest, triple_sum]

end QuantumImmanantPetz
