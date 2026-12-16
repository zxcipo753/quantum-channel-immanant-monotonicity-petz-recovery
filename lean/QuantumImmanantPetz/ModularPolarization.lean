module

public import QuantumImmanantPetz.RotatedTests

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The mixed estimate uses all four complex polarizations. The diagonal
defect need not be real after rotation. Its unrotated real part supplies
the nonnegative quadratic majorant. -/

open scoped Real

variable {X Y E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] {A : Matrix X X ℂ} {V : E → Matrix Y X ℂ}

theorem pairing_add (A : Matrix X X ℂ) (t : ℝ) (U Z : Matrix X X ℂ) (c : ℂ) :
    pairing A t (U + c • Z) (U + c • Z) =
      pairing A t U U + star c * pairing A t U Z +
      c * pairing A t Z U + (c * star c) * pairing A t Z Z := by
  simp only [pairing,sandwich,rotateState,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
    Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
  ring

theorem rotation_add (V : E → Matrix Y X ℂ) (A : Matrix X X ℂ)
    (t : ℝ) (U Z : Matrix Y Y ℂ) (c : ℂ) :
    rotationDefect V A t (U + c • Z) (U + c • Z) =
      rotationDefect V A t U U + star c * rotationDefect V A t U Z +
      c * rotationDefect V A t Z U + (c * star c) * rotationDefect V A t Z Z := by
  have he : pull V (U+c • Z) = pull V U + c • pull V Z := by
    simp only [pull,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      sum_add_distrib,smul_sum]
  unfold rotationDefect
  rw [he,pairing_add,pairing_add]
  ring

theorem rotation_parallelogram (h : A.PosSemidef) (V : E → Matrix Y X ℂ)
    (U Z : Matrix Y Y ℂ) (c : ℂ) :
    balanceDefect V A (U + c • Z) + balanceDefect V A (U + (-c) • Z) =
      2 * (balanceDefect V A U + Complex.normSq c * balanceDefect V A Z) := by
  have e :
      rotationDefect V A 0 (U+c • Z) (U+c • Z) +
      rotationDefect V A 0 (U+(-c) • Z) (U+(-c) • Z) =
      2 * (rotationDefect V A 0 U U + (Complex.normSq c : ℂ) * rotationDefect V A 0 Z Z) := by
    rw [rotation_add,rotation_add,star_neg,Complex.star_def,← Complex.mul_conj]
    ring
  rw [← Complex.ofReal_ofNat 2] at e
  have k := congrArg Complex.re e
  simpa only [Complex.add_re,Complex.re_ofReal_mul,
    rotation_defect_zero h] using k

theorem polarized_identity (V : E → Matrix Y X ℂ) (A : Matrix X X ℂ)
    (t r : ℝ) (U Z : Matrix Y Y ℂ) :
    let F := fun c : ℂ => rotationDefect V A t (U+c • Z) (U+c • Z)
    (↑(4*r) : ℂ) * rotationDefect V A t U Z =
      (F r - F (-↑r)) + Complex.I * (F (Complex.I * r) - F (-(Complex.I * r))) := by
  intro F
  unfold F
  simp only [rotation_add,star_neg,star_mul']
  simp only [Complex.star_def,Complex.conj_ofReal,
    Complex.conj_I,Complex.ofReal_mul,Complex.ofReal_ofNat]
  linear_combination (2 * (r:ℂ) * (rotationDefect V A t U Z - rotationDefect V A t Z U)) *
    Complex.I_sq

private theorem four_triangle (a b c d : ℂ) :
    ‖a-b + Complex.I*(c-d)‖ ≤ ‖a‖ + ‖b‖ + (‖c‖ + ‖d‖) := by
  refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)
  rw [norm_mul,Complex.norm_I,one_mul]
  exact norm_sub_le _ _

theorem rotation_scaled (hv : TP V) (h : A.PosSemidef) (t : ℝ) {r : ℝ}
    (hr : 0 ≤ r) (U Z : Matrix Y Y ℂ) :
    r * ‖rotationDefect V A t U Z‖ ≤
      Real.cosh (π*t) * (balanceDefect V A U + r^2 * balanceDefect V A Z) := by
  let F := fun c : ℂ => rotationDefect V A t (U+c • Z) (U+c • Z)
  let w := Complex.I * (r:ℂ)
  have k (c : ℂ) : ‖F c‖ + ‖F (-c)‖ ≤
      Real.cosh (π*t) * (2 * (balanceDefect V A U + Complex.normSq c * balanceDefect V A Z)) := by
    rw [← rotation_parallelogram h,mul_add]
    exact add_le_add (rotation_diagonal hv h t _) (rotation_diagonal hv h t _)
  have e := (four_triangle (F r) (F (-↑r)) (F w) (F (-w))).trans (add_le_add (k r) (k w))
  have hw : Complex.normSq w = r^2 := by
    rw [Complex.normSq_eq_norm_sq,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
      Real.norm_eq_abs,sq_abs]
  have hr' : Complex.normSq r = r^2 := by
    rw [Complex.normSq_eq_norm_sq,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [hr',hw] at e
  have e' : ‖(↑(4*r) : ℂ) * rotationDefect V A t U Z‖ ≤
      2 * (Real.cosh (π*t) * (2 * (balanceDefect V A U + r^2 * balanceDefect V A Z))) := by
    rw [polarized_identity,two_mul]
    exact e
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at e'
  linarith only [e']

theorem rotation_mixed (hv : TP V) (h : A.PosSemidef) (ht : A.trace = 1)
    (t : ℝ) (U : Matrix Y Y ℂ) {Z : Matrix Y Y ℂ} (hz : contractive Z) :
    ‖rotationDefect V A t U Z‖ ≤ 2 * Real.cosh (π*t) * Real.sqrt (balanceDefect V A U) := by
  let c := Real.cosh (π*t)
  let n := ‖rotationDefect V A t U Z‖
  let r := n / (2*c)
  have hc : 0 < c := Real.cosh_pos _
  have hr : 0 ≤ r := div_nonneg (norm_nonneg _) (by positivity)
  have he : n = 2*c*r := (mul_div_cancel₀ _ (by positivity : (2:ℝ)*c ≠ 0)).symm
  have hg : 0 ≤ balanceDefect V A U := sub_nonneg.mpr (balance_pull hv h U)
  have hx : balanceDefect V A Z ≤ 1 :=
    (sub_le_self _ (balance_nonneg h _)).trans
      (balance_unit (push_psd V h) (by rw [push_trace hv,ht]) hz)
  have hh : r*n ≤ c*(balanceDefect V A U + r^2) := by
    refine (rotation_scaled hv h t hr U Z).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    exact add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg _) hx)
  rw [he] at hh
  have hsq : r^2 ≤ balanceDefect V A U := by
    apply le_of_mul_le_mul_left _ hc
    linarith only [hh]
  change n ≤ 2*c*_
  rw [he]
  exact mul_le_mul_of_nonneg_left (le_of_sq_le_sq (by rw [Real.sq_sqrt hg]; exact hsq)
    (Real.sqrt_nonneg _)) (by positivity)

end QuantumImmanantPetz
