module

public import QuantumImmanantPetz.CompressedTrace

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The spectral bound at a single scale and its dyadic envelope. -/

def dyadicRatio := ((1:ℝ)/2) ^ (1/8:ℝ)

def scaleBudget (c d l : ℝ) := 252 * Real.sqrt c *
  (d ^ (1/5:ℝ) + d ^ (1/8:ℝ) * l ^ (3/8:ℝ))

theorem dyadic_bounds : 0 < dyadicRatio ∧ dyadicRatio < 1 := by
  unfold dyadicRatio
  exact ⟨by positivity,Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)⟩

theorem scale_decay {η l c d x : ℝ} (hη : 0 < η) (he : η ≤ 1) (hl : 0 ≤ l) (hd : 0 ≤ d)
    (hx : 0 ≤ x) (h : η*x ≤ 2*l) :
    18*Real.sqrt η*localScale c d x ≤ η^(1/8:ℝ)*scaleBudget c d l := by
  have h₁ : Real.sqrt η ≤ η^(1/8:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hη he (by norm_num)
  have h₂ : Real.sqrt η*x^(3/8:ℝ) ≤ η^(1/8:ℝ)*(2*l^(3/8:ℝ)) := by
    have e : Real.sqrt η = η^(1/8:ℝ) * η^(3/8:ℝ) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_add hη]
      norm_num
    rw [e,mul_assoc,← Real.mul_rpow hη.le hx]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh := Real.rpow_le_rpow (mul_nonneg hη.le hx) h (by norm_num : (0:ℝ) ≤ 3/8)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hl] at hh
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  unfold localScale scaleBudget
  have h₃ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ Real.sqrt c * d^(1/5:ℝ))
  have h₄ := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ Real.sqrt c * d^(1/8:ℝ))
  linarith only [h₃,h₄,show 0 ≤ η^(1/8:ℝ)*Real.sqrt c*d^(1/5:ℝ) by positivity]

variable {J : Type} [Fintype J] [DecidableEq J] {P L H : Matrix J J ℂ} {η : ℝ}

def windowValue (Q L H : Matrix J J ℂ) (η : ℝ) := (Q*(L-(η:ℂ) • H)).trace.re

omit [DecidableEq J] in
theorem window_formula (hp : OrthoCut P) (L H : Matrix J J ℂ) (η : ℝ) :
    windowValue P L H η = (compressBy P L).trace.re-η*(compressBy P H).trace.re := by
  rw [windowValue,Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,
    Complex.sub_re,Complex.re_ofReal_mul,compressBy,compressBy,
    Matrix.trace_mul_cycle P L P,Matrix.trace_mul_cycle P H P,hp.idem]

theorem Window.maximum (hp : Window P L H η) {Q : Matrix J J ℂ} (hq : OrthoCut Q) :
    windowValue Q L H η ≤ windowValue P L H η := by
  let D := L-(η:ℂ) • H
  have h₁ := trace_positive_pair hq.compl.psd hp.left
  have h₂ := trace_positive_pair hq.psd hp.right
  have hc : D*(1-P) = D-P*D := by rw [Matrix.mul_sub,Matrix.mul_one,hp.commute]
  change 0 ≤ ((1-Q)*(P*D)).trace.re at h₁
  change 0 ≤ (Q * -(D*(1-P))).trace.re at h₂
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,Complex.sub_re] at h₁
  rw [hc,Matrix.mul_neg,Matrix.mul_sub,Matrix.trace_neg,Matrix.trace_sub,
    Complex.neg_re,Complex.sub_re] at h₂
  change (Q*D).trace.re ≤ (P*D).trace.re
  linarith only [h₁,h₂]

theorem Window.lower (hp : Window P L H η) :
    L.trace.re ≤ windowValue P L H η + η*H.trace.re := by
  have h := hp.maximum (show OrthoCut (1 : Matrix J J ℂ) from
    ⟨Matrix.conjTranspose_one, Matrix.one_mul _⟩)
  rw [windowValue,Matrix.one_mul,Matrix.trace_sub,Matrix.trace_smul,
    smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul] at h
  exact sub_le_iff_le_add.mp h

end QuantumImmanantPetz
