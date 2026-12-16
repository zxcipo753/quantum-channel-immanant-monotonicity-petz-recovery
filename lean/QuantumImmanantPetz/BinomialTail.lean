module

public import Mathlib

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Positive polynomial approximation of fractional powers. An
exact differential identity for the finite sum gives both error
bounds without differentiating a series at an endpoint. -/

open Filter Topology

def remainderFactor (a : ℝ) (m : ℕ) :=
  ∏ j ∈ range m, (1-a/((j:ℝ)+1))

def binomialWeight (a : ℝ) (j : ℕ) :=
  remainderFactor a j * a / ((j:ℝ)+1)

def powerApprox (a : ℝ) (m : ℕ) (x : ℝ) :=
  ∑ j ∈ range m, binomialWeight a j * (1-(1-x)^(j+1))

variable {a x : ℝ}

theorem remainder_succ (a : ℝ) (m : ℕ) :
    remainderFactor a (m+1) = remainderFactor a m - binomialWeight a m := by
  rw [remainderFactor,prod_range_succ,binomialWeight,remainderFactor]
  ring

theorem remainder_pos (ha : a ∈ Set.Ioo (0:ℝ) 1) (m : ℕ) : 0 < remainderFactor a m := by
  refine prod_pos fun j _ => sub_pos.mpr ((div_lt_one (by positivity : (0:ℝ) < j+1)).mpr ?_)
  exact ha.2.trans_le (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem remainder_limit (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (remainderFactor a) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop_of_neg (neg_neg_of_pos ha.1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => (remainder_pos ha n).le) ?_
  intro n
  change remainderFactor a n ≤ Real.exp (-a * ∑ i ∈ range n, (1 / (i + 1) : ℝ))
  rw [mul_sum,Real.exp_sum]
  refine prod_le_prod₀ (fun i _ => sub_nonneg.mpr
    ((div_le_one (by positivity : (0:ℝ) < i+1)).mpr
      (ha.2.le.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))))) (fun i _ => ?_)
  exact le_trans (le_of_eq (by ring)) (Real.add_one_le_exp (-a*(1/((i:ℝ)+1))))

theorem powerApprox_nonneg (ha : a ∈ Set.Ioo (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (m : ℕ) : 0 ≤ powerApprox a m x := by
  refine sum_nonneg fun j _ => mul_nonneg ?_ (sub_nonneg.mpr ?_)
  · exact div_nonneg (mul_nonneg (remainder_pos ha j).le ha.1.le) (by positivity)
  · exact pow_le_one₀ (sub_nonneg.mpr hx.2) (sub_le_self _ hx.1)

theorem approx_one (a : ℝ) (m : ℕ) : powerApprox a m 1 = 1 - remainderFactor a m := by
  induction m with
  | zero => simp [powerApprox,remainderFactor]
  | succ m ih =>
    rw [remainder_succ,powerApprox,sum_range_succ,← powerApprox,ih]
    simp only [sub_self,zero_pow (Nat.succ_ne_zero m),sub_zero,mul_one]
    ring

theorem approx_slope (a : ℝ) (m : ℕ) (x : ℝ) :
    ∃ d : ℝ, HasDerivAt (powerApprox a m) d x ∧
      x*d = a*(powerApprox a m x + remainderFactor a m*(1-(1-x)^m)) := by
  induction m with
  | zero =>
    refine ⟨0,?_,?_⟩
    · have h0 : powerApprox a 0 = fun _ => (0 : ℝ) := by funext y; simp [powerApprox]
      rw [h0]
      exact hasDerivAt_const x (0 : ℝ)
    · simp [powerApprox]
  | succ m ih =>
    obtain ⟨d,hd,he⟩ := ih
    have h : HasDerivAt (fun y : ℝ => 1-(1-y)^(m+1)) (((m:ℝ)+1)*(1-x)^m) x := by
      have ht := ((((hasDerivAt_id' x).const_sub 1).pow (m+1)).const_sub 1)
      simpa using ht
    have h' : powerApprox a (m+1) = fun y =>
        powerApprox a m y + binomialWeight a m * (1-(1-y)^(m+1)) := by
      funext y
      rw [powerApprox,sum_range_succ,powerApprox]
    rw [h']
    refine ⟨_,hd.add (h.const_mul _),?_⟩
    have hb : binomialWeight a m * ((m:ℝ)+1) = remainderFactor a m * a :=
      div_mul_cancel₀ _ (by positivity : ((m:ℝ)+1) ≠ 0)
    rw [mul_add,he,remainder_succ,← mul_assoc (binomialWeight a m),hb,pow_succ]
    ring

theorem approx_ratio (a : ℝ) (m : ℕ) (c : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (powerApprox a m y + c)/y^a)
      (a*(remainderFactor a m*(1-(1-x)^m)-c)/(x*x^a)) x := by
  obtain ⟨d,hd,he⟩ := approx_slope a m x
  have hp := Real.rpow_pos_of_pos hx a
  have h := (hd.add_const c).div (Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')) hp.ne'
  rw [Real.rpow_sub_one hx.ne'] at h
  convert h using 1
  field_simp
  linear_combination -he

theorem approx_error (ha : a ∈ Set.Ioo (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (m : ℕ) : 0 ≤ x^a - powerApprox a m x ∧ x^a - powerApprox a m x ≤ remainderFactor a m := by
  have hr := remainder_pos ha m
  rcases hx.1.eq_or_lt with e|h
  · subst x
    simp [powerApprox,Real.zero_rpow ha.1.ne',hr.le]
  have d (c : ℝ) (y : ℝ) (hy : y ∈ Set.Icc x 1) := approx_ratio a m c (h.trans_le hy.1)
  let r := remainderFactor a m
  have h₁ := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x (1:ℝ))
    (f := fun y => (powerApprox a m y + 0)/y^a)
    (f' := fun y => a*(r*(1-(1-y)^m)-0)/(y*y^a))
    (fun y hy => (d 0 y hy).continuousAt.continuousWithinAt)
    (fun y hy => (d 0 y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => by
      have he : y ∈ Set.Icc x 1 := interior_subset hy
      have hp := h.trans_le he.1
      rw [sub_zero]
      exact div_nonneg (mul_nonneg ha.1.le (mul_nonneg hr.le (sub_nonneg.mpr
        (pow_le_one₀ (sub_nonneg.mpr he.2) (sub_le_self _ hp.le))))) (by positivity))
  have h₂ := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x (1:ℝ))
    (f := fun y => (powerApprox a m y + r)/y^a)
    (f' := fun y => a*(r*(1-(1-y)^m)-r)/(y*y^a))
    (fun y hy => (d r y hy).continuousAt.continuousWithinAt)
    (fun y hy => (d r y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => by
      have he : y ∈ Set.Icc x 1 := interior_subset hy
      have hp := h.trans_le he.1
      have e : r*(1-(1-y)^m) ≤ r := mul_le_of_le_one_right hr.le
        (sub_le_self _ (pow_nonneg (sub_nonneg.mpr he.2) _))
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos ha.1.le (sub_nonpos.mpr e)) (by positivity))
  have h₃ := h₁ (Set.left_mem_Icc.mpr hx.2) (Set.right_mem_Icc.mpr hx.2) hx.2
  have h₄ := h₂ (Set.left_mem_Icc.mpr hx.2) (Set.right_mem_Icc.mpr hx.2) hx.2
  simp only [r,approx_one,Real.one_rpow,div_one,add_zero,sub_add_cancel] at h₃ h₄
  have hp := Real.rpow_pos_of_pos h a
  exact ⟨sub_nonneg.mpr ((div_le_one hp).mp (h₃.trans (sub_le_self _ hr.le))),
    by linarith only [(one_le_div hp).mp h₄]⟩

end QuantumImmanantPetz
