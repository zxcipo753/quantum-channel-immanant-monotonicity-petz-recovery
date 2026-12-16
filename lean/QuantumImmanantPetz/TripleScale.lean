module

public import QuantumImmanantPetz.LocalizedPair
public import QuantumImmanantPetz.Companion
public import QuantumImmanantPetz.OrbitCorners

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Balancing the incident-edge bound and the transposition bound.
The interpolation can be done with natural powers throughout. -/

def localScale (c d x : ℝ) :=
  7 * Real.sqrt c * (d ^ (1/5:ℝ) + d ^ (1/8:ℝ) * x ^ (3/8:ℝ))

theorem incident_interpolation {g d t u : ℝ} (hg : 0 ≤ g) (hd : g ≤ d)
    (hm : g*t^10*u^10 ≤ d^2) :
    g*(t*u)^6 ≤ (d ^ (1/5:ℝ))^8 := by
  have hd' := hg.trans hd
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (5:ℕ) ≠ 0)).mp
  calc
    _ = g^2*(g*t^10*u^10)^3 := by ring
    _ ≤ d^2*(d^2)^3 := mul_le_mul (pow_le_pow_left₀ hg hd _)
      (pow_le_pow_left₀ (by positivity) hm _) (by positivity) (by positivity)
    _ = ((d ^ (1/5:ℝ))^8)^5 := by
      have e : (d ^ (1/5:ℝ))^5 = d := by
        rw [← Real.rpow_mul_natCast hd',show (1/5:ℝ)*(↑(5:ℕ)) = 1 by norm_num,Real.rpow_one]
      calc
        _ = d^8 := by ring
        _ = ((d ^ (1/5:ℝ))^5)^8 := by rw [e]
        _ = _ := by ring

theorem scale_inequality {c d g x r s t u : ℝ} (hc : 0 ≤ c) (hg : 0 ≤ g)
    (hd : g ≤ d) (hx : 0 ≤ x) (hr : 0 ≤ r) (hs : 0 ≤ s) (hr' : r ≤ 1) (hs' : s ≤ 1)
    (h₁ : r ≤ x+6*t^2) (h₂ : s ≤ x+6*u^2) (hm : g*t^10*u^10 ≤ d^2) :
    c^4*g*(r*s)^3 ≤ (localScale c d x)^8 := by
  have hd' := hg.trans hd
  let p := d ^ (1/5:ℝ)
  let q := d ^ (1/8:ℝ) * x ^ (3/8:ℝ)
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have eq : q^8 = d*x^3 := by
    unfold q
    rw [mul_pow,← Real.rpow_mul_natCast hd',← Real.rpow_mul_natCast hx,
      show (1/8:ℝ)*(↑(8:ℕ)) = 1 by norm_num,Real.rpow_one,
      show (3/8:ℝ)*(↑(8:ℕ)) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
  have he : (Real.sqrt c)^8 = c^4 := by
    rw [show (8:ℕ) = 2*4 by decide,pow_mul,Real.sq_sqrt hc]
  change _ ≤ (7 * Real.sqrt c * (p+q))^8
  rw [mul_pow (7 * Real.sqrt c),mul_pow 7,he,mul_comm ((7:ℝ)^8),mul_assoc (c^4),mul_assoc (c^4)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases h : r*s ≤ 2*x
  · have hq' := pow_le_pow_left₀ hq (le_add_of_nonneg_left hp) 8
    rw [eq] at hq'
    have hl := mul_le_mul hd (pow_le_pow_left₀ (mul_nonneg hr hs) h 3) (by positivity) hd'
    linarith only [hl,hq',show 0 ≤ (p+q)^8 by positivity]
  · have hr₁ := (lt_of_not_ge h).trans_le (mul_le_of_le_one_right hr hs')
    have hs₁ := (lt_of_not_ge h).trans_le (mul_le_of_le_one_left hs hr')
    have hr₂ : r ≤ 12*t^2 := by linarith only [hr₁,h₁]
    have hs₂ : s ≤ 12*u^2 := by linarith only [hs₁,h₂]
    have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hr hs)
      (mul_le_mul hr₂ hs₂ hs (by positivity)) 3) hg
    have hm' : g*(t*u)^6 ≤ (p+q)^8 := (incident_interpolation hg hd hm).trans
      (pow_le_pow_left₀ hp (le_add_of_nonneg_right hq) 8)
    linarith only [hl,hm',show 0 ≤ (p+q)^8 by positivity]

theorem ten_root {x : ℝ} (hx : 0 ≤ x) : (x^(1/10:ℝ))^10 = x := by
  rw [← Real.rpow_mul_natCast hx,show (1/10:ℝ)*(↑(10:ℕ)) = 1 by norm_num,Real.rpow_one]

variable {X : Type} [Fintype X] [DecidableEq X] {A B : Matrix X X ℂ}

theorem midpoint_tenth (ha : A.PosSemidef) (hb : B.PosSemidef)
    {a m : ℝ} (h : qOverlap a A B * qOverlap a B A ≤ m) :
    (root A*root B).trace.re ≤ (m^(1/10:ℝ))^5 := by
  have he : qOverlap (1/2) A B = (root A*root B).trace.re := by
    have r : Real.sqrt = fun x : ℝ => x^(1/2:ℝ) := funext Real.sqrt_eq_rpow
    rw [qOverlap,show (1:ℝ)-1/2=1/2 by norm_num,root,root,r]
  rw [← he]
  have k := (midpoint_product ha hb a).trans h
  have hm := (sq_nonneg _).trans k
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul,ten_root hm]
  exact k

end QuantumImmanantPetz
