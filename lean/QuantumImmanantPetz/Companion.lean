module

public import QuantumImmanantPetz.ReferenceTests
public import QuantumImmanantPetz.SmallPermanent

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Exact examples from the companion script. The cut parameter ranges
over a real interval and the ternary character is evaluated over Fin 3. -/

def cutH : Matrix (Fin 2) (Fin 2) ℝ := !![2,1;1,4]

def cutL (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1+2*t,t;t,2*t]

def cutG (t : ℝ) := (cutH + cutL t) * (cutH + cutL t) - cutH * cutH

theorem compression_example {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    0 < cutH.det ∧ 0 < (cutL t).det ∧
    cutL t - t • cutH = Matrix.diagonal ![1,-2*t] ∧
    cutH * cutL t ≠ cutL t * cutH ∧
    cutG t 0 0 - ((cutL t 0 0)^2 + 2*cutL t 0 0 * cutH 0 0) = t^2 + 2*t ∧
    cutG t ≠ cutL t * cutL t ∧
    t * (cutL t 0 0 + cutH 0 0)^2 ≤ 9 * cutG t 0 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [cutH,Matrix.det_fin_two]
  · norm_num [cutL,Matrix.det_fin_two]
    nlinarith
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [cutL,cutH,Matrix.diagonal_apply] <;> ring
  · intro h
    have e := congrFun (congrFun h 0) 1
    norm_num [cutL,cutH,Matrix.mul_apply,Fin.sum_univ_two] at e
    linarith
  · norm_num [cutG,cutL,cutH,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  · intro h
    have e := congrFun (congrFun h 0) 0
    norm_num [cutG,cutL,cutH,Matrix.mul_apply,Fin.sum_univ_two] at e
    linarith
  · norm_num [cutG,cutL,cutH,Matrix.mul_apply,Fin.sum_univ_two]
    linarith only [ht, sq_nonneg t, mul_le_mul_of_nonneg_right hu (sq_nonneg t)]

def foldSum (x y z : ℝ) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, (if a = b then (2:ℝ) else -1) *
    (if a = 0 then 1 else x) * (if b = 0 then 1 else y) * (if a+b = 0 then 1 else z)

theorem fold_polynomial (x y z : ℝ) :
    foldSum x y z = 2 - 2*x*y - 2*x*z - 2*y*z + 4*x*y*z := by
  norm_num [foldSum,Fin.sum_univ_three]
  ring

theorem fold_antitone {x y z X Y Z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hX : x ≤ X) (hY : y ≤ Y) (hZ : z ≤ Z)
    (uX : X ≤ 1) (uY : Y ≤ 1) (uZ : Z ≤ 1) :
    foldSum X Y Z ≤ foldSum x y z := by
  have h {u v : ℝ} (a : 0 ≤ u) (b : 0 ≤ v) (c : u ≤ 1) (d : v ≤ 1) :
      0 ≤ u*(1-v)+v*(1-u) :=
    add_nonneg (mul_nonneg a (sub_nonneg.mpr d)) (mul_nonneg b (sub_nonneg.mpr c))
  rw [fold_polynomial,fold_polynomial]
  linarith only [mul_nonneg (sub_nonneg.mpr hX) (h hy hz (hY.trans uY) (hZ.trans uZ)),
    mul_nonneg (sub_nonneg.mpr hY) (h (hx.trans hX) hz uX (hZ.trans uZ)),
    mul_nonneg (sub_nonneg.mpr hZ) (h (hx.trans hX) (hy.trans hY) uX uY)]

theorem half_turn_translation (k v : ℕ) (hv : v % 2 = 1) :
    let n := 2^(k+2)
    let r := 2^(k+1)
    ((v+r) % n) % 2 = 1 ∧ (-(v : ZMod n) + r) = -((v+r : ℕ) : ZMod n) := by
  intro n r
  have hn : n = r+r := by unfold r n; rw [pow_succ, mul_two]
  constructor
  · have h : 2 ∣ n := by rw [hn,← two_mul]; exact dvd_mul_right _ _
    have e : r % 2 = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      unfold r
      rw [pow_succ]
      exact dvd_mul_left _ _
    rw [Nat.mod_mod_of_dvd _ h,Nat.add_mod,hv,e]
  · have e : (r : ZMod n) + (r : ZMod n) = 0 := by
      rw [← Nat.cast_add,← hn,ZMod.natCast_self]
    rw [Nat.cast_add]
    linear_combination e

theorem incident_bound {a b c d e f A B C D E F : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (ha' : a ≤ A) (hb' : b ≤ B) (hc' : c ≤ C) (hd' : d ≤ D) (he' : e ≤ E) (hf' : f ≤ F)
    (up : A*B ≤ 1) (uq : C*D ≤ 1) (ur : E*F ≤ 1) :
    let δ := (triple A B C D E F).permanent - (triple a b c d e f).permanent
    (A-a)*(B-b)*max (A*B) (E*F)*max (A*B) (C*D) ≤ δ^2 := by
  intro δ
  have hA := ha.trans ha'
  have hB := hb.trans hb'
  have hC := hc.trans hc'
  have hD := hd.trans hd'
  have hE := he.trans he'
  have hF := hf.trans hf'
  have hu := mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')
  have hp := mul_nonneg hA hB
  have hq := mul_nonneg hC hD
  have hr := mul_nonneg hE hF
  have h₁ : (A-a)*B ≤ δ := by
    unfold δ
    rw [triple_sum,triple_sum]
    linarith only [mul_le_mul_of_nonneg_left hb' ha,mul_le_mul hc' hd' hd hC,
      mul_le_mul he' hf' hf hE,
      mul_le_mul (mul_le_mul ha' hc' hc hA) he' he (mul_nonneg hA hC),
      mul_le_mul (mul_le_mul hb' hd' hd hB) hf' hf (mul_nonneg hB hD)]
  have h₂ : (B-b)*A ≤ δ := by
    unfold δ
    rw [triple_sum,triple_sum]
    linarith only [mul_le_mul_of_nonneg_left ha' hb,mul_le_mul hc' hd' hd hC,
      mul_le_mul he' hf' hf hE,
      mul_le_mul (mul_le_mul ha' hc' hc hA) he' he (mul_nonneg hA hC),
      mul_le_mul (mul_le_mul hb' hd' hd hB) hf' hf (mul_nonneg hB hD)]
  have hd₀ := (mul_nonneg (sub_nonneg.mpr ha') hB).trans h₁
  have ht : (A-a)*(B-b)*(A*B) ≤ δ^2 := by
    linarith only [mul_le_mul h₁ h₂ (mul_nonneg (sub_nonneg.mpr hb') hA) hd₀]
  rcases le_total (E*F) (A*B) with u|u
  · rw [max_eq_left u]
    exact (mul_le_of_le_one_right (mul_nonneg hu hp) (max_le up uq)).trans ht
  rw [max_eq_right u]
  rcases le_total (C*D) (A*B) with v|v
  · rw [max_eq_left v, mul_right_comm]
    exact (mul_le_of_le_one_right (mul_nonneg hu hp) ur).trans ht
  rw [max_eq_right v]
  have h₃ := (two_triangles ha hb hc hd he hf ha' hb' hc' hd' he' hf').2
  change 4*((A-a)*(B-b))*(E*F)*(C*D) ≤ δ^2 at h₃
  linarith only [h₃, mul_nonneg (mul_nonneg hu hr) hq]

end QuantumImmanantPetz
