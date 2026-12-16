module

public import QuantumImmanantPetz.DyadicWindow

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

def tripleA (c : ℝ) := 432*Real.sqrt c*(2880:ℝ)^(3/8:ℝ)

def tripleB (c : ℝ) := 4*tripleA c/(1-dyadicRatio)

theorem transferConst_one {a : ℝ} (h : a ∈ Set.Ioo (0:ℝ) 1) : 1 ≤ transferConst a := by
  let p : Fin 2 → ℝ := ![1,0]
  let q : Fin 2 → ℝ := ![0,1]
  have hp : Law p := by
    constructor
    · intro i
      fin_cases i <;> norm_num [p]
    · norm_num [p,Fin.sum_univ_two]
  have hq : Law q := by
    constructor
    · intro i
      fin_cases i <;> norm_num [q]
    · norm_num [q,Fin.sum_univ_two]
  let A := diagonalState p
  let B := diagonalState q
  have hA := diagonal_trace hp
  have hB := diagonal_trace hq
  let V := eraseTo (Y := Fin 2) ()
  have hv : TP V := eraseTo_tp ()
  have he : push V A = push V B := by
    have k : (push V A).trace = (push V B).trace := by rw [push_trace hv,push_trace hv,hA,hB]
    ext i j
    obtain rfl := Subsingleton.elim i ()
    obtain rfl := Subsingleton.elim j ()
    simpa only [Matrix.trace,Fintype.sum_unique,Matrix.diag_apply] using k
  have hz {b : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) 1) : qOverlap b A B = 0 := by
    rw [diagonal_overlap hp hq,overlap,Fin.sum_univ_two]
    change 1^b*(0:ℝ)^(1-b)+0^b*1^(1-b) = 0
    rw [Real.zero_rpow (sub_pos.mpr hb.2).ne',Real.zero_rpow hb.1.ne',mul_zero,zero_mul,add_zero]
  have h₁ : contractive (1 : Matrix Unit Unit ℂ) :=
    iso_short (by rw [Matrix.conjTranspose_one,Matrix.one_mul])
  have hf : (root A * root B).trace.re = 0 := by
    have k := hz (by norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1)
    have r : Real.sqrt = fun x : ℝ => x ^ (1/2:ℝ) := funext Real.sqrt_eq_rpow
    rw [qOverlap,show (1:ℝ)-1/2=1/2 by norm_num] at k
    rw [root,root,r]
    exact k
  have e := quantitative_transfer hv (diagonal_psd hp) (diagonal_psd hq) hA hB h₁ h
  change |(residue V A B * 1).trace.re| ≤ transferConst a *
    Real.sqrt (qOverlap a (push V A) (push V B) - qOverlap a A B) at e
  rw [Matrix.mul_one,residue,he,root_sq (push_psd V (diagonal_psd hq)),Matrix.trace_sub,
    push_trace hv,push_trace hv,Complex.sub_re,hf,hB,Complex.one_re,sub_zero,abs_one,
    qOverlap_self (push_psd V (diagonal_psd hq)),push_trace hv,hB,Complex.one_re,hz h,
    sub_zero,Real.sqrt_one,mul_one] at e
  exact e

theorem tripleB_bounds {c : ℝ} (hc : 1 ≤ c) :
    1 ≤ 2*tripleB c ∧ 252*Real.sqrt c ≤ 4*tripleA c := by
  have hm : 1 ≤ Real.sqrt c := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hc
  have hp : 1 ≤ (2880:ℝ)^(3/8:ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have e : 252*Real.sqrt c ≤ 4*tripleA c := by
    unfold tripleA
    linarith only [hm,mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg c)]
  refine ⟨?_,e⟩
  rw [tripleB,← mul_div_assoc,le_div_iff₀ (sub_pos.mpr dyadic_bounds.2)]
  linarith only [e,hm,dyadic_bounds.1]

theorem fifth_absorb {l d z : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ d) (hz : 1 ≤ z)
    (h : 2*l ≤ z*(d^(1/5:ℝ) + d^(1/8:ℝ)*l^(3/8:ℝ))) :
    l ≤ z^(8/5:ℝ)*d^(1/5:ℝ) := by
  have hz₀ := zero_le_one.trans hz
  by_cases k : l ≤ z*d^(1/5:ℝ)
  · exact k.trans (mul_le_mul_of_nonneg_right
      (Real.self_le_rpow_of_one_le hz (by norm_num)) (by positivity))
  have hl' : 0 < l := lt_of_le_of_lt (by positivity) (lt_of_not_ge k)
  have he : l ≤ z*d^(1/8:ℝ)*l^(3/8:ℝ) := by linarith only [h,lt_of_not_ge k]
  have e := pow_le_pow_left₀ hl he 8
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hd,← Real.rpow_mul_natCast hl,
    show (1/8:ℝ)*(↑(8:ℕ)) = 1 by norm_num,Real.rpow_one,
    show (3/8:ℝ)*(↑(8:ℕ)) = ↑(3:ℕ) by norm_num,Real.rpow_natCast] at e
  apply (pow_le_pow_iff_left₀ hl (by positivity) (by decide : (5:ℕ) ≠ 0)).mp
  rw [mul_pow,← Real.rpow_mul_natCast hd,← Real.rpow_mul_natCast hz₀,
    show (1/5:ℝ)*(↑(5:ℕ)) = 1 by norm_num,Real.rpow_one,
    show (8/5:ℝ)*(↑(5:ℕ)) = ↑(8:ℕ) by norm_num,Real.rpow_natCast]
  apply le_of_mul_le_mul_right _ (pow_pos hl' 3)
  rw [← pow_add]
  exact e

theorem fifth_bound {l d c : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ d) (hc : 1 ≤ c)
    (h : l ≤ scaleBudget c d l/(1-dyadicRatio)) :
    l ≤ (2*tripleB c)^(8/5:ℝ)*d^(1/5:ℝ) := by
  apply fifth_absorb hl hd (tripleB_bounds hc).1
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_assoc, tripleB,div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr dyadic_bounds.2).le
  exact mul_le_mul_of_nonneg_right (tripleB_bounds hc).2 (by positivity)

end QuantumImmanantPetz
