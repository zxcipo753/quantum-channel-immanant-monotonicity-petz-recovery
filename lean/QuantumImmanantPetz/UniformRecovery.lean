module

public import QuantumImmanantPetz.WeightedRecovery
public import QuantumImmanantPetz.PairSum

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

theorem eighth_estimate {e c n s d : ℝ} (he : 0 ≤ e) (hc : 0 ≤ c) (hn : 0 ≤ n)
    (hd : 0 ≤ d) (h : e^2 ≤ 4*c*s) (k : s^4 ≤ (2*n)^3 * (2*d)) :
    e ≤ 2 * Real.sqrt (2*c) * n ^ (3/8:ℝ) * d ^ (1/8:ℝ) := by
  apply (pow_le_pow_iff_left₀ he (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  have ec : (Real.sqrt (2*c))^8 = (2*c)^4 := by
    rw [show (8:ℕ) = 2*4 by decide, pow_mul, Real.sq_sqrt (by positivity)]
  have en : (n ^ (3/8:ℝ))^8 = n^3 := by
    rw [← Real.rpow_mul_natCast hn, show (3/8:ℝ) * (↑(8:ℕ)) = ↑(3:ℕ) by norm_num,
      Real.rpow_natCast]
  have ed : (d ^ (1/8:ℝ))^8 = d := by
    rw [← Real.rpow_mul_natCast hd, show (1/8:ℝ) * (↑(8:ℕ)) = 1 by norm_num, Real.rpow_one]
  rw [mul_pow, mul_pow, mul_pow, ec, en, ed]
  calc
    e^8 = (e^2)^4 := by ring
    _ ≤ (4*c*s)^4 := pow_le_pow_left₀ (sq_nonneg _) h 4
    _ = (4*c)^4*s^4 := mul_pow _ _ _
    _ ≤ (4*c)^4*((2*n)^3*(2*d)) := mul_le_mul_of_nonneg_left k (by positivity)
    _ = _ := by ring

variable {I : Type} [Fintype I] [DecidableEq I]

theorem gap_fourth {A B : Matrix I I ℝ} (ha : ∀ i j, 0 ≤ A i j)
    (hab : ∀ i j, A i j ≤ B i j) (da : ∀ i, A i i = 1) (db : ∀ i, B i i = 1) :
    (∑ i, ∑ j ∈ univ.erase i, Real.sqrt (min (B i j - A i j) (B j i - A j i))) ^ 4 ≤
      (2 * ((Fintype.card I).choose 2 : ℝ))^3 * (2 * (B.permanent - A.permanent)) := by
  let f := fun p : I × I => Real.sqrt (min (B p.1 p.2 - A p.1 p.2) (B p.2 p.1 - A p.2 p.1))
  have h (p : I × I) : f p ^ 4 ≤ pairLoss A B p.1 p.2 := by
    let i := p.1
    let j := p.2
    have hp := le_min (sub_nonneg.mpr (hab i j)) (sub_nonneg.mpr (hab j i))
    unfold f
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt hp, sq]
    exact (mul_le_mul (min_le_left _ _) ((min_le_right _ _).trans
      (sub_le_self _ (ha j i))) hp (sub_nonneg.mpr (hab i j))).trans (gap_times_reverse ha hab i j)
  have m := fourth_sum (arrows I) f
  rw [arrows_sum f, arrows_card, Nat.cast_mul, Nat.cast_ofNat] at m
  exact m.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum fun i _ => h i).trans (total_loss ha hab da db)) (by positivity))

theorem uniform_quantum {X Y E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] {ρ : I → Matrix X X ℂ} {V : E → Matrix Y X ℂ}
    (x : X) (j : I × Y) (hr : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1)
    (hv : TP V) {a : ℝ} (h : a ∈ Set.Ioo (0:ℝ) 1) :
    ∃ R : DecoderSpace I Y E → Matrix X Y ℂ, TP R ∧ ∀ i,
      traceSize (push R (push V (ρ i)) - ρ i) ≤
      2 * Real.sqrt (2 * transferConst a) * ((Fintype.card I).choose 2 : ℝ) ^ (3/8:ℝ) *
        ((quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent) ^ (1/8:ℝ) := by
  obtain ⟨R, hR, he⟩ := weighted_recovery x j hr ht hv h (p := fun _ => 1) (fun _ => zero_lt_one)
  simp only [one_mul, Real.sqrt_one] at he
  let A := quantumArray a ρ
  let B := quantumArray a (outputs V ρ)
  have ha (i k : I) : 0 ≤ A i k := qOverlap_nonneg (hr i) (hr k) a
  have hab (i k : I) : A i k ≤ B i k := quantum_dpi (hr i) (hr k) hv h
  have da (i : I) : A i i = 1 := by
    change qOverlap a (ρ i) (ρ i) = 1
    rw [qOverlap_self (hr i), ht, Complex.one_re]
  have db (i : I) : B i i = 1 := by
    change qOverlap a (push V (ρ i)) (push V (ρ i)) = 1
    rw [qOverlap_self (push_psd V (hr i)), push_trace hv, ht, Complex.one_re]
  refine ⟨R, hR, fun i => ?_⟩
  have hi := single_le_sum (f := fun k => traceSize (push R (push V (ρ k)) - ρ k)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  exact eighth_estimate (traceSize_nonneg _) (transferConst_nonneg a) (by positivity)
    (sub_nonneg.mpr (permanent_mono ha hab)) (hi.trans he) (gap_fourth ha hab da db)

end QuantumImmanantPetz
