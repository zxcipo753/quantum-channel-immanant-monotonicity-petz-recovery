module

public import QuantumImmanantPetz.ReadoutRisk

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder


/-! All binary tensor words. Bounding the largest posterior eigenvalue
by the square root of the purity suffices for the rational rate. -/

def letterAmp : Matrix (Fin 2) (Fin 2) ℝ := !![1,0; 3/5,4/5]

def letterBlock (x y z : Fin 2) : ℝ :=
  ∑ i, letterAmp i x ^ 2 * (letterAmp i y * letterAmp i z)

def letterCost : Fin 2 → ℝ := ![34/25 * (1-144/1156),16/25]

theorem letter_purity (x : Fin 2) :
    (∑ z, ∑ y, letterBlock x y z ^ 2) ≤ letterCost x ^ 2 := by
  fin_cases x <;> norm_num [letterBlock,letterCost,letterAmp,Fin.sum_univ_two]

theorem letter_cost_pos (x : Fin 2) : 0 ≤ letterCost x := by
  fin_cases x <;> norm_num [letterCost]

theorem letter_unit (i : Fin 2) : ∑ x, letterAmp i x ^ 2 = 1 := by
  fin_cases i <;> norm_num [Fin.sum_univ_two,letterAmp]

theorem letter_pos (i x : Fin 2) : 0 ≤ letterAmp i x := by
  fin_cases i <;> fin_cases x <;> norm_num [letterAmp]

variable {m : ℕ}

abbrev BitWord (m : ℕ) := Fin m → Fin 2

def wordAmp (i x : BitWord m) := ∏ k, letterAmp (i k) (x k)

def wordCost (x : BitWord m) := ∏ k, letterCost (x k)

theorem word_unit (i : BitWord m) : ∑ x, wordAmp i x ^ 2 = 1 := by
  simp only [wordAmp,← prod_pow]
  rw [← Fintype.prod_sum (κ := fun _ : Fin m => Fin 2) (fun k x => letterAmp (i k) x ^ 2)]
  simp only [letter_unit,prod_const_one]

theorem word_pos (i x : BitWord m) : 0 ≤ wordAmp i x :=
  prod_nonneg fun _ _ => letter_pos _ _

theorem posterior_tensor (x y z : BitWord m) :
    posteriorSum wordAmp x y z = (↑(∏ k, letterBlock (x k) (y k) (z k)) : ℂ) := by
  rw [posteriorSum,mix,Matrix.sum_apply]
  simp only [letterBlock]
  rw [Fintype.prod_sum (κ := fun _ : Fin m => Fin 2)
    (fun k i => letterAmp i (x k) ^ 2 * (letterAmp i (y k) * letterAmp i (z k))),
    Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_apply,smul_eq_mul,ray,Matrix.of_apply,← Complex.ofReal_mul,
    prod_mul_distrib,prod_mul_distrib,prod_pow]
  rfl

theorem posterior_purity (x : BitWord m) : hs (posteriorSum wordAmp x) ≤ wordCost x ^ 2 := by
  have he : hs (posteriorSum wordAmp x) =
      ∏ k, ∑ z, ∑ y, letterBlock (x k) y z ^ 2 := by
    rw [hs_sum,Fintype.prod_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [posterior_tensor,Complex.normSq_ofReal,← sq,prod_pow]
  rw [he,wordCost,← prod_pow]
  exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (fun _ _ => letter_purity _)

def readoutRate := (1 - 17/25 * (144/1156) : ℝ)

theorem word_cost_total (m : ℕ) :
    ∑ x : BitWord m, wordCost x = Fintype.card (BitWord m) * readoutRate^m := by
  have h : (∑ x, letterCost x) = 2 * readoutRate := by
    norm_num [letterCost,readoutRate,Fin.sum_univ_two]
  unfold wordCost BitWord
  rw [← Fintype.prod_sum (κ := fun _ : Fin m => Fin 2) (fun _ x => letterCost x)]
  simp only [h,prod_const,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat,mul_pow]

theorem word_array (m : ℕ) :
    let ρ : BitWord m → Matrix (BitWord m) (BitWord m) ℂ := fun i => ray (wordAmp i)
    fidelityArray ρ = fidelityArray (outputs readout ρ) := by
  intro ρ
  exact Matrix.ext fun i j =>
    readout_preserves (word_unit i) (word_unit j) (word_pos i) (word_pos j)

theorem word_risk {E : Type} [Fintype E] {R : E → Matrix (BitWord m) (BitWord m) ℂ}
    (hr : TP R) :
    ∃ i, 2*(1-readoutRate^m) ≤
      traceSize (push R (push readout (ray (wordAmp i))) - ray (wordAmp i)) :=
  readout_lower wordAmp word_unit wordCost (fun _ => prod_nonneg fun _ _ => letter_cost_pos _)
    posterior_purity _ (word_cost_total m) hr

theorem eighty_letters : (1.99:ℝ) < 2*(1-readoutRate^80) := by
  norm_num [readoutRate]

theorem limiting_readout :
    Filter.Tendsto (fun m : ℕ => 2*(1-readoutRate^m)) Filter.atTop (nhds 2) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ readoutRate by norm_num [readoutRate]) (by norm_num [readoutRate])
  simpa only [sub_zero,mul_one] using
    (tendsto_const_nhds (x := (2:ℝ))).mul ((tendsto_const_nhds (x := (1:ℝ))).sub h)

end QuantumImmanantPetz
