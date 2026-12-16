module

public import QuantumImmanantPetz.PrivateAtoms

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Scalar reference-channel estimates and the finite rotation products
from the companion calculations. -/

theorem resolvent_tail_scalar {x y v w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : 0 < v)
    (hw : 0 < w) (h : w*x ≤ y) :
    v^2 * (y * (x/(x+v*y))^2) ≤ x^2/y ∧ x^2/y ≤ x/w := by
  rcases hy.eq_or_lt with e|hp
  · have ex : x = 0 := le_antisymm (nonpos_of_mul_nonpos_right (h.trans e.ge) hw) hx
    rw [← e,ex]
    norm_num
  have hn : 0 < x+v*y := add_pos_of_nonneg_of_pos hx (mul_pos hv hp)
  constructor
  · have he : v*y*(x/(x+v*y)) ≤ x := by
      rw [← mul_div_assoc,div_le_iff₀ hn]
      linarith only [sq_nonneg x]
    have hs := pow_le_pow_left₀ (mul_nonneg (mul_pos hv hp).le (div_nonneg hx hn.le)) he 2
    rw [le_div_iff₀ hp]
    linarith only [hs]
  · rw [div_le_div_iff₀ hp hw]
    linarith only [mul_le_mul_of_nonneg_left h hx]

theorem reference_tail {X : Type} [Fintype X] {p s : X → ℝ} (hp : Law p)
    (hs : ∀ i, 0 ≤ s i) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (h : ∀ i, w*p i ≤ s i) :
    v^2 * (∑ i, s i * (p i/(p i+v*s i))^2) ≤ ∑ i, p i^2 / s i ∧
      ∑ i, p i^2/s i ≤ 1/w := by
  have ht (i : X) := resolvent_tail_scalar (hp.1 i) (hs i) hv hw (h i)
  rw [mul_sum]
  exact ⟨sum_le_sum fun i _ => (ht i).1, (sum_le_sum fun i _ => (ht i).2).trans_eq
    (by rw [← sum_div,hp.2])⟩

def rotationTerm (s : ℝ) (k : ℕ) : ℝ := (k+1/2:ℝ)^2 / ((k+1/2:ℝ)^2+s^2)

theorem rotation_product (s : ℝ) (n : ℕ) :
    let r := ∏ k ∈ range (n+1), rotationTerm s k
    0 < r ∧ r ≤ 1/(1+4*s^2) ∧ (r = 1 ↔ s = 0) := by
  intro r
  have hp (k : ℕ) : 0 < rotationTerm s k := by unfold rotationTerm; positivity
  have hu (k : ℕ) : rotationTerm s k ≤ 1 := by
    unfold rotationTerm
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_right (sq_nonneg s)
  have hz : rotationTerm s 0 = 1/(1+4*s^2) := by
    unfold rotationTerm
    rw [Nat.cast_zero,zero_add,div_eq_div_iff (by positivity) (by positivity)]
    ring
  have h : r ≤ 1/(1+4*s^2) := by
    unfold r
    rw [← mul_prod_erase _ _ (show 0 ∈ range (n+1) by simp),← hz]
    exact mul_le_of_le_one_right (hp _).le (prod_le_one₀ (fun _ _ => (hp _).le) (fun _ _ => hu _))
  refine ⟨prod_pos (fun _ _ => hp _),h,?_⟩
  constructor
  · intro he
    rw [he,le_div_iff₀ (by positivity)] at h
    nlinarith
  · intro he
    apply prod_eq_one
    intro k _
    rw [rotationTerm,he,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,div_self (by positivity)]

def erasure (t : ℝ) : Matrix (Fin 2) (Fin 3) ℝ := !![1-t,0,t; 0,1-t,t]

def biasedPrior : Fin 2 → ℝ := ![1/4,3/4]

def biasedReverse : Matrix (Fin 3) (Fin 2) ℝ := !![1,0;0,1;1/4,3/4]

theorem reference_erasure {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Stoch (erasure t) ∧ Stoch biasedReverse ∧
    (∀ i j, biasedPrior i * erasure t i j =
      (∑ k, biasedPrior k * erasure t k j) * biasedReverse j i) ∧
    distance ((erasure t * biasedReverse) 0) (atom 0) = 3*t/2 ∧
    distance ((erasure t * biasedReverse) 1) (atom 1) = t/2 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    constructor
    · intro j
      fin_cases i <;> fin_cases j <;> norm_num [erasure] <;> linarith only [ht.1,ht.2]
    · fin_cases i <;> norm_num [erasure,Fin.sum_univ_three]
  · intro i
    constructor
    · intro j
      fin_cases i <;> fin_cases j <;> norm_num [biasedReverse]
    · fin_cases i <;> norm_num [biasedReverse,Fin.sum_univ_two]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [biasedPrior,biasedReverse,erasure,Fin.sum_univ_two] <;> ring
  · norm_num [distance,atom,erasure,biasedReverse,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_three]
    simp only [abs_eq_max_neg,_root_.max_def]
    split_ifs <;> linarith [ht.1,ht.2]
  · norm_num [distance,atom,erasure,biasedReverse,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_three]
    simp only [abs_eq_max_neg,_root_.max_def]
    split_ifs <;> linarith [ht.1,ht.2]

end QuantumImmanantPetz
