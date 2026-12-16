module

public import QuantumImmanantPetz.SharedPowers

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Nonempty D] {H : Subgroup (Perm I)} {U : H →* unitary (Matrix D D ℂ)}
    {v : I → I} {a b c : I} {t : ℝ}

theorem before_zero (hu : irreducible U) (hm : minimalLetter U v c)
    (ha : a ∈ letters v) (hb : b ∈ letters v) (hc : c ∈ letters v)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ht : 0 < t) :
    sector U (word (powerRows (splitInput a b c v) t)) = 0 := by
  let C := fun i j => (beforeCoeff a b c t i j : ℂ)
  have he (i j : I) (h : C (v i) j ≠ 0) : j = v i ∨ (v i = c ∧ j ∈ letters v) := by
    by_cases e : v i = c
    · refine Or.inr ⟨e,?_⟩
      by_contra hj
      have h₁ : a ≠ j := fun eh => hj (eh ▸ ha)
      have h₂ : b ≠ j := fun eh => hj (eh ▸ hb)
      exact h (by simp [C,beforeCoeff,e,atom,h₁,h₂])
    · left
      by_contra hj
      exact h (by simp [C, beforeCoeff, e, atom, Ne.symm hj])
  obtain ⟨i,_,hi⟩ := mem_image.mp hc
  have e : C (v i) (v i) = 0 := by simp [C,beforeCoeff,hi,atom,hac,hbc]
  funext w
  rw [split_power_rows hab c v ht,minimal_expansion hu hm C basisLetter he,
    prod_eq_zero (mem_univ i) e,zero_mul]
  rfl

def sharedFactor (a b c : I) (v : I → I) (t : ℝ) := ∏ i, afterCoeff a b c t (v i) (v i)

theorem after_image (hu : irreducible U) (hm : minimalLetter U v c)
    (ha : a ∈ letters v) (hb : b ∈ letters v) (hc : c ∈ letters v)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ht : 0 < t) :
    sector U (word (powerRows (splitInput a b c v * sharedChannel a b c) t)) =
      (sharedFactor a b c v t : ℂ) • sector U (word (sharedLetter a b c ∘ v)) := by
  let C := fun i j => (afterCoeff a b c t i j : ℂ)
  have he (i j : I) (h : C (v i) j ≠ 0) : j = v i ∨ (v i = c ∧ j ∈ letters v) := by
    by_cases e : v i = c
    · refine Or.inr ⟨e,?_⟩
      by_contra hj
      have h₁ : a ≠ j := fun eh => hj (eh ▸ ha)
      have h₂ : b ≠ j := fun eh => hj (eh ▸ hb)
      have h₃ : c ≠ j := fun eh => hj (eh ▸ hc)
      exact h (by simp [C,afterCoeff,e,atom,h₁,h₂,h₃])
    · left
      by_contra hj
      exact h (by simp [C, afterCoeff, e, atom, Ne.symm hj])
  funext w
  rw [shared_power_rows hab hac hbc v ht,minimal_expansion hu hm C (sharedLetter a b c) he,
    Pi.smul_apply,smul_eq_mul,sharedFactor,Complex.ofReal_prod]

theorem halfPower_gt (h : t < 1) : 1/2 < halfPower t := by
  have e := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (1:ℝ)/2 < 1) h
  rwa [Real.rpow_one] at e

omit [Fintype I] in
theorem shared_factor_sign (hac : a ≠ c) (hbc : b ≠ c) (i : I) (h : t < 1) :
    if i = c then afterCoeff a b c t i i < 0 else 0 < afterCoeff a b c t i i := by
  have hp : 0 < halfPower t := by unfold halfPower; positivity
  by_cases e : i = c
  · subst i
    simp only [ite_true, afterCoeff, atom, ite_eq_right hac, ite_eq_right hbc,
      add_zero, mul_zero, zero_add, mul_one]
    exact mul_neg_of_pos_of_neg hp (by linarith only [halfPower_gt h])
  rw [ite_eq_right e,afterCoeff,ite_eq_right e]
  split <;> simp [atom,hp]

theorem shared_product_pos (hac : a ≠ c) (hbc : b ≠ c) (v : I → I)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    0 < sharedFactor a b c v t * sharedFactor a b c v (1-t) := by
  rw [sharedFactor,sharedFactor,← prod_mul_distrib]
  refine prod_pos fun i _ => ?_
  have e := shared_factor_sign hac hbc (v i) ht.2
  have f := shared_factor_sign hac hbc (v i) (show 1-t<1 by linarith only [ht.1])
  by_cases h : v i = c
  · rw [ite_eq_left h] at e f
    exact mul_pos_of_neg_of_neg e f
  · rw [ite_eq_right h] at e f
    exact mul_pos e f

end QuantumImmanantPetz
