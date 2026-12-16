module

public import QuantumImmanantPetz.Permanent

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]

def arrows (I : Type) [Fintype I] [DecidableEq I] :=
  (univ : Finset (I × I)).filter fun p => p.2 ≠ p.1

theorem arrows_sum {R : Type} [AddCommMonoid R] (f : I × I → R) :
    ∑ p ∈ arrows I, f p = ∑ i, ∑ j ∈ univ.erase i, f (i,j) := by
  rw [arrows, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have e : (univ.filter fun j => j ≠ i) = univ.erase i := by ext; simp
  rw [← e, sum_filter]

theorem arrows_card (I : Type) [Fintype I] [DecidableEq I] :
    (arrows I).card = 2 * (Fintype.card I).choose 2 := by
  have h := arrows_sum (I := I) (fun _ => (1:ℕ))
  simp only [sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_univ _), card_univ] at h
  have e := Nat.descFactorial_eq_factorial_mul_choose (Fintype.card I) 2
  rw [Nat.factorial_two] at e
  rw [h, ← e]
  rw [show (2:ℕ) = 1+1 from rfl, Nat.descFactorial_succ, Nat.descFactorial_one, mul_comm]

def transposition (p : I × I) : Perm I := swap p.1 p.2

theorem swap_fiber (g : Perm I) :
    ((arrows I).filter fun p => transposition p = g).card ≤ 2 := by
  let S := (arrows I).filter fun p => transposition p = g
  rcases S.eq_empty_or_nonempty with e | ⟨⟨i,j⟩,h⟩
  · change S.card ≤ 2
    rw [e, card_empty]
    exact Nat.zero_le _
  have hv : j ≠ i := (mem_filter.mp (mem_filter.mp h).1).2
  have he : swap i j = g := (mem_filter.mp h).2
  have sub : S ⊆ {(i,j),(j,i)} := by
    rintro ⟨k,l⟩ hk
    have hf : swap k l = g := (mem_filter.mp hk).2
    have hn : l ≠ k := (mem_filter.mp (mem_filter.mp hk).1).2
    have er : swap i j k = l := by rw [he, ← hf, swap_apply_left]
    rcases (swap_apply_ne_self_iff.mp (show swap i j k ≠ k by rw [er]; exact hn)).2 with rfl | rfl
    · rw [swap_apply_left] at er
      subst l
      exact mem_insert_self _ _
    · rw [swap_apply_right] at er
      subst l
      exact mem_insert_of_mem (mem_singleton_self _)
  apply (card_le_card sub).trans
  rw [card_insert_of_notMem (by simp [hv.symm]), card_singleton]

theorem total_loss {A B : Matrix I I ℝ} (ha : ∀ i j, 0 ≤ A i j)
    (hab : ∀ i j, A i j ≤ B i j) (da : ∀ i, A i i = 1) (db : ∀ i, B i i = 1) :
    ∑ p ∈ arrows I, pairLoss A B p.1 p.2 ≤ 2 * (B.permanent - A.permanent) := by
  let f := fun g : Perm I => term B g - term A g
  have he : ∑ p ∈ arrows I, pairLoss A B p.1 p.2 = ∑ p ∈ arrows I, f (transposition p) := by
    refine sum_congr rfl fun p hp => ?_
    have hn : p.1 ≠ p.2 := Ne.symm (mem_filter.mp hp).2
    rw [transposition]
    unfold f pairLoss
    rw [term_swap db hn, term_swap da hn]
  rw [he, ← sum_fiberwise' (arrows I) transposition f, permanent_sum, permanent_sum,
    ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast swap_fiber g) (sub_nonneg.mpr (term_mono ha hab g))

theorem fourth_sum {J : Type} (S : Finset J) (f : J → ℝ) :
    (∑ i ∈ S, f i)^4 ≤ (S.card : ℝ)^3 * ∑ i ∈ S, f i ^ 4 := by
  have cs (r : J → ℝ) : (∑ i ∈ S, r i)^2 ≤ (S.card : ℝ) * ∑ i ∈ S, (r i)^2 := by
    have e := sum_sq_le_sum_mul_sum_of_sq_le_mul S (r := r) (f := fun _ => (1:ℝ))
      (g := fun i => (r i)^2) (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _)
      (fun _ _ => by rw [one_mul])
    simpa only [sum_const, nsmul_eq_mul, mul_one] using e
  have h := cs (fun i => f i ^ 2)
  simp_rw [← pow_mul] at h
  calc
    _ = ((∑ i ∈ S, f i)^2)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) (cs f) 2
    _ = (S.card : ℝ)^2 * (∑ i ∈ S, f i^2)^2 := mul_pow _ _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (sq_nonneg (S.card : ℝ))).trans_eq (by
      rw [← mul_assoc, ← pow_succ])

end QuantumImmanantPetz
