module

public import Mathlib

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The convention for a directed permutation product is row first.
Mathlib places the permutation in the row index, so we transpose once. -/

variable {I : Type} [Fintype I] {R : Type} [CommSemiring R]

def term (A : Matrix I I R) (g : Perm I) : R := ∏ i, A i (g i)

theorem permanent_sum [DecidableEq I] (A : Matrix I I R) :
    A.permanent = ∑ g, term A g := (Matrix.permanent_transpose A).symm

theorem term_id {A : Matrix I I R} (ha : ∀ i, A i i = 1) : term A 1 = 1 :=
  prod_eq_one fun i _ => ha i

theorem term_swap [DecidableEq I] {A : Matrix I I R} (ha : ∀ i, A i i = 1)
    {i j : I} (h : i ≠ j) : term A (swap i j) = A i j * A j i := by
  unfold term
  rw [← mul_prod_erase _ _ (mem_univ i), swap_apply_left,
    prod_eq_single_of_mem j (mem_erase.mpr ⟨h.symm, mem_univ j⟩), swap_apply_right]
  intro k hk hkj
  rw [swap_apply_of_ne_of_ne (mem_erase.mp hk).1 hkj, ha]

variable {A B : Matrix I I ℝ}

theorem term_nonneg (ha : ∀ i j, 0 ≤ A i j) (g : Perm I) : 0 ≤ term A g :=
  prod_nonneg fun i _ => ha i (g i)

theorem term_mono (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j)
    (g : Perm I) : term A g ≤ term B g :=
  prod_le_prod₀ (fun i _ => ha i (g i)) fun i _ => hab i (g i)

theorem term_strict (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j)
    (g : Perm I) (hp : ∀ i, 0 < B i (g i)) (k : I) (hk : A k (g k) < B k (g k)) :
    term A g < term B g := by
  unfold term
  rw [← mul_prod_erase _ _ (mem_univ k), ← mul_prod_erase univ (fun i => B i (g i)) (mem_univ k)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun i _ => ha i (g i)) fun i _ => hab i (g i)) (ha k (g k)))
    (mul_lt_mul_of_pos_right hk (prod_pos fun i _ => hp i))

def subper [DecidableEq I] (H : Subgroup (Perm I)) (M : Matrix I I ℝ) : ℝ :=
  ∑ g : H, term M g.val

theorem subper_mono [DecidableEq I] (H : Subgroup (Perm I)) (ha : ∀ i j, 0 ≤ A i j)
    (hab : ∀ i j, A i j ≤ B i j) : subper H A ≤ subper H B :=
  sum_le_sum fun g _ => term_mono ha hab g.val

theorem subper_eq_iff [DecidableEq I] (H : Subgroup (Perm I)) (ha : ∀ i j, 0 ≤ A i j)
    (hab : ∀ i j, A i j ≤ B i j) :
    subper H A = subper H B ↔
      ∀ g : H, (∀ i, 0 < B i (g.val i)) → ∀ i, A i (g.val i) = B i (g.val i) := by
  constructor
  · intro he g hp i
    by_contra h
    have ht := term_strict ha hab g.val hp i (lt_of_le_of_ne (hab i _) h)
    exact (ne_of_lt (show subper H A < subper H B from
      sum_lt_sum (fun u _ => term_mono ha hab u.val) ⟨g, mem_univ g, ht⟩)) he
  · intro he
    refine sum_congr rfl fun g _ => ?_
    by_cases hp : ∀ i, 0 < B i (g.val i)
    · exact prod_congr rfl fun i _ => he g hp i
    · push Not at hp
      obtain ⟨i, hi⟩ := hp
      have hz : term B g.val = 0 :=
        prod_eq_zero (mem_univ i) (le_antisymm hi ((ha i _).trans (hab i _)))
      exact le_antisymm (term_mono ha hab g.val) (hz.le.trans (term_nonneg ha g.val))

def pairLoss (M N : Matrix I I ℝ) (i j : I) : ℝ := N i j * N j i - M i j * M j i

omit [Fintype I] in
theorem gap_times_reverse (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j)
    (i j : I) : (B i j - A i j) * B j i ≤ pairLoss A B i j := by
  unfold pairLoss
  linarith only [mul_le_mul_of_nonneg_left (hab j i) (ha i j)]

omit [Fintype I] in
theorem pairLoss_nonneg (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j)
    (i j : I) : 0 ≤ pairLoss A B i j :=
  sub_nonneg.mpr (mul_le_mul (hab i j) (hab j i) (ha j i) ((ha i j).trans (hab i j)))

variable [DecidableEq I]

theorem permanent_mono (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j) :
    A.permanent ≤ B.permanent := by
  rw [permanent_sum, permanent_sum]
  exact sum_le_sum fun g _ => term_mono ha hab g

theorem permanent_bounds (ha : ∀ i j, 0 ≤ A i j) (hd : ∀ i, A i i = 1)
    (hu : ∀ i j, A i j ≤ 1) : 1 ≤ A.permanent ∧ A.permanent ≤ (Fintype.card I).factorial := by
  rw [permanent_sum]
  constructor
  · simpa only [term_id hd] using
      (single_le_sum (f := term A) (fun g _ => term_nonneg ha g) (mem_univ (1 : Perm I)))
  · calc
      _ ≤ ∑ _ : Perm I, (1 : ℝ) := sum_le_sum fun g _ =>
        prod_le_one₀ (fun i _ => ha i (g i)) (fun i _ => hu i (g i))
      _ = _ := by simp [Fintype.card_perm]

theorem star_loss (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j)
    (da : ∀ i, A i i = 1) (db : ∀ i, B i i = 1) (i : I) :
    ∑ j ∈ univ.erase i, pairLoss A B i j ≤ B.permanent - A.permanent := by
  let f := fun g : Perm I => term B g - term A g
  have hinj : Function.Injective (swap i) := by
    intro j k e
    simpa only [swap_apply_left] using congrArg (fun g : Perm I => g i) e
  rw [permanent_sum, permanent_sum, ← sum_sub_distrib]
  calc
    _ = ∑ g ∈ (univ.erase i).image (swap i), f g := by
      rw [sum_image hinj.injOn]
      refine sum_congr rfl fun j hj => ?_
      have hij := (mem_erase.mp hj).1.symm
      unfold pairLoss f
      rw [term_swap da hij, term_swap db hij]
    _ ≤ ∑ g, f g := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun g _ _ =>
      sub_nonneg.mpr (term_mono ha hab g)

theorem pair_le_loss (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j)
    (da : ∀ i, A i i = 1) (db : ∀ i, B i i = 1) {i j : I} (h : i ≠ j) :
    pairLoss A B i j ≤ B.permanent - A.permanent :=
  (single_le_sum (f := pairLoss A B i) (fun k _ => pairLoss_nonneg ha hab i k)
    (mem_erase.mpr ⟨h.symm, mem_univ j⟩)).trans (star_loss ha hab da db i)

theorem permanent_rigid (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j)
    (da : ∀ i, A i i = 1) (db : ∀ i, B i i = 1)
    (hs : ∀ i j, 0 < B i j → 0 < B j i) (he : B.permanent = A.permanent) : B = A := by
  ext i j
  refine le_antisymm (le_of_not_gt fun h => ?_) (hab i j)
  by_cases e : i = j
  · subst j
    rw [da, db] at h
    exact lt_irrefl _ h
  have hp := mul_pos (sub_pos.mpr h) (hs i j ((ha i j).trans_lt h))
  have hn := (gap_times_reverse ha hab i j).trans (pair_le_loss ha hab da db e)
  rw [he, sub_self] at hn
  exact hp.not_ge hn

omit [Fintype I] [DecidableEq I] in
theorem repeated_rigid {J : Type} [Fintype J] [DecidableEq J]
    (s : J → I) (hs : Function.Surjective s)
    (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j)
    (da : ∀ i, A i i = 1) (db : ∀ i, B i i = 1)
    (hp : ∀ i j, 0 < B i j → 0 < B j i)
    (he : (B.submatrix s s).permanent = (A.submatrix s s).permanent) : B = A := by
  have h := permanent_rigid (A := A.submatrix s s) (B := B.submatrix s s)
    (fun i j => ha (s i) (s j)) (fun i j => hab (s i) (s j))
    (fun i => da (s i)) (fun i => db (s i)) (fun i j => hp (s i) (s j)) he
  ext i j
  obtain ⟨a, rfl⟩ := hs i
  obtain ⟨b, rfl⟩ := hs j
  exact congrFun (congrFun h a) b

end QuantumImmanantPetz
