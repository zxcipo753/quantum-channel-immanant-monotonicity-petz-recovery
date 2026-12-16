module

public import QuantumImmanantPetz.FiveCycles

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Pointwise description of the stabilizer of two pairs. Once the
swaps on the two pairs have been removed, at most one letter remains. -/

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)} {s t g : H}

omit [Fintype I] [DecidableEq I] in
theorem disjoint_commutes (h : s.val.Disjoint g.val) : s*g = g*s :=
  Subtype.ext h.commute.eq

omit [Fintype I] in
theorem centralizer_split (hs : s.val.IsSwap) (hg : g*s = s*g) :
    s.val.Disjoint g.val ∨ s.val.Disjoint (s*g).val := by
  obtain ⟨x,y,hxy,e⟩ := hs
  have h : g.val y = swap x y (g.val x) := by
    have k := congrArg (fun r : H => r.val x) hg
    simpa only [perm_mul_at,e,swap_apply_left] using k
  have he : swap x y (g.val x) ≠ g.val x := by rw [← h]; exact g.val.injective.ne hxy.symm
  rcases eq_or_eq_of_swap_apply_ne_self he with hx|hx
  · have hy : g.val y = y := by rw [h,hx,swap_apply_left]
    left
    intro i
    rw [e]
    by_cases hi : swap x y i = i
    · exact Or.inl hi
    right
    rcases eq_or_eq_of_swap_apply_ne_self hi with rfl|rfl
    · exact hx
    · exact hy
  · have hy : g.val y = x := by rw [h,hx,swap_apply_right]
    right
    intro i
    rw [e]
    by_cases hi : swap x y i = i
    · exact Or.inl hi
    right
    rw [perm_mul_at,e]
    rcases eq_or_eq_of_swap_apply_ne_self hi with rfl|rfl
    · rw [hx,swap_apply_right]
    · rw [hy,swap_apply_left]

theorem exchangePair.free (he : exchangePair s t) (hl : Fintype.card I ≤ 5)
    (hs : s.val.Disjoint g.val) (ht : t.val.Disjoint g.val) : g = 1 := by
  have h := card_le_univ (s.val.support ∪ t.val.support ∪ g.val.support)
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨hs.disjoint_support,ht.disjoint_support⟩),card_union_of_disjoint he.2.2.1.disjoint_support,
    Perm.card_support_eq_two.mpr he.1,Perm.card_support_eq_two.mpr he.2.1] at h
  exact Subtype.ext (Perm.card_support_le_one.mp (by omega))

theorem exchangePair.centralizer (he : exchangePair s t) (hl : Fintype.card I ≤ 5)
    (hs : g*s = s*g) (ht : g*t = t*g) :
    g = 1 ∨ g = s ∨ g = t ∨ g = s*t := by
  have e₁ := inv_eq_of_mul_eq_one_right (swap_square he.1)
  have e₂ := inv_eq_of_mul_eq_one_right (swap_square he.2.1)
  rcases centralizer_split he.1 hs with h|h
  · rcases centralizer_split he.2.1 ht with k|k
    · exact Or.inl (he.free hl h k)
    · have e := he.free hl (he.2.2.1.mul_right h) k
      exact Or.inr (Or.inr (Or.inl ((inv_eq_of_mul_eq_one_right e).symm.trans e₂)))
  have h' : s*g*t = t*(s*g) := by
    rw [mul_assoc,ht,← mul_assoc,disjoint_commutes he.2.2.1,mul_assoc]
  rcases centralizer_split he.2.1 h' with k|k
  · have e := he.free hl h k
    exact Or.inr (Or.inl ((inv_eq_of_mul_eq_one_right e).symm.trans e₁))
  · have e := he.free hl (he.2.2.1.mul_right h) k
    have h₁ : s*g = t := (inv_eq_of_mul_eq_one_right e).symm.trans e₂
    exact Or.inr (Or.inr (Or.inr (by rw [← h₁,← mul_assoc,swap_square he.1,one_mul])))

omit [Fintype I] in
theorem exchangePair.square (he : exchangePair s t) (hg : g*s = t*g) :
    (g*g)*s = s*(g*g) ∧ (g*g)*t = t*(g*g) := by
  have h := (he.2.2.2.2 g).resolve_left
    (fun h => he.2.2.2.1 (mul_right_cancel (h.1.symm.trans hg)))
  constructor
  · rw [mul_assoc,h.1,← mul_assoc,h.2,mul_assoc]
  · rw [mul_assoc,h.2,← mul_assoc,h.1,mul_assoc]

end QuantumImmanantPetz
