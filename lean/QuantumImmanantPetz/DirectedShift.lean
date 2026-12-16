module

public import QuantumImmanantPetz.ShiftClasses

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! A negative involution supported inside a minimum non-involutory
step would force a vanishing coefficient by directed interpolation. -/

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
    {g k m : H}

def shortestLong (g : H) :=
  g*g ≠ 1 ∧ ∀ k : H, k*k ≠ 1 → g.val.support.card ≤ k.val.support.card

theorem shortestLong.of_subset (h : shortestLong g) (hk : k*k ≠ 1)
    (hs : k.val.support ⊆ g.val.support) : shortestLong k :=
  ⟨hk,fun _ hx => (card_le_card hs).trans (h.2 _ hx)⟩

theorem shortened_square (h : shortestLong g) (hs : k.val.support ⊆ g.val.support)
    {i : I} (hi : g.val i ≠ i) (he : k.val i = i) : k*k = 1 := by
  by_contra hn
  have e := eq_of_subset_of_card_le hs (h.2 k hn)
  have hi' := Perm.mem_support.mpr hi
  rw [← e] at hi'
  exact Perm.mem_support.mp hi' he

theorem shortestLong.translate (hc : ∀ x y : H, x*y = y*x)
    (h : shortestLong g) (hm : m*m = 1) (hs : m.val.support ⊆ g.val.support) :
    shortestLong (m*g) ∧ (m*g).val.support = g.val.support := by
  have hn : (m*g)*(m*g) ≠ 1 := by rw [shift_square hc hm]; exact h.1
  have ht : (m*g).val.support ⊆ g.val.support :=
    (Perm.support_mul_le m.val g.val).trans (union_subset hs (Finset.Subset.refl _))
  exact ⟨h.of_subset hn ht,eq_of_subset_of_card_le ht (h.2 _ hn)⟩

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {U : H →* unitary (Matrix D D ℂ)} {a : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem real_linear_sign (hu : irreducible U) (hc : ∀ x y : H, x*y = y*x)
    (hr : ∀ x, (character U x).im = 0) (x : H) :
    character U x = 1 ∨ character U x = -1 := by
  have hi : character U x⁻¹ = character U x := by
    rw [character_inv,Complex.star_def]
    exact Complex.ext rfl (by rw [Complex.conj_im,hr,neg_zero])
  have e := commuting_character hu hc x⁻¹ x
  rw [inv_mul_cancel,character_one,hi] at e
  have hz : (character U x - 1)*(character U x + 1) = 0 := by linear_combination -e
  exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

omit [Nonempty D] in
theorem shortest_grid (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hd : classicalDecreasing a (charReal U)) (hc : ∀ x y : H, x*y = y*x)
    (h : shortestLong g) {M : Matrix I I ℝ} (hM : onGrid a M) :
    ∑ k ∈ stepClass g, charReal U k * term M k.val ≤ 0 := by
  obtain ⟨i,hi⟩ := long_vertex h.1
  rw [← minimal_active hc hi h.2]
  exact active_sign ha hd _ _ hM

theorem no_negative_shift (hu : irreducible U) (hc : ∀ x y : H, x*y = y*x)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hne : a ≠ 1/2) (hd : classicalDecreasing a (charReal U))
    (hr : ∀ x, (character U x).im = 0) (h : shortestLong g)
    (hm : m*m = 1) (hs : m.val.support ⊆ g.val.support) (hn : character U m = -1) :
    False := by
  obtain ⟨ht,he⟩ := shortestLong.translate hc h hm hs
  have hz : charReal U g = 0 := by
    apply class_interpolate hne
    intro M hM
    obtain ⟨N,hN,e⟩ := shift_grid hM hc hm he
    have h₁ := shortest_grid ha hd hc h hM
    have h₂ := shortest_grid ha hd hc ht hN
    rw [shift_sum hc hm] at h₂
    refine le_antisymm h₁ (neg_nonpos.mp ?_)
    rw [← sum_neg_distrib]
    refine le_trans (le_of_eq (sum_congr rfl fun k hk => ?_)) h₂
    rw [e k hk,negative_translate hu hc hn,neg_mul]
  rcases real_linear_sign hu hc hr g with e|e <;> norm_num [charReal,e] at hz

theorem shortest_positive (hu : irreducible U) (hc : ∀ x y : H, x*y = y*x)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hne : a ≠ 1/2) (hd : classicalDecreasing a (charReal U))
    (hr : ∀ x, (character U x).im = 0) (h : shortestLong g) (hp : character U g = 1) :
    False := by
  obtain ⟨i,hi⟩ := long_vertex h.1
  have hi' : g.val i ≠ i := fun e => hi (by rw [e,e])
  have hw := minimal_weight hc ha hd hi (fun k hk hl =>
    (hl.not_ge (h.2 k (active_noninvolution hc hi hk))).elim)
  have hp' (k : H) (hk : k ∈ stepClass g) : 0 < charReal U k := by
    rcases real_linear_sign hu hc hr k with e|e
    · rw [charReal,e,Complex.one_re]
      exact zero_lt_one
    have ht := (mem_filter.mp hk).2
    have aux (x : H) (hx : x.val i = g.val i) (hx' : x.val.support = g.val.support)
        (hx'' : character U x = -1) : False := by
      have hs : (g⁻¹*x).val.support ⊆ g.val.support := by
        refine (Perm.support_mul_le (g.val⁻¹) x.val).trans ?_
        rw [Perm.support_inv,hx']
        exact union_subset (Finset.Subset.refl _) (Finset.Subset.refl _)
      have ht' : (g⁻¹*x).val i = i := by
        change g.val.symm (x.val i) = _
        rw [hx,g.val.symm_apply_apply]
      apply no_negative_shift hu hc ha hne hd hr h (shortened_square h hs hi' ht') hs
      rw [commuting_character hu hc,character_inv,hp,star_one,one_mul,hx'']
    rcases ht i with he|he
    · exact (aux k he ht.support e).elim
    · apply False.elim
      apply aux k⁻¹ (perm_inverse_at (g := g⁻¹) (k := k) hc he)
      · change (k.val⁻¹).support = _
        rw [Perm.support_inv,ht.support]
      · rw [character_inv,e,star_neg,star_one]
  have hb : (stepClass g).Nonempty := ⟨g,mem_filter.mpr ⟨mem_univ _,sameStep.refl g⟩⟩
  exact (sum_pos hp' hb).not_ge hw

theorem directed_exponent (hu : irreducible U) (hc : ∀ x y : H, x*y = y*x)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hne : a ≠ 1/2) (hd : classicalDecreasing a (charReal U))
    (hr : ∀ x, (character U x).im = 0) : ∀ x : H, x*x = 1 := by
  intro x
  by_contra hx
  let S := univ.filter fun y : H => y*y ≠ 1
  have hs : S.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨g,hg,hmin⟩ := exists_min_image S (fun y => y.val.support.card) hs
  have h : shortestLong g := ⟨(mem_filter.mp hg).2,fun y hy =>
    hmin y (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩
  have hsub : (g*g).val.support ⊆ g.val.support :=
    (Perm.support_mul_le g.val g.val).trans (union_subset (Finset.Subset.refl _) (Finset.Subset.refl _))
  by_cases he : g*g*(g*g) = 1
  · obtain ⟨m,hm,hm'⟩ := basic_restriction he h.1
    exact no_negative_shift hu hc ha hne hd hr h hm.1 (hm'.subset.trans hsub)
      (basic_negative hu hc ha hd hm)
  refine shortest_positive hu hc ha hne hd hr (h.of_subset he hsub) ?_
  rw [commuting_character hu hc]
  rcases real_linear_sign hu hc hr g with e|e <;> simp [e]

theorem directed_abelian (hu : irreducible U) (hc : ∀ x y : H, x*y = y*x)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hne : a ≠ 1/2) :
    characterDecrease a U ↔ (∀ g : H, g*g = 1) ∧ independentMatches U := by
  constructor
  · intro h
    have hd := classical_of_character h
    have hr := ((character_halfspaces ha U).mp h).1 hne
    exact ⟨directed_exponent hu hc ha hne hd hr,match_necessity hu hc ha hd⟩
  · exact fun h => (exponent_two_iff hu ha h.1).1.mpr h.2

end QuantumImmanantPetz
