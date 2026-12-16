module

public import QuantumImmanantPetz.SwapCutoff

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! On at most four letters, a permutation whose square is not
the identity has only one nontrivial cycle. For an involution one
can use the matching test instead. -/

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {U : (⊤ : Subgroup (Perm I)) →* unitary (Matrix D D ℂ)} {a : ℝ}

theorem long_cycle_small {g : Perm I} (hs : g*g ≠ 1) (hn : Fintype.card I ≤ 4) :
    g.IsCycle ∧ 3 ≤ g.support.card := by
  obtain ⟨i,hi⟩ : ∃ i, g (g i) ≠ i := by
    by_contra! e
    exact hs (Equiv.ext e)
  have he : g i ≠ i := fun h => hi (by rw [h,h])
  have he' : g (g i) ≠ g i := g.injective.ne he
  let s := ({i,g i,g (g i)} : Finset I)
  have hc : s.card = 3 := card_triple_eq_three_iff.mpr ⟨he.symm,hi.symm,he'.symm⟩
  have hm (j : I) (hj : j ∈ s) : g.SameCycle i j := by
    simp only [s,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact Perm.SameCycle.refl _ _
    · exact (Perm.SameCycle.refl g i).apply_right
    · exact (Perm.SameCycle.refl g i).apply_right.apply_right
  constructor
  · refine ⟨i,he,fun j hj => ?_⟩
    by_contra h
    have h₁ : j ∉ s := fun hj' => h (hm j hj')
    have h₂ : g j ∉ s := fun hj' => h (hm _ hj').of_apply_right
    have h₃ := card_le_univ (insert (g j) (insert j s))
    rw [card_insert_of_notMem (by simp [hj,h₂]),card_insert_of_notMem h₁,hc] at h₃
    omega
  · rw [← hc]
    exact card_le_card fun j hj => Perm.mem_support.mpr
      (fun e => he ((hm j hj).apply_eq_self_iff.mpr e))

theorem small_square {g : Perm I} (h : g*g = 1) (hn : g.support.card ≤ 3)
    (hg : g ≠ 1) : g.IsSwap := by
  have he : ¬g.support.card ≤ 1 := fun ht => hg (Perm.card_support_le_one.mp ht)
  rcases (show g.support.card = 2 ∨ g.support.card = 3 by omega) with hi|hi
  · exact Perm.card_support_eq_two.mp hi
  have hc := (card_support_eq_three_iff.mp hi).isCycle
  obtain ⟨i,hi',_⟩ := hc
  refine ⟨i,g i,hi'.symm,?_⟩
  exact (card_support_eq_three_iff.mp hi).isCycle.eq_swap_of_apply_apply_eq_self hi'
    (congrArg (fun p : Perm I => p i) h)

variable [Nonempty D]

theorem small_signs (hu : irreducible U) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hd : classicalDecreasing a (charReal U)) (g : (⊤ : Subgroup (Perm I))) (hg : g ≠ 1) :
    charReal U g ≤ 0 := by
  obtain ⟨hn,he⟩ := swap_cutoff hu ha hd
  by_cases h : g.val * g.val = 1
  · by_cases hk : g.val.support.card ≤ 3
    · exact swap_nonpositive ha hd _ (small_square h hk (fun e => hg (Subtype.ext e)))
    have hn' : 3 ≤ Fintype.card I := by have := g.val.support.card_le_univ; omega
    have hz := (swap_upper ha hd).2 (he hn').ge
    refine matching_bound ha hd g (Subtype.ext h) hg ?_
    intro k h₁ h₂ hr
    have hl := restriction_card hr h₂
    have hp : k.val.support.card ≤ 3 := by have := g.val.support.card_le_univ; omega
    have hs : k.val*k.val = 1 := congrArg Subtype.val
      (restriction_square (show g*g = 1 from Subtype.ext h) hr)
    obtain ⟨i,j,hij,e⟩ := small_square hs hp (fun e => h₁ (Subtype.ext e))
    rw [show k = fullSwap i j from Subtype.ext e]
    exact hz i j hij
  obtain ⟨hc,hc'⟩ := long_cycle_small h hn
  exact single_cycle_necessary ha (charReal_inv U) hd g hc hc'

theorem no_swap_translate (hu : irreducible U) (he : swapScalar U = Fintype.card I)
    (hs : ∀ g, g ≠ 1 → charReal U g ≤ 0)
    {g : (⊤ : Subgroup (Perm I))} (hg : ¬g.val.IsSwap) (i j : I) (hij : i ≠ j) :
    charReal U (fullSwap i j*g) = 0 := by
  let f (x y : I) := if x = y then (0:ℝ) else charReal U (fullSwap x y*g)
  have hn (x y : I) : f x y ≤ 0 := by
    unfold f
    split
    · exact le_rfl
    next h =>
      apply hs
      intro e
      have eq := (inv_eq_of_mul_eq_one_right e).symm.trans
        (inv_eq_of_mul_eq_one_right (fullSwap_square x y))
      exact hg ⟨x,y,h,congrArg Subtype.val eq⟩
  have h₁ (x : I) : ∑ y, f x y ≤ 0 := sum_nonpos fun y _ => hn x y
  have h₂ := (sum_eq_zero_iff_of_nonpos (fun x _ => h₁ x)).mp
    (translated_trace hu he g) i (mem_univ _)
  simpa only [f,ite_eq_right hij] using
    (sum_eq_zero_iff_of_nonpos (fun y _ => hn i y)).mp h₂ j (mem_univ _)

omit [Fintype D] [DecidableEq D] [Nonempty D] in
theorem distant_translate (hn : 4 ≤ Fintype.card I)
    (g : (⊤ : Subgroup (Perm I))) (hg : g ≠ 1) :
    ∃ i j : I, i ≠ j ∧ ¬(fullSwap i j*g).val.IsSwap := by
  obtain ⟨i,hi⟩ : ∃ i, g.val i ≠ i := by
    by_contra! e
    exact hg (Subtype.ext (Equiv.ext e))
  have hn' : ({i,g.val i,g.val.symm i} : Finset I) ≠ univ := by
    intro h
    have e := card_le_three (a := i) (b := g.val i) (c := g.val.symm i)
    rw [h,card_univ] at e
    omega
  obtain ⟨j,hj⟩ := not_forall.mp (mt (fun h => eq_univ_of_forall h) hn')
  simp only [mem_insert,mem_singleton,not_or] at hj
  refine ⟨g.val i,j,Ne.symm hj.2.1,?_⟩
  rintro ⟨x,y,_,e⟩
  have h₁ : swap x y i = j := by
    rw [← e]
    exact swap_apply_left _ _
  have h₂ : swap x y j = i := by rw [← h₁,swap_apply_self]
  rw [← e] at h₂
  change swap (g.val i) j (g.val j) = i at h₂
  rw [swap_apply_eq_iff,swap_apply_of_ne_of_ne hi.symm (Ne.symm hj.1)] at h₂
  exact hj.2.2 (g.val.eq_symm_apply.mpr h₂)

theorem full_card_bound (hu : irreducible U) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hd : classicalDecreasing a (charReal U)) : Fintype.card I ≤ 3 := by
  by_contra! hn
  have he := (swap_cutoff hu ha hd).2 (by omega)
  have hs := small_signs hu ha hd
  have hz (g : (⊤ : Subgroup (Perm I))) (hg : g ≠ 1) : charReal U g = 0 := by
    obtain ⟨i,j,hij,ht⟩ := distant_translate (by omega) g hg
    have e := no_swap_translate hu he hs ht i j hij
    rwa [← mul_assoc,fullSwap_square,one_mul] at e
  have ht : ¬∀ g, U g = 1 := by
    have h : 1 < Fintype.card I := by omega
    obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff.mp h
    intro hall
    have hn' : fullSwap i j ≠ 1 := fun e => hij
      (Equiv.swap_eq_one_iff.mp (congrArg Subtype.val e))
    have hv := hz _ hn'
    have h₀ := charReal_one U
    rw [charReal,character,hall] at hv h₀
    exact one_ne_zero (h₀.symm.trans hv)
  have h := charReal_sum hu ht
  rw [sum_eq_single_of_mem 1 (mem_univ _) (fun g _ hg => hz g hg),charReal_one] at h
  exact one_ne_zero h

end QuantumImmanantPetz
