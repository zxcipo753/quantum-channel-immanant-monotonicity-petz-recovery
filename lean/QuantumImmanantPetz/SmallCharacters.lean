module

public import QuantumImmanantPetz.FourLetters

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! On two letters the only possible nonidentity value is −1.
On three letters the normalized standard character has value 0 on
swaps and −1/2 on three-cycles. -/

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {U : (⊤ : Subgroup (Perm I)) →* unitary (Matrix D D ℂ)} {a : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem full_conjugate (g h : (⊤ : Subgroup (Perm I))) (u : Perm I)
    (he : u * g.val * u⁻¹ = h.val) : character U g = character U h := by
  let k : (⊤ : Subgroup (Perm I)) := ⟨u,Subgroup.mem_top _⟩
  rw [show h = k*g*k⁻¹ from Subtype.ext he.symm,character_cycle U (k*g),inv_mul_cancel_left]

theorem full_reality (U : (⊤ : Subgroup (Perm I)) →* unitary (Matrix D D ℂ))
    (g : (⊤ : Subgroup (Perm I))) : (character U g).im = 0 := by
  obtain ⟨k,hk⟩ := isConj_iff.mp (Perm.isConj_of_cycleType_eq (Perm.cycleType_inv g.val))
  have e := full_conjugate (U := U) g⁻¹ g k hk
  rw [character_inv,Complex.star_def] at e
  have h := congrArg Complex.im e
  rw [Complex.conj_im] at h
  linarith

theorem full_three_value (g h : (⊤ : Subgroup (Perm I)))
    (hg : g.val.IsThreeCycle) (hh : h.val.IsThreeCycle) :
    charReal U g = charReal U h := by
  obtain ⟨u,hu⟩ := isConj_iff.mp (Perm.isConj_of_cycleType_eq
    (show g.val.cycleType = h.val.cycleType from Eq.trans hg (Eq.symm hh)))
  exact congrArg Complex.re (full_conjugate _ _ u hu)

variable [Nonempty D]

theorem full_two_value (hu : irreducible U) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hd : classicalDecreasing a (charReal U)) (hn : Fintype.card I = 2)
    (g : (⊤ : Subgroup (Perm I))) (hg : g ≠ 1) : charReal U g = -1 := by
  have ht : ¬∀ k, U k = 1 := by
    intro he
    have h := small_signs hu ha hd g hg
    have h' := charReal_one U
    rw [charReal,character,he] at h h'
    linarith
  have hc : (univ : Finset (⊤ : Subgroup (Perm I))) = {g,1} := by
    symm
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,← Nat.card_eq_fintype_card,Subgroup.card_top,Nat.card_eq_fintype_card,
      Fintype.card_perm,hn,card_pair_eq_two_iff.mpr hg]
    decide
  have hs := charReal_sum hu ht
  rw [hc,sum_insert (by simpa using hg),sum_singleton,charReal_one] at hs
  linarith

theorem full_three_cycle (hu : irreducible U) (he : swapScalar U = Fintype.card I)
    (hn : Fintype.card I = 3) (g : (⊤ : Subgroup (Perm I))) (hg : g.val.IsThreeCycle) :
    charReal U g = -(1/2) := by
  obtain ⟨i,j,k,hij,hik,hjk,he'⟩ := card_eq_three.mp (card_univ.trans hn)
  let f := fun x y => if x = y then (0:ℝ) else charReal U (fullSwap x y * fullSwap i j)
  have h₁ (x : I) : f x x = 0 := ite_eq_left rfl
  have h₂ (x y : I) : f x y = f y x := by
    unfold f
    by_cases hxy : x = y
    · subst hxy; rfl
    · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy), fullSwap_comm x y]
  have h₃ : f i j = 1 := by
    unfold f
    rw [ite_eq_right hij,fullSwap_square,charReal_one]
  have h₄ : f i k = charReal U g := by
    unfold f
    rw [ite_eq_right hik]
    exact full_three_value _ _ (Perm.isThreeCycle_swap_mul_swap_same hik hij hjk.symm) hg
  have h₅ : f j k = charReal U g := by
    unfold f
    rw [ite_eq_right hjk,fullSwap_comm i j]
    exact full_three_value _ _ (Perm.isThreeCycle_swap_mul_swap_same hjk hij.symm hik.symm) hg
  have h : ∑ x, ∑ y, f x y = 0 := translated_trace hu he (fullSwap i j)
  have h₆ : i ∉ ({j,k} : Finset I) := by simp [hij,hik]
  have h₇ : j ∉ ({k} : Finset I) := by simpa using hjk
  simp only [he',sum_insert h₆,sum_insert h₇,sum_singleton,h₁] at h
  rw [h₂ j i,h₂ k i,h₂ k j,h₃,h₄,h₅] at h
  linarith

def smallTable (U : (⊤ : Subgroup (Perm I)) →* unitary (Matrix D D ℂ)) : Prop :=
  Fintype.card I ≤ 3 ∧ ∀ g, g ≠ 1 → charReal U g =
    if Fintype.card I = 2 then -1 else if g.val.IsSwap then 0 else -(1/2)

theorem full_table (hu : irreducible U) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hd : classicalDecreasing a (charReal U)) : smallTable U := by
  have hn := full_card_bound hu ha hd
  refine ⟨hn,fun g hg => ?_⟩
  have hl : ¬g.val.support.card ≤ 1 :=
    fun h => hg (Subtype.ext (Perm.card_support_le_one.mp h))
  have hm := g.val.support.card_le_univ
  split
  next h => exact full_two_value hu ha hd h g hg
  next h =>
    have h₃ : Fintype.card I = 3 := by omega
    have he := (swap_cutoff hu ha hd).2 h₃.ge
    split
    next h' =>
      obtain ⟨i,j,hij,e⟩ := h'
      rw [show g = fullSwap i j from Subtype.ext e]
      exact (swap_upper ha hd).2 he.ge i j hij
    next h' =>
      have h₄ := mt Perm.card_support_eq_two.mp h'
      exact full_three_cycle hu he h₃ g (card_support_eq_three_iff.mp (by omega))

omit [Nonempty D] in
theorem smallTable.signs (ht : smallTable U) (g : (⊤ : Subgroup (Perm I))) (hg : g ≠ 1) :
    charReal U g ≤ 0 := by
  rw [ht.2 g hg]
  split_ifs <;> norm_num

end QuantumImmanantPetz
