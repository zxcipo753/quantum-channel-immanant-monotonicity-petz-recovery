module

public import QuantumImmanantPetz.GaussianRecovery
public import QuantumImmanantPetz.ClassicalCriterion

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! At a missing edge of a chordless cycle only one permutation can
contribute to the indicated directed derivative. -/

open Equiv.Perm

variable {I : Type} [Fintype I] [DecidableEq I] {i j : I} {c g : Perm I}

def openPath (c : Perm I) (i j x y : I) : Prop :=
  (c x = y ∨ c y = x) ∧ ¬onPair i j x y

omit [Fintype I] [DecidableEq I] in
theorem openPath_symm (c : Perm I) (i j x y : I) : openPath c i j x y → openPath c i j y x := by
  unfold openPath onPair
  grind

omit [Fintype I] [DecidableEq I] in
theorem openPath_reverse (c : Perm I) (i j x y : I) :
    openPath c⁻¹ j i x y ↔ openPath c i j x y := by
  change ((c.symm x = y ∨ c.symm y = x) ∧ _) ↔ _
  rw [c.symm_apply_eq,c.symm_apply_eq]
  unfold openPath onPair
  grind

omit [DecidableEq I] in
theorem path_force (hc : c.IsCycle) (hi : c i ≠ i) (he : g i = c i)
    (h : ∀ x, x ≠ i → g x ≠ x → openPath c i (c i) x (g x)) : g = c := by
  have aux (n : ℕ) :
      let x := (c^n) i
      g x = c x ∧ c x ≠ x ∧ g (c x) ≠ x := by
    induction n with
    | zero =>
      simp only [pow_zero,Perm.one_apply]
      refine ⟨he,hi,fun e => ?_⟩
      exact (h (c i) hi (by rw [e]; exact hi.symm)).2 (Or.inr ⟨rfl,e⟩)
    | succ n ih =>
      rw [pow_succ',Perm.mul_apply]
      let x := (c^n) i
      obtain ⟨h₀,h₁,h₂⟩ := ih
      have hv : g (c x) ≠ c x := fun e => h₁ (g.injective (e.trans h₀.symm))
      have hw : g (c x) = c (c x) := by
        by_cases hh : c x = i
        · rwa [hh]
        rcases (h _ hh hv).1 with e|e
        · exact e.symm
        · exact (h₂ (c.injective e)).elim
      have hz : c (c x) ≠ c x := fun e => h₁ (c.injective e)
      exact ⟨hw,hz,fun e => h₂ (hw.trans (g.injective (e.trans h₀.symm)))⟩
  ext x
  by_cases hx : c x = x
  · by_cases hi' : x = i
    · rwa [hi']
    by_cases hh : g x = x
    · exact hh.trans hx.symm
    rcases (h x hi' hh).1 with e|e
    · exact e.symm
    · exact (hh (c.injective (e.trans hx.symm))).elim
  obtain ⟨n,rfl⟩ := hc.exists_pow_eq hi hx
  exact (aux n).1

theorem path_edge (hc : c.IsCycle) (hl : 3 ≤ c.support.card) {x : I} (hx : x ≠ i)
    (_hm : c x ≠ x) : openPath c i (c i) x (c x) := by
  refine ⟨Or.inl rfl,?_⟩
  rintro (⟨h,_⟩|⟨h,e⟩)
  · exact hx h
  · have hi : c i ≠ i := fun he => hx (h.trans he)
    have es : c = swap i (c i) := hc.eq_swap_of_apply_apply_eq_self hi (by rwa [← h])
    have he : c.support.card = 2 := card_support_eq_two.mpr ⟨i,c i,hi.symm,es⟩
    omega

theorem path_derivative {H : Subgroup (Perm I)} (w : H → ℝ) (hc : c.IsCycle)
    (hl : 3 ≤ c.support.card) (hmem : c ∈ H) (hi : c i ≠ i) {M : Matrix I I ℝ}
    (hd : ∀ x, M x x = 1) (hn : ∀ x y, 0 ≤ M x y)
    (hp : ∀ x y, x ≠ y → (0 < M x y ↔ openPath c i (c i) x y)) :
    ∃ r : ℝ, 0 < r ∧ arrowDerivative w M i (c i) = w ⟨c,hmem⟩ * r := by
  refine ⟨∏ x ∈ univ.erase i, M x (c x),prod_pos fun x hx => ?_,?_⟩
  · by_cases he : c x = x
    · rw [he,hd]; exact zero_lt_one
    exact (hp x _ (Ne.symm he)).mpr (path_edge hc hl (mem_erase.mp hx).1 he)
  · rw [arrowDerivative,sum_eq_single_of_mem (⟨c,hmem⟩ : H) (mem_univ _),ite_eq_left rfl]
    intro g _ hne
    by_cases he : g.val i = c i
    · rw [ite_eq_left he]
      by_cases hz : ∏ x ∈ univ.erase i, M x (g.val x) = 0
      · rw [hz,mul_zero]
      exfalso
      apply hne
      apply Subtype.ext
      refine path_force hc hi he fun x hx hm => (hp _ _ hm.symm).mp ?_
      exact lt_of_le_of_ne (hn _ _) fun e => hz
        (prod_eq_zero (mem_erase.mpr ⟨hx,mem_univ _⟩) e.symm)
    exact ite_eq_right he

end QuantumImmanantPetz
