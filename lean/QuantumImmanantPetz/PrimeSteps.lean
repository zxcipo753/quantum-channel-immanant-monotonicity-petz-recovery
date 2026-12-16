module

public import QuantumImmanantPetz.SymmetricSteps

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! A shortest nonzero translation of prime order has no mixed
reversal in its symmetric class. Subtracting a matching local step
would give a strictly smaller nonzero translation. -/

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
    {g k m : H}

variable {p : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem same_powers_at (hc : ∀ x y : H, x*y = y*x) {i : I}
    (he : k.val i = g.val i) (r : ℕ) : (k^r).val i = (g^r).val i := by
  induction r with
  | zero => rw [pow_zero,pow_zero]
  | succ r ih =>
    rw [pow_succ,pow_succ,perm_mul_at,he,← perm_mul_at,hc (k^r),perm_mul_at,ih,hc (g^r),← perm_mul_at]

omit [Fintype I] [DecidableEq I] in
theorem track_power (hc : ∀ x y : H, x*y = y*x) (hg : g^p = 1)
    (hk : ∀ i, track g i (k.val i)) : k^p = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  rcases hk i with e|e|e
  · rw [same_powers_at (k := k) (g := 1) hc e,one_pow]
  · rw [same_powers_at (k := k) (g := g) hc e,hg]
  · rw [same_powers_at (k := k) (g := g⁻¹) hc e,inv_pow,hg,inv_one]

def shortPrime (p : ℕ) (g : H) := g^p = 1 ∧ g ≠ 1 ∧
  ∀ k : H, k^p = 1 → k ≠ 1 → g.val.support.card ≤ k.val.support.card

theorem shortPrime.agree (h : shortPrime p g) (hc : ∀ x y : H, x*y = y*x)
    (hk : k^p = 1) (hs : k.val.support = g.val.support) {i : I} (hi : g.val i ≠ i)
    (he : k.val i = g.val i) : k = g := by
  have ht : (g⁻¹*k).val.support ⊆ g.val.support := by
    refine (Perm.support_mul_le (g.val⁻¹) k.val).trans ?_
    rw [Perm.support_inv,hs]
    exact union_subset (Finset.Subset.refl _) (Finset.Subset.refl _)
  symm
  apply inv_mul_eq_one.mp
  by_contra hn
  have hp : (g⁻¹*k)^p = 1 := by
    rw [(show Commute g⁻¹ k from hc _ _).mul_pow,inv_pow,h.1,hk,inv_one,one_mul]
  have hm := eq_of_subset_of_card_le ht (h.2.2 _ hp hn)
  have hx := Perm.mem_support.mpr hi
  rw [← hm] at hx
  apply Perm.mem_support.mp hx
  change g.val.symm (k.val i) = i
  rw [he,g.val.symm_apply_apply]

theorem prime_class (h : shortPrime p g) (hc : ∀ x y : H, x*y = y*x)
    (hk : k ∈ stepClass g) : k = g ∨ k = g⁻¹ := by
  have hs := (mem_filter.mp hk).2
  have he := track_power hc h.1 (k := k) (fun i => Or.inr (hs i))
  obtain ⟨i,hi⟩ : ∃ i, g.val i ≠ i := by
    by_contra! hn
    exact h.2.1 (Subtype.ext (Equiv.ext hn))
  rcases hs i with e|e
  · exact Or.inl (h.agree hc he hs.support hi e)
  · right
    have ht : k⁻¹ = g := by
      apply h.agree hc _ _ hi (perm_inverse_at (g := g⁻¹) (k := k) hc e)
      · rw [inv_pow,he,inv_one]
      · change (k.val⁻¹).support = _
        rw [Perm.support_inv,hs.support]
    rw [← ht,inv_inv]

theorem shortPrime.power [Fact p.Prime] (h : shortPrime p g)
    {n : ℕ} (hn : n ≠ 0) (h₁ : n < p) : shortPrime p (g^n) := by
  have he : orderOf g = p := orderOf_eq_prime h.1 h.2.1
  refine ⟨?_,pow_ne_one_of_lt_orderOf hn (he.symm ▸ h₁),fun k hk hk' => ?_⟩
  · rw [← pow_mul,mul_comm n p,pow_mul,h.1,one_pow]
  · have hs : (g^n).val.support ⊆ g.val.support := by
      rw [Subgroup.coe_pow]
      exact Perm.support_pow_le _ _
    exact (card_le_card hs).trans (h.2.2 _ hk hk')

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {U : H →* unitary (Matrix D D ℂ)} {a : ℝ}

omit [Nonempty D] in
theorem shortPrime.nonpositive [Fact p.Prime] (h : shortPrime p g) (hp : 2 < p)
    (hc : ∀ x y : H, x*y = y*x) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hd : classicalDecreasing a (charReal U)) : charReal U g ≤ 0 := by
  have hn : g*g ≠ 1 := by rw [← pow_two]; exact (h.power (by decide) hp).2.1
  obtain ⟨i,hi⟩ := long_vertex hn
  have hw : classWeight U g ≤ 0 := by
    apply minimal_weight hc ha hd hi
    intro k hk ht
    have hk' : k ≠ 1 := fun e => (mem_filter.mp hk).2.1 (congrArg (fun x : H => x.val i) e)
    exact (ht.not_ge (h.2.2 _ (track_power hc h.1 (mem_filter.mp hk).2.2) hk')).elim
  by_contra! he
  have hs : (stepClass g).Nonempty := ⟨g,mem_filter.mpr ⟨mem_univ _,sameStep.refl g⟩⟩
  refine (sum_pos (s := stepClass g) (f := charReal U) ?_ hs).not_ge hw
  intro k hk
  rcases prime_class h hc hk with e|e
  · rwa [e]
  · rwa [e,charReal_inv]

end QuantumImmanantPetz
