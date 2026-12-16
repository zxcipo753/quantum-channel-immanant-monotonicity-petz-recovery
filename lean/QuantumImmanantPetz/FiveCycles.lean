module

public import QuantumImmanantPetz.SwapIsolation

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Two nontrivial disjoint cycles on five letters have lengths
two and two, or two and three. In the latter case the swap is a
power of the element, even for an arbitrary subgroup. -/

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)} {g s t : H}

theorem two_cycle_split {p : Perm I} (hp : p*p ≠ 1) (hc : ¬p.IsCycle)
    (hl : Fintype.card I ≤ 5) :
    ∃ r q : Perm I, p = r*q ∧ r.IsSwap ∧ q.IsCycle ∧ q.support.card = 3 ∧
      r.Disjoint q := by
  obtain ⟨i,hi⟩ : ∃ i, p (p i) ≠ i := by
    by_contra! h
    exact hp (Equiv.ext h)
  have hn : p i ≠ i := fun e => hi (by rw [e,e])
  let q := p.cycleOf i
  let r := p * q⁻¹
  have hq : q.IsCycle := Perm.isCycle_cycleOf p hn
  have he : p = r*q := (inv_mul_cancel_right p q).symm
  have hr : r ≠ 1 := by
    intro e
    apply hc
    have eq : p = q := he.trans ((congrArg (· * q) e).trans (one_mul q))
    exact eq.symm ▸ hq
  have hd : r.Disjoint q := by
    intro j
    by_cases h : q j = j
    · exact Or.inr h
    left
    have hu : q (q⁻¹ j) = j := q.apply_symm_apply j
    change p (q⁻¹ j) = j
    exact (show p (q⁻¹ j) = q (q⁻¹ j) by
      have hk : p.SameCycle i (q⁻¹ j) := by
        by_contra h'
        have ht : q (q⁻¹ j) = q⁻¹ j := Perm.cycleOf_apply_of_not_sameCycle h'
        exact h (by rw [hu] at ht; exact (congrArg q ht).trans (hu))
      exact hk.cycleOf_apply.symm).trans (hu)
  have h₁ := Perm.two_le_card_support_of_ne_one hr
  have h₂ : 3 ≤ q.support.card := by
    have h := hq.two_le_card_support
    by_contra! h'
    obtain ⟨x,y,_,e⟩ := Perm.card_support_eq_two.mp (show q.support.card = 2 by omega)
    have hz : q*q = 1 := by rw [e,Equiv.swap_mul_self]
    have hz' : q (q i) = i := congrArg (fun k : Perm I => k i) hz
    rw [show q i = p i from Perm.cycleOf_apply_self p i,
      show q (p i) = p (p i) from (Perm.SameCycle.refl p i).apply_right.cycleOf_apply] at hz'
    exact hi hz'
  have h₃ := card_le_univ (r*q).support
  rw [hd.card_support_mul] at h₃
  exact ⟨r,q,he,Perm.card_support_eq_two.mp (by omega),hq,by omega,hd⟩

theorem mixed_split (hp : g*g ≠ 1) (hc : ¬g.val.IsCycle) (hl : Fintype.card I ≤ 5) :
    ∃ s t : H, g = s*t ∧ s.val.IsSwap ∧ t.val.IsCycle ∧ t.val.support.card = 3 ∧
      s.val.Disjoint t.val := by
  obtain ⟨r,q,he,hr,hq,hc',hd⟩ := two_cycle_split (p := g.val)
    (fun e => hp (Subtype.ext e)) hc hl
  have h₁ : q^3 = 1 := by rw [← hc',← hq.orderOf,pow_orderOf_eq_one]
  have h₂ : r^3 = r := by
    obtain ⟨x,y,_,e⟩ := hr
    rw [pow_succ,pow_two,e,Equiv.swap_mul_self,one_mul]
  have h₃ : r ∈ H := by
    have h := H.pow_mem g.property 3
    rwa [he,hd.commute.mul_pow,h₁,h₂,mul_one] at h
  have h₄ : q ∈ H := by
    have h := H.mul_mem (H.inv_mem h₃) g.property
    rwa [he,inv_mul_cancel_left] at h
  exact ⟨⟨r,h₃⟩,⟨q,h₄⟩,Subtype.ext he,hr,hq,hc',hd⟩

theorem restricted_swap (hl : Fintype.card I ≤ 5) (hg : g*g = 1) (hs : restrictsTo g s)
    (hn : s ≠ 1) (hne : s ≠ g) : s.val.IsSwap ∧ s*g = g*s := by
  have h₁ := restriction_card hs hne
  have h₂ := Perm.two_dvd_card_support (σ := g.val)
    (by rw [pow_two]; exact congrArg Subtype.val hg)
  have h₃ := card_le_univ g.val.support
  have h₄ := restriction_square hg hs
  refine ⟨small_square (congrArg Subtype.val h₄) (by omega) (fun e => hn (Subtype.ext e)),?_⟩
  have h₅ := restriction_square hg (match_remainder hg hs).1
  rw [← inv_eq_of_mul_eq_one_right h₅,mul_inv_rev,inv_eq_of_mul_eq_one_right h₄,
    inv_eq_of_mul_eq_one_right hg]

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {U : H →* unitary (Matrix D D ℂ)} {a : ℝ}

theorem positive_split (ha : a ∈ Set.Ioo (0:ℝ) 1) (hd : classicalDecreasing a (charReal U))
    (hl : Fintype.card I ≤ 5) (hne : g ≠ 1) (hp : 0 < charReal U g) :
    ∃ s : H, s.val.IsSwap ∧ s*g = g*s ∧
      (charReal U s < 0 ∨ ∃ t : H, g = s*t ∧ t.val.IsCycle ∧
        t.val.support.card = 3 ∧ s.val.Disjoint t.val) := by
  by_cases e : g*g = 1
  · have hm := mt (matching_bound ha hd g e hne) hp.not_ge
    push Not at hm
    obtain ⟨s,h₁,h₂,hs,h₃⟩ := hm
    obtain ⟨h₄,h₅⟩ := restricted_swap hl e hs h₁ h₂
    exact ⟨s,h₄,h₅,Or.inl ((swap_nonpositive ha hd s h₄).lt_of_ne h₃)⟩
  have hc : ¬g.val.IsCycle := by
    intro h
    have hn : 3 ≤ g.val.support.card := by
      have h₁ := h.two_le_card_support
      by_contra! h₂
      exact e (swap_square (Perm.card_support_eq_two.mp (by omega)))
    exact hp.not_ge (single_cycle_necessary ha (charReal_inv U) hd g h hn)
  obtain ⟨s,t,he,hs,ht,hn,h⟩ := mixed_split e hc hl
  have he' : s*t = t*s := Subtype.ext h.commute.eq
  refine ⟨s,hs,?_,Or.inr ⟨t,he,ht,hn,h⟩⟩
  rw [he,mul_assoc s t,← he']

end QuantumImmanantPetz
