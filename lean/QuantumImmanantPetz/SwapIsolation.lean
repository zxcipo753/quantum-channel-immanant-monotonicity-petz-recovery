module

public import QuantumImmanantPetz.TriangleSwaps

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The small support budget bounds the orbit of a negative
transposition by two disjoint pairs. -/

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {H : Subgroup (Perm I)} {U : H →* unitary (Matrix D D ℂ)} {a : ℝ}

variable {s t g : H}

omit [Fintype I] in
theorem swap_moving {i : I} (hs : s.val.IsSwap) (hi : s.val i ≠ i) :
    s.val = swap i (s.val i) := by
  obtain ⟨j,k,_,e⟩ := hs
  rw [e] at hi ⊢
  rcases eq_or_eq_of_swap_apply_ne_self hi with rfl|rfl
  · rw [swap_apply_left]
  · rw [swap_apply_right,swap_comm]

omit [Fintype I] in
theorem swap_square (hs : s.val.IsSwap) : s*s = 1 := by
  obtain ⟨_,_,_,e⟩ := hs
  exact swap_square_in e

omit [Fintype I] in
theorem swap_ne (hs : s.val.IsSwap) : s ≠ 1 := by
  obtain ⟨i,j,h,e⟩ := hs
  intro he
  exact h (Equiv.swap_eq_one_iff.mp (e.symm.trans (congrArg Subtype.val he)))

omit [Fintype I] in
theorem conj_isSwap (hs : s.val.IsSwap) (g : H) : (g*s*g⁻¹).val.IsSwap := by
  obtain ⟨i,j,h,e⟩ := hs
  exact ⟨g.val i,g.val j,g.val.injective.ne h,conjugate_swap e g⟩

theorem negative_isolated [Nonempty D] (hu : irreducible U)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hd : classicalDecreasing a (charReal U))
    (hs : s.val.IsSwap) (hn : charReal U s < 0) (ht : t.val.IsSwap) (he : t ≠ s) :
    s.val.Disjoint t.val := by
  intro i
  by_contra! h
  have es := swap_moving hs h.1
  have et := swap_moving ht h.2
  have e : s.val i ≠ t.val i := by
    intro e
    apply he
    exact Subtype.ext (et.trans (by rw [← e]; exact es.symm))
  rw [swap_comm] at es
  exact hn.not_ge (incident_trace hu ha hd h.1 e h.2.symm es et)

theorem third_swap_impossible (hn : Fintype.card I ≤ 5) (hs : s.val.IsSwap)
    (ht : t.val.IsSwap) (hg : g.val.IsSwap) (hd : s.val.Disjoint t.val)
    (he : s.val.Disjoint g.val) (hf : t.val.Disjoint g.val) : False := by
  have h := card_le_univ (s.val.support ∪ t.val.support ∪ g.val.support)
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨he.disjoint_support,hf.disjoint_support⟩),card_union_of_disjoint hd.disjoint_support,
    Perm.card_support_eq_two.mpr hs,Perm.card_support_eq_two.mpr ht,
    Perm.card_support_eq_two.mpr hg] at h
  omega

def exchangePair (s t : H) :=
  s.val.IsSwap ∧ t.val.IsSwap ∧ s.val.Disjoint t.val ∧ s ≠ t ∧
    ∀ g : H, (g*s = s*g ∧ g*t = t*g) ∨ (g*s = t*g ∧ g*t = s*g)

theorem negative_orbit [Nonempty D] (hu : irreducible U)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hd : classicalDecreasing a (charReal U))
    (hl : Fintype.card I ≤ 5) (hs : s.val.IsSwap) (hn : charReal U s < 0)
    (he : t = g*s*g⁻¹) (hne : t ≠ s) : exchangePair s t := by
  have ht : t.val.IsSwap := by rw [he]; exact conj_isSwap hs g
  have ht' : charReal U t < 0 := by rw [he,char_conj]; exact hn
  have hp := negative_isolated hu ha hd hs hn ht hne
  have hd' (u : H) (h : u.val.IsSwap) : u = s ∨ u = t := by
    by_contra! h'
    exact third_swap_impossible hl hs ht h hp (negative_isolated hu ha hd hs hn h h'.1)
      (negative_isolated hu ha hd ht ht' h h'.2)
  refine ⟨hs,ht,hp,hne.symm,fun k => ?_⟩
  have h₁ := hd' _ (conj_isSwap hs k)
  have h₂ := hd' _ (conj_isSwap ht k)
  simp only [mul_inv_eq_iff_eq_mul] at h₁ h₂
  rcases h₁ with e|e <;> rcases h₂ with f|f
  · exact (hne (mul_left_cancel (f.trans e.symm))).elim
  · exact Or.inl ⟨e,f⟩
  · exact Or.inr ⟨e,f⟩
  · exact (hne (mul_left_cancel (f.trans e.symm))).elim

end QuantumImmanantPetz
