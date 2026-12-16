module

public import QuantumImmanantPetz.BasicMatches

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Choose intersecting basic matchings with minimum sum of support
sizes. Their product has positive character, hence splits into two
disjoint basic matchings. Each of those must intersect both original
supports, contradicting the minimum by counting moved points. -/

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
    {g k m : H}

def crossing (g k : H) := basicMatch g ∧ basicMatch k ∧ g ≠ k ∧
  ¬Disjoint g.val.support k.val.support

theorem crossing.symm (h : crossing g k) : crossing k g :=
  ⟨h.2.1,h.1,h.2.2.1.symm,fun e => h.2.2.2 e.symm⟩

theorem crossing.ne (h : crossing g k) (hr : restrictsTo (g*k) m) : m ≠ g := by
  rintro rfl
  apply h.2.2.2
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  have he := (hr i).resolve_left (Perm.mem_support.mp hi)
  exact Perm.mem_support.mp hj (m.val.injective he.symm)

theorem crossing.other (hc : ∀ x y : H, x*y = y*x) (h : crossing g k)
    (hm : basicMatch m) (hr : restrictsTo (g*k) m) : crossing g m := by
  refine ⟨h.1,hm,(h.ne hr).symm,fun e => ?_⟩
  rw [hc g k] at hr
  apply h.symm.ne hr
  apply h.2.1.2.2 _ hm.2.1
  intro i
  by_cases hi : m.val i = i
  · exact Or.inl hi
  have he : g.val i = i := by
    by_contra h'
    exact Finset.disjoint_left.mp e (Perm.mem_support.mpr h') (Perm.mem_support.mpr hi)
  right
  rw [(hr i).resolve_left hi,perm_mul_at,he]

theorem smaller_crossing (hc : ∀ x y : H, x*y = y*x) (h : crossing g k)
    (hm : ∀ x y : H, crossing x y →
      g.val.support.card + k.val.support.card ≤ x.val.support.card + y.val.support.card)
    (hp : ¬basicMatch (g*k)) : False := by
  obtain ⟨u,v,hu,hv,hur,hvr,hd⟩ := basic_split (square_mul hc h.1.1 h.2.1.1)
    (match_product_ne h.1.1 h.2.2.1.symm) hp
  have h₁ := hm g u (crossing.other hc h hu hur)
  have h₂ := hm k v (crossing.other hc h.symm hv (by rw [hc k g]; exact hvr))
  have hs : u.val.support ∪ v.val.support ⊆ g.val.support ∪ k.val.support :=
    (union_subset hur.subset hvr.subset).trans (Perm.support_mul_le g.val k.val)
  have h₃ := card_le_card hs
  rw [card_union_of_disjoint hd] at h₃
  have h₄ := card_union_add_card_inter g.val.support k.val.support
  have h₅ : (g.val.support ∩ k.val.support).card ≠ 0 :=
    fun e => h.2.2.2 (Finset.disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp e))
  omega

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {U : H →* unitary (Matrix D D ℂ)} {a : ℝ}

def independentMatches (U : H →* unitary (Matrix D D ℂ)) : Prop :=
  (∀ g, basicMatch g → character U g = -1) ∧
  ∀ g k : H, basicMatch g → basicMatch k → g ≠ k → Disjoint g.val.support k.val.support

theorem match_necessity (hu : irreducible U) (hc : ∀ x y : H, x*y = y*x)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hd : classicalDecreasing a (charReal U)) :
    independentMatches U := by
  have hn (g : H) := basic_negative (g := g) hu hc ha hd
  refine ⟨hn,fun g k hg hk hne => ?_⟩
  by_contra h
  let s := univ.filter fun p : H × H => crossing p.1 p.2
  have he : s.Nonempty := ⟨(g,k),mem_filter.mpr ⟨mem_univ _,hg,hk,hne,h⟩⟩
  obtain ⟨⟨x,y⟩,hm,hmin⟩ := exists_min_image s
    (fun p => p.1.val.support.card + p.2.val.support.card) he
  have hp : crossing x y := (mem_filter.mp hm).2
  refine smaller_crossing hc hp (fun u v huv =>
    hmin (u,v) (mem_filter.mpr ⟨mem_univ _,huv⟩)) ?_
  intro hb
  have e := hn _ hb
  rw [commuting_character hu hc,hn _ hp.1,hn _ hp.2.1] at e
  norm_num at e

end QuantumImmanantPetz
