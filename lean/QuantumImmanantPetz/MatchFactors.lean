module

public import QuantumImmanantPetz.DisjointMatches

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Factorization by peeling off a single generator at a time. -/

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
    {g k m : H}

theorem basicMatch.nonempty (hg : basicMatch g) : g.val.support.Nonempty :=
  nonempty_iff_ne_empty.mpr (fun e => hg.2.1 (Subtype.ext (Perm.support_eq_empty_iff.mp e)))

theorem basic_through (hg : g*g = 1) {i : I} (hi : i ∈ g.val.support) :
    ∃ k : H, basicMatch k ∧ restrictsTo g k ∧ i ∈ k.val.support := by
  let s := univ.filter fun k : H => i ∈ k.val.support ∧ restrictsTo g k
  have hs : s.Nonempty := ⟨g,mem_filter.mpr ⟨mem_univ _,hi,restrictsTo.refl _⟩⟩
  obtain ⟨k,hk,hm⟩ := exists_min_image s (fun x => x.val.support.card) hs
  obtain ⟨hik,hr⟩ := (mem_filter.mp hk).2
  have hsq := restriction_square hg hr
  have hn : k ≠ 1 := by
    intro e
    exact Perm.mem_support.mp hik (congrArg (fun k : H => k.val i) e)
  have ht (u : H) (hu : restrictsTo k u) (hiu : i ∈ u.val.support) : u = k := by
    by_contra he
    exact (restriction_card hu he).not_ge
      (hm u (mem_filter.mpr ⟨mem_univ _,hiu,hr.trans hu⟩))
  refine ⟨k,⟨hsq,hn,?_⟩,hr,hik⟩
  intro u hu he
  by_cases h : i ∈ u.val.support
  · exact ht u he h
  have hi' : i ∈ (k*u).val.support := by
    rw [Perm.mem_support,perm_mul_at,Perm.notMem_support.mp h]
    exact Perm.mem_support.mp hik
  exact (hu (mul_left_cancel ((ht _ (match_remainder hsq he).1 hi').trans
    (mul_one k).symm))).elim

def matchSet (H : Subgroup (Perm I)) (s : Finset I) :=
  univ.filter fun g : H => g*g = 1 ∧ g.val.support ⊆ s

def matchBasis (H : Subgroup (Perm I)) (s : Finset I) :=
  univ.filter fun g : H => basicMatch g ∧ g.val.support ⊆ s

theorem matchSet_empty {s : Finset I} (he : matchBasis H s = ∅) : matchSet H s = {1} := by
  ext k
  rw [mem_singleton]
  constructor
  · intro hk
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hk).2
    by_contra hn
    obtain ⟨u,hu,hr⟩ := basic_restriction h₁ hn
    have hi : u ∈ matchBasis H s :=
      mem_filter.mpr ⟨mem_univ _,hu,hr.subset.trans h₂⟩
    rw [he] at hi
    exact notMem_empty _ hi
  · rintro rfl
    exact mem_filter.mpr ⟨mem_univ _,one_mul _,fun i hi =>
      (Perm.mem_support.mp hi rfl).elim⟩

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {U : H →* unitary (Matrix D D ℂ)} {a : ℝ}

omit [Nonempty D] in
theorem independentMatches.select (ht : independentMatches U) (hg : g*g = 1)
    (hk : basicMatch k) : Disjoint g.val.support k.val.support ∨ restrictsTo g k := by
  by_cases e : Disjoint g.val.support k.val.support
  · exact Or.inl e
  rw [Finset.disjoint_left] at e
  push Not at e
  obtain ⟨i,hi,hk'⟩ := e
  obtain ⟨u,hu,hr,hiu⟩ := basic_through hg hi
  have h : u = k := by
    by_contra hne
    exact Finset.disjoint_left.mp (ht.2 u k hu hk hne) hiu hk'
  exact Or.inr (h ▸ hr)

omit [Nonempty D] in
theorem matchBasis_remove (ht : independentMatches U) {s : Finset I}
    (hk : k ∈ matchBasis H s) :
    matchBasis H (s \ k.val.support) = (matchBasis H s).erase k := by
  obtain ⟨hb,_⟩ := (mem_filter.mp hk).2
  ext g
  constructor
  · intro hg
    obtain ⟨h,hg'⟩ := (mem_filter.mp hg).2
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _,h,hg'.trans sdiff_subset⟩⟩
    rintro rfl
    obtain ⟨i,hi⟩ := h.nonempty
    exact (mem_sdiff.mp (hg' hi)).2 hi
  · intro hg
    obtain ⟨he,hg'⟩ := mem_erase.mp hg
    obtain ⟨h,h'⟩ := (mem_filter.mp hg').2
    exact mem_filter.mpr ⟨mem_univ _,h,fun i hi => mem_sdiff.mpr
      ⟨h' hi,Finset.disjoint_left.mp (ht.2 g k h hb he) hi⟩⟩

theorem match_term_disjoint {A : Matrix I I ℝ} (ha : ∀ i, A i i = 1)
    (hd : Disjoint g.val.support k.val.support) :
    term A (g*k).val = term A g.val * term A k.val := by
  rw [term,term,term,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [perm_mul_at]
  by_cases h : k.val i = i
  · rw [h,ha,mul_one]
  have he : g.val i = i := Perm.notMem_support.mp
    (Finset.disjoint_left.mp hd.symm (Perm.mem_support.mpr h))
  have he' : g.val (k.val i) = k.val i := Perm.notMem_support.mp
    (Finset.disjoint_left.mp hd.symm (Perm.mem_support.mpr (k.val.injective.ne h)))
  rw [he,he',ha,one_mul]

end QuantumImmanantPetz
