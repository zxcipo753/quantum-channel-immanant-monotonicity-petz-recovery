module

public import QuantumImmanantPetz.Reality

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! An orbit with at most three points has only one possible
nonconstant permutation product on a symmetric matrix. -/

variable {I O : Type} [Fintype I] [DecidableEq I]

theorem small_derangements (S : Finset I) (hc : S.card ≤ 3) (g h : Perm I)
    (hg : ∀ i ∈ S, g i ∈ S ∧ g i ≠ i) (hh : ∀ i ∈ S, h i ∈ S ∧ h i ≠ i)
    {A : Matrix I I ℝ} (ha : ∀ i j, A i j = A j i) :
    ∏ i ∈ S, A i (g i) = ∏ i ∈ S, A i (h i) := by
  by_cases he : ∀ i ∈ S, g i = h i
  · exact prod_congr rfl fun i hi => by rw [he i hi]
  push Not at he
  obtain ⟨i,hi,hn⟩ := he
  obtain ⟨hj,hj'⟩ := hg i hi
  obtain ⟨hk,hk'⟩ := hh i hi
  have hs : {i,g i,h i} ⊆ S := insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))
  have hS : ({i,g i,h i} : Finset I) = S := eq_of_subset_of_card_le hs (by
    simpa [hj'.symm,hk'.symm,hn] using hc)
  have members (x : I) (u : x ∈ S) : x = i ∨ x = g i ∨ x = h i := by
    rw [← hS, mem_insert, mem_insert, mem_singleton] at u
    exact u
  have gk : g (h i) = i := (members _ (hg _ hk).1).resolve_right
    (not_or.mpr ⟨g.injective.ne hk', (hg _ hk).2⟩)
  have hjj : h (g i) = i := (members _ (hh _ hj).1).resolve_right
    (not_or.mpr ⟨(hh _ hj).2, h.injective.ne hj'⟩)
  have gj : g (g i) = h i :=
    ((members _ (hg _ hj).1).resolve_left (fun e => hn (g.injective (e.trans gk.symm)))).resolve_left
      (hg _ hj).2
  have hkk : h (h i) = g i :=
    ((members _ (hh _ hk).1).resolve_left (fun e => hn (h.injective (hjj.trans e.symm)))).resolve_right
      (hh _ hk).2
  rw [← hS, prod_insert (by simp [hj'.symm,hk'.symm]), prod_insert (by simp [hn]), prod_singleton,
    prod_insert (by simp [hj'.symm,hk'.symm]), prod_insert (by simp [hn]), prod_singleton,
    gj, gk, hjj, hkk, ha (h i) i, ha (g i) i, ha (h i) (g i)]
  ring

variable [Fintype O] [DecidableEq O] {H : Subgroup (Perm I)} {l : I → O}

def fiber (l : I → O) (k : O) := univ.filter fun i => l i = k

def moved (l : I → O) (g : H) := univ.filter fun k => ∃ i, l i = k ∧ g.val i ≠ i

def orbitPoly (l : I → O) (c : H → ℝ) (x : O → ℝ) :=
  ∑ g, c g * ∏ k ∈ moved l g, x k

theorem orbitPoly_linear (l : I → O) (c : H → ℝ) : separateLinear (orbitPoly l c) :=
  separate_sum (fun g x => ∏ k ∈ moved l g, x k) c
    fun g => separate_product (moved l g) id Function.injective_id

theorem all_moved (hc : ∀ g h : H, g*h = h*g)
    (hl : ∀ i j, l i = l j ↔ ∃ g : H, g.val i = j)
    {g : H} {k : O} (hm : k ∈ moved l g) (i : I) (hi : i ∈ fiber l k) :
    g.val i ∈ fiber l k ∧ g.val i ≠ i := by
  have e := (mem_filter.mp hi).2
  obtain ⟨j,hj,hj'⟩ := (mem_filter.mp hm).2
  obtain ⟨h,he⟩ := (hl j i).mp (hj.trans e.symm)
  refine ⟨mem_filter.mpr ⟨mem_univ _, ((hl i _).mpr ⟨g,rfl⟩).symm.trans e⟩, ?_⟩
  rw [← he]
  have hcomm : g.val (h.val j) = h.val (g.val j) :=
    congrArg (fun a : H => a.val j) (hc g h)
  rw [hcomm]
  exact h.val.injective.ne hj'

theorem orbit_factor (hc : ∀ g h : H, g*h = h*g)
    (hl : ∀ i j, l i = l j ↔ ∃ g : H, g.val i = j)
    (hs : ∀ k, (fiber l k).card ≤ 3)
    {A B : Matrix I I ℝ} (ha : ∀ i j, A i j = A j i) (hb : ∀ i j, B i j = B j i)
    (da : ∀ i, A i i = 1) (db : ∀ i, B i i = 1)
    (hp : ∀ i j, 0 ≤ A i j) (hm : ∀ i j, A i j ≤ B i j) (hu : ∀ i j, B i j ≤ 1) :
    ∃ x y : O → ℝ, (∀ k, 0 ≤ x k) ∧ (∀ k, y k ≤ 1) ∧ (∀ k, x k ≤ y k) ∧
      (∀ g : H, term A g.val = ∏ k ∈ moved l g, x k) ∧
      (∀ g : H, term B g.val = ∏ k ∈ moved l g, y k) := by
  have choose_block (k : O) : ∃ u : H, ∀ g : H, k ∈ moved l g → k ∈ moved l u := by
    by_cases h : ∃ g : H, k ∈ moved l g
    · obtain ⟨g,hg⟩ := h
      exact ⟨g,fun _ _ => hg⟩
    · exact ⟨1,fun g hg => (h ⟨g,hg⟩).elim⟩
  choose u hh using choose_block
  let z := fun (M : Matrix I I ℝ) (k : O) => ∏ i ∈ fiber l k, M i ((u k).val i)
  have h (M : Matrix I I ℝ) (sym : ∀ i j, M i j = M j i) (diag : ∀ i, M i i = 1)
      (g : H) : term M g.val = ∏ k ∈ moved l g, z M k := by
    rw [term, ← prod_fiberwise univ l]
    have ht (k : O) : (∏ i ∈ fiber l k, M i (g.val i)) =
        if k ∈ moved l g then z M k else 1 := by
      by_cases e : k ∈ moved l g
      · rw [ite_eq_left e]
        exact small_derangements _ (hs k) _ _ (all_moved hc hl e) (all_moved hc hl (hh k g e)) sym
      · rw [ite_eq_right e]
        refine prod_eq_one fun i hi => ?_
        have he : g.val i = i := by
          by_contra hn
          exact e (mem_filter.mpr ⟨mem_univ _,i,(mem_filter.mp hi).2,hn⟩)
        rw [he,diag]
    calc
      _ = ∏ k, if k ∈ moved l g then z M k else 1 := prod_congr rfl fun k _ => ht k
      _ = _ := prod_ite_mem_eq _ _
  exact ⟨z A,z B,fun _ => prod_nonneg fun _ _ => hp _ _,
    fun _ => prod_le_one₀ (fun _ _ => (hp _ _).trans (hm _ _)) (fun _ _ => hu _ _),
    fun _ => prod_le_prod₀ (fun _ _ => hp _ _) (fun _ _ => hm _ _),h A ha da,h B hb db⟩

end QuantumImmanantPetz
