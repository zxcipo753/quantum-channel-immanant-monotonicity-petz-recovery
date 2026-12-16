module

public import QuantumImmanantPetz.StepClasses

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! At a vertex of local order greater than two, every translation
contributing to the incident derivative has order greater than two.
Full support selects precisely one class up to local reversal. -/

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
    {g k m : H}

variable {i : I}

def active (g : H) (i : I) :=
  univ.filter fun k : H => k.val i ≠ i ∧ ∀ x, track g x (k.val x)

omit [Fintype I] [DecidableEq I] in
theorem long_vertex (h : g*g ≠ 1) : ∃ i, g.val (g.val i) ≠ i := by
  by_contra! e
  exact h (Subtype.ext (Equiv.ext e))

theorem active_noninvolution (hc : ∀ x y : H, x*y = y*x)
    (hi : g.val (g.val i) ≠ i) (hk : k ∈ active g i) : k*k ≠ 1 := by
  obtain ⟨hne,ht⟩ := (mem_filter.mp hk).2
  intro he
  have hv : k.val.symm i = k.val i :=
    congrArg (fun p : H => p.val i) (inv_eq_of_mul_eq_one_right he)
  rcases (ht i).resolve_left hne with e|e
  · have h := perm_inverse_at (g := g) (k := k) hc e
    exact hi (g.val.eq_symm_apply.mp (e.symm.trans (hv.symm.trans h)))
  · have h : k.val.symm i = g.val i := perm_inverse_at (g := g⁻¹) (k := k) hc e
    exact hi (g.val.eq_symm_apply.mp (h.symm.trans (hv.trans e)))

theorem active_subset (hk : k ∈ active g i) : k.val.support ⊆ g.val.support := by
  intro j hj
  have h := Perm.mem_support.mp hj
  apply Perm.mem_support.mpr
  intro e
  rcases ((mem_filter.mp hk).2.2 j).resolve_left h with ht|ht
  · exact h (ht.trans e)
  · exact h (ht.trans (g.val.symm_apply_eq.mpr e.symm))

theorem active_full (hk : k ∈ active g i)
    (h : g.val.support.card ≤ k.val.support.card) : sameStep g k := by
  have he := eq_of_subset_of_card_le (active_subset hk) h
  intro j
  rcases (mem_filter.mp hk).2.2 j with e|e
  · have h' : j ∉ k.val.support := Perm.notMem_support.mpr e
    rw [he] at h'
    exact Or.inl (e.trans (Perm.notMem_support.mp h').symm)
  exact e

theorem active_same (hc : ∀ x y : H, x*y = y*x) (hk : k ∈ active g i)
    (h : sameStep k m) : m ∈ active g i := by
  obtain ⟨hne,ht⟩ := (mem_filter.mp hk).2
  refine mem_filter.mpr ⟨mem_univ _,mt (h.fixed i).mp hne,fun j => ?_⟩
  rcases h j with he|he
  · rw [he]; exact ht j
  rw [he]
  rcases ht j with e|e|e
  · exact Or.inl (k.val.symm_apply_eq.mpr e.symm)
  · exact Or.inr (Or.inr (perm_inverse_at (g := g) (k := k) hc e))
  · exact Or.inr (Or.inl (perm_inverse_at (g := g⁻¹) (k := k) hc e))

theorem class_active (hi : g.val (g.val i) ≠ i) : stepClass g ⊆ active g i := by
  intro k hk
  have hs := (mem_filter.mp hk).2
  have he : g.val i ≠ i := fun h => hi (by rw [h,h])
  exact mem_filter.mpr ⟨mem_univ _,mt (hs.fixed i).mp he,fun j => Or.inr (hs j)⟩

theorem minimal_active (hc : ∀ x y : H, x*y = y*x) (hi : g.val (g.val i) ≠ i)
    (hm : ∀ u : H, u*u ≠ 1 → g.val.support.card ≤ u.val.support.card) :
    active g i = stepClass g := by
  refine Subset.antisymm (fun k hk => ?_) (class_active hi)
  exact mem_filter.mpr ⟨mem_univ _,active_full hk (hm k (active_noninvolution hc hi hk))⟩

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {U : H →* unitary (Matrix D D ℂ)} {a : ℝ}

omit [Nonempty D] in
theorem active_sign (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hd : classicalDecreasing a (charReal U)) (g : H) (i : I)
    {M : Matrix I I ℝ} (hm : onGrid a M) :
    ∑ k ∈ active g i, charReal U k * term M k.val ≤ 0 :=
  masked_sign ha hd (track g) (fun _ => Or.inl rfl) (track_flip g) i hm

omit [Nonempty D] in
theorem minimal_weight (hc : ∀ x y : H, x*y = y*x)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hd : classicalDecreasing a (charReal U))
    (hi : g.val (g.val i) ≠ i)
    (hmin : ∀ k ∈ active g i, k.val.support.card < g.val.support.card → classWeight U k = 0) :
    classWeight U g ≤ 0 := by
  let M := Matrix.of fun x y : I => gridLo I a (x,y)
  have hM : onGrid a M := fun _ => Or.inl rfl
  have hs (x y : I) : M x y = M y x := by
    simp only [M,Matrix.of_apply,gridLo,eq_comm (a := x) (b := y)]
  have hp : 0 < term M g.val := by
    refine prod_pos fun x _ => ?_
    simp only [M,Matrix.of_apply,gridLo,gridBase]
    split <;> positivity
  let S := active g i \ stepClass g
  have h₁ (x : H) (hx : x ∈ S) : x.val.support.card < g.val.support.card := by
    obtain ⟨hu,hv⟩ := mem_sdiff.mp hx
    exact lt_of_not_ge (fun e => hv (mem_filter.mpr ⟨mem_univ _,active_full hu e⟩))
  have h₂ (x : H) (hx : x ∈ S) (y : H) (h : sameStep x y) : y ∈ S := by
    refine mem_sdiff.mpr ⟨active_same hc (mem_sdiff.mp hx).1 h,fun hy => ?_⟩
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,
      ((mem_filter.mp hy).2).trans (h.symm hc) hc⟩)
  have h₃ := cancel_classes hc S h₂ (fun x hx => hmin x (mem_sdiff.mp hx).1 (h₁ x hx)) hs
  have h₄ := active_sign ha hd g i hM
  rw [← sum_sdiff (class_active (g := g) hi),h₃,zero_add] at h₄
  apply nonpos_of_mul_nonpos_left _ hp
  rw [classWeight,sum_mul]
  exact le_trans (le_of_eq (sum_congr rfl fun k hk => congrArg (_ * ·)
    (((mem_filter.mp hk).2).term_eq hc hs).symm)) h₄

end QuantumImmanantPetz
