module

public import QuantumImmanantPetz.IncidentSigns

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! A symmetric monomial remembers the local step of each translation
up to reversal. Commutativity makes those choices consistent along an
orbit. -/

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
    {g k m : H}

def sameStep (g k : H) :=
  ∀ i, k.val i = g.val i ∨ k.val i = g.val.symm i

def stepClass (g : H) := univ.filter (sameStep g)
def track (g : H) (i j : I) := j = i ∨ j = g.val i ∨ j = g.val.symm i

omit [Fintype I] [DecidableEq I] in
theorem track_flip (g : H) (i j : I) (h : track g i j) : track g j i := by
  rcases h with e|e|e
  · exact Or.inl e.symm
  · exact Or.inr (Or.inr (g.val.eq_symm_apply.mpr e.symm))
  · exact Or.inr (Or.inl (g.val.symm_apply_eq.mp e.symm))

omit [Fintype I] [DecidableEq I] in
theorem sameStep.refl (g : H) : sameStep g g := fun _ => Or.inl rfl

omit [Fintype I] [DecidableEq I] in
theorem perm_inverse_at (hc : ∀ x y : H, x*y = y*x)
    {i : I} (he : k.val i = g.val i) : k.val.symm i = g.val.symm i := by
  apply k.val.injective
  rw [k.val.apply_symm_apply]
  have h : k.val (g.val.symm i) = g.val.symm (k.val i) :=
    congrArg (fun x : H => x.val i) (hc k g⁻¹)
  rw [h,he,g.val.symm_apply_apply]

omit [Fintype I] [DecidableEq I] in
theorem sameStep.symm (h : sameStep g k) (hc : ∀ x y : H, x*y = y*x) : sameStep k g := by
  intro i
  rcases h i with e|e
  · exact Or.inl e.symm
  · exact Or.inr (perm_inverse_at (g := g⁻¹) (k := k) hc e).symm

omit [Fintype I] [DecidableEq I] in
theorem sameStep.trans (h : sameStep g k) (e : sameStep k m) (hc : ∀ x y : H, x*y = y*x) :
    sameStep g m := by
  intro i
  rcases e i with a|a
  · rw [a]; exact h i
  rw [a]
  rcases h i with b|b
  · exact Or.inr (perm_inverse_at (g := g) (k := k) hc b)
  · exact Or.inl (perm_inverse_at (g := g⁻¹) (k := k) hc b)

omit [Fintype I] [DecidableEq I] in
theorem sameStep.fixed (h : sameStep g k) (i : I) : k.val i = i ↔ g.val i = i := by
  rcases h i with e|e
  · rw [e]
  · rw [e,g.val.symm_apply_eq,eq_comm]

theorem sameStep.support (h : sameStep g k) : k.val.support = g.val.support := by
  ext i
  rw [Perm.mem_support,Perm.mem_support,ne_eq,ne_eq,h.fixed]

theorem stepClass_eq (hc : ∀ x y : H, x*y = y*x) :
    stepClass k = stepClass g ↔ sameStep g k := by
  constructor
  · intro e
    have h : k ∈ stepClass k := mem_filter.mpr ⟨mem_univ _,sameStep.refl _⟩
    rw [e] at h
    exact (mem_filter.mp h).2
  · intro h
    ext x
    simp only [stepClass,mem_filter,mem_univ,true_and]
    exact ⟨fun e => h.trans e hc,fun e => (h.symm hc).trans e hc⟩

theorem sameStep.term_eq (h : sameStep g k) (hc : ∀ x y : H, x*y = y*x)
    {A : Matrix I I ℝ} (ha : ∀ i j, A i j = A j i) : term A k.val = term A g.val := by
  let f := fun i => if k.val i = g.val i then i else k.val i
  have hn (i : I) (hi : k.val i = g.val i) (j : I) (hj : k.val j ≠ g.val j) :
      i ≠ k.val j := by
    rintro rfl
    have e := perm_inverse_at (g := g) (k := k) hc hi
    rw [k.val.symm_apply_apply] at e
    exact hj (g.val.eq_symm_apply.mp e).symm
  have hf : Function.Injective f := by
    intro i j e
    unfold f at e
    split at e <;> split at e
    · exact e
    · exact (hn i (by assumption) j (by assumption) e).elim
    · exact (hn j (by assumption) i (by assumption) e.symm).elim
    · exact k.val.injective e
  refine Fintype.prod_bijective f ⟨hf,Finite.surjective_of_injective hf⟩ _ _ (fun i => ?_)
  unfold f
  split
  next e => rw [e]
  next e =>
    have he := g.val.eq_symm_apply.mp ((h i).resolve_left e)
    rw [he,ha]

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {U : H →* unitary (Matrix D D ℂ)} {a : ℝ}

def classWeight (U : H →* unitary (Matrix D D ℂ)) (g : H) :=
  ∑ k ∈ stepClass g, charReal U k

omit [Nonempty D] in
theorem cancel_classes (hc : ∀ x y : H, x*y = y*x) (s : Finset H)
    (hs : ∀ g ∈ s, ∀ k, sameStep g k → k ∈ s) (hz : ∀ g ∈ s, classWeight U g = 0)
    {A : Matrix I I ℝ} (ha : ∀ i j, A i j = A j i) :
    ∑ g ∈ s, charReal U g * term A g.val = 0 := by
  have hm : ∀ g ∈ s, stepClass g ∈ s.image stepClass := fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_eq_zero
  intro t ht
  obtain ⟨g,hg,rfl⟩ := mem_image.mp ht
  have e : s.filter (fun k => stepClass k = stepClass g) = stepClass g := by
    ext k
    rw [mem_filter,stepClass_eq hc]
    exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,h.2⟩,fun h =>
      ⟨hs g hg k (mem_filter.mp h).2,(mem_filter.mp h).2⟩⟩
  rw [e]
  calc
    _ = ∑ k ∈ stepClass g, charReal U k * term A g.val :=
      sum_congr rfl fun k hk => congrArg (_ * ·) ((mem_filter.mp hk).2.term_eq hc ha)
    _ = 0 := by rw [← sum_mul,← classWeight,hz g hg,zero_mul]

end QuantumImmanantPetz
