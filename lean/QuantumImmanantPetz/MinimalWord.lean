module

public import QuantumImmanantPetz.BasisWord

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Nonempty D] {H : Subgroup (Perm I)} {U : H →* unitary (Matrix D D ℂ)}

def letters (v : I → I) := univ.image v
def positions (v : I → I) (c : I) := univ.filter fun i => v i = c

def minimalLetter (U : H →* unitary (Matrix D D ℂ)) (v : I → I) (c : I) :=
  ∀ b : I → I, seen U b → letters b ⊆ letters v → positions b c ⊆ positions v c →
    positions v c ⊆ positions b c

theorem sparse_word (U : H →* unitary (Matrix D D ℂ)) :
    (∃ v : I → I, seen U v ∧ (letters v).card ≤ 2) ∨
    ∃ (v : I → I) (a b c : I), seen U v ∧ minimalLetter U v c ∧
      a ∈ letters v ∧ b ∈ letters v ∧ c ∈ letters v ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  let S := univ.filter (seen U (X := I))
  have hs : S.Nonempty := ⟨id,mem_filter.mpr ⟨mem_univ _,identity_seen U⟩⟩
  obtain ⟨w,hw,hm⟩ := exists_min_image S (fun f => (letters f).card) hs
  rcases le_or_gt (letters w).card 2 with h|h
  · exact Or.inl ⟨w,(mem_filter.mp hw).2,h⟩
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp h
  let R := S.filter fun f => letters f ⊆ letters w
  have hr : R.Nonempty := ⟨w,mem_filter.mpr ⟨hw,fun _ hi => hi⟩⟩
  obtain ⟨v,hv,hv'⟩ := exists_min_image R (fun f => (positions f c).card) hr
  obtain ⟨hv₀,hv₁⟩ := mem_filter.mp hv
  have he : letters v = letters w := eq_of_subset_of_card_le hv₁ (hm v hv₀)
  refine Or.inr ⟨v,a,b,c,(mem_filter.mp hv₀).2,?_,he.symm ▸ ha,he.symm ▸ hb,
    he.symm ▸ hc,hab,hac,hbc⟩
  intro f hf hl hp
  have hf' : f ∈ R := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,hf⟩,hl.trans hv₁⟩
  exact (eq_of_subset_of_card_le hp (hv' f hf')).symm.subset

omit [Nonempty D] in
theorem minimalLetter.rigid {v w : I → I} {c : I} (hm : minimalLetter U v c)
    (hw : seen U w) (hc : ∀ i, w i = v i ∨ (v i = c ∧ w i ∈ letters v)) : w = v := by
  have h₁ : letters w ⊆ letters v := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rcases hc i with e|e
    · exact mem_image.mpr ⟨i,mem_univ _,e.symm⟩
    · exact e.2
  have h₂ : positions w c ⊆ positions v c := by
    intro i hi
    have h := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,(hc i).elim (fun e => e.symm.trans h) And.left⟩
  funext i
  rcases hc i with e|⟨e,_⟩
  · exact e
  · exact (mem_filter.mp (hm w hw h₁ h₂ (mem_filter.mpr ⟨mem_univ _,e⟩))).2.trans e.symm

theorem minimal_expansion (hu : irreducible U) {v : I → I} {c : I}
    (hm : minimalLetter U v c) (C L : I → I → ℂ)
    (h : ∀ i j, C (v i) j ≠ 0 → j = v i ∨ (v i = c ∧ j ∈ letters v)) (w : I → I) :
    sector U (word (fun i x => ∑ y, C (v i) y * L y x)) w =
      (∏ i, C (v i) (v i)) * sector U (word (L ∘ v)) w := by
  rw [expand_letters,sum_eq_single_of_mem v (mem_univ _)]
  intro b _ hb
  by_cases hs : seen U b
  · have e : ∃ i, C (v i) (b i) = 0 := by
      by_contra! he
      exact hb (hm.rigid hs (fun i => h i _ (he i)))
    obtain ⟨i,hi⟩ := e
    rw [prod_eq_zero (mem_univ i) hi,zero_mul]
  · rw [unseen_kernel hu hs,mul_zero]

end QuantumImmanantPetz
