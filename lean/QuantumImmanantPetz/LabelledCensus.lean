module

public import QuantumImmanantPetz.CharacterCount
public import QuantumImmanantPetz.LabelEvaluation

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The five counts are cardinalities of actual subgroups and of
subgroup/character pairs, including each trivial subgroup. -/

theorem subgroup_pair_count (n : ℕ) (h : ranksValid n)
    {L : List ℕ} {J : ℕ → List ExtensionCode} (hl : catalogueProof n L J) :
    Nat.card (Σ H : Subgroup (Perm (Fin n)), characterLines H) =
    Nat.card (Σ H : Subgroup (Perm (Fin n)), ConjClasses H) := by
  let : Fintype (Subgroup (Perm (Fin n))) := Fintype.ofEquiv _
    (Equiv.ofBijective _ (decode_bijective h hl))
  let (H : Subgroup (Perm (Fin n))) : Finite (characterLines H) := by
    let : Fintype (ConjClasses H) := Fintype.ofFinite _
    exact (line_independent (G := H)).finite
  rw [Nat.card_sigma,Nat.card_sigma]
  exact sum_congr rfl fun H _ => character_line_count H

def subgroupTally (n : ℕ) :=
  (Nat.card (Subgroup (Perm (Fin n))),
    Nat.card (Σ H : Subgroup (Perm (Fin n)), characterLines H))

theorem labelled_census :
    subgroupTally 1 = (1,1) ∧ subgroupTally 2 = (2,3) ∧ subgroupTally 3 = (6,13) ∧
      subgroupTally 4 = (30,95) ∧ subgroupTally 5 = (156,617) := by
  unfold subgroupTally
  rw [subgroup_pair_count _ actionValid1 catalogueValid1,
    subgroup_pair_count _ actionValid2 catalogueValid2,
    subgroup_pair_count _ actionValid3 catalogueValid3,
    subgroup_pair_count _ actionValid4 catalogueValid4,
    subgroup_pair_count _ actionValid5 catalogueValid5,
    labelledCount1.1,labelledCount1.2,labelledCount2.1,labelledCount2.2,
    labelledCount3.1,labelledCount3.2,labelledCount4.1,labelledCount4.2,
    labelledCount5.1,labelledCount5.2]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem labelled_totals :
    ((subgroupTally 1).1+(subgroupTally 2).1+(subgroupTally 3).1+
      (subgroupTally 4).1+(subgroupTally 5).1 = 195) ∧
    ((subgroupTally 1).2+(subgroupTally 2).2+(subgroupTally 3).2+
      (subgroupTally 4).2+(subgroupTally 5).2 = 729) := by
  obtain ⟨a,b,c,d,e⟩ := labelled_census
  rw [a,b,c,d,e]
  exact ⟨rfl,rfl⟩

end QuantumImmanantPetz
