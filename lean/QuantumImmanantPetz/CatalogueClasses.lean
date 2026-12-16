module

public import QuantumImmanantPetz.Catalogue

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Count conjugacy classes intrinsically. The least rank in each
orbit is unique. This part does not use the character table. -/

def rankConjugate (k i : ℕ) := rankMul (rankMul k i) (rankInv k)

def rankReps (s : ℕ) :=
  (ccMembers s).filter fun i => (ccMembers s).all fun k => decide (i ≤ rankConjugate k i)

variable {n s i j k : ℕ}

theorem rank_rep_iff :
    i ∈ rankReps s ↔ i ∈ ccMembers s ∧ ∀ k ∈ ccMembers s, i ≤ rankConjugate k i := by
  simp only [rankReps,List.mem_filter,List.all_eq_true,decide_eq_true_eq]

def listedElement (h : ranksValid n) (hs : listedRule n s = true)
    (hi : i ∈ ccMembers s) : listedGroup h hs := ⟨rankPerm h i,i,hi,rfl⟩

theorem conjugate_mem (hs : listedRule n s = true)
    (hk : k ∈ ccMembers s) (hi : i ∈ ccMembers s) : rankConjugate k i ∈ ccMembers s := by
  have h := (listed_data hs).2.2
  exact (h _ ((h _ hk).2.2 _ hi)).2.2 _ (h _ hk).2.1

theorem listed_conj (h : ranksValid n) (hs : listedRule n s = true)
    (hi : i ∈ ccMembers s) (hj : j ∈ ccMembers s) :
    ConjClasses.mk (listedElement h hs hi) = ConjClasses.mk (listedElement h hs hj) ↔
      ∃ k ∈ ccMembers s, rankConjugate k i = j := by
  have e (k : ℕ) (hk : k ∈ ccMembers s) :
      rankPerm h (rankConjugate k i) = rankPerm h k * rankPerm h i * (rankPerm h k)⁻¹ := by
    have a := rank_mul h (listed_lt hs hk) (listed_lt hs hi)
    have b := rank_inv h (listed_lt hs hk)
    rw [rankConjugate,(rank_mul h a.1 b.1).2,a.2,b.2]
  rw [ConjClasses.mk_eq_mk_iff_isConj,isConj_iff]
  constructor
  · rintro ⟨⟨_,k,hk,rfl⟩,he⟩
    exact ⟨k,hk,rank_injective h (listed_lt hs (conjugate_mem hs hk hi)) (listed_lt hs hj)
      ((e k hk).trans (congrArg Subtype.val he))⟩
  · rintro ⟨k,hk,rfl⟩
    exact ⟨listedElement h hs hk,Subtype.ext (e k hk).symm⟩

theorem class_card (h : ranksValid n) (hs : listedRule n s = true) :
    Nat.card (ConjClasses (listedGroup h hs)) = (rankReps s).length := by
  let C := fun i : ↥(rankReps s).toFinset =>
    ConjClasses.mk (listedElement h hs (rank_rep_iff.mp (List.mem_toFinset.mp i.property)).1)
  have hC : Function.Bijective C := by
    constructor
    · intro i j he
      obtain ⟨hi,ei⟩ := rank_rep_iff.mp (List.mem_toFinset.mp i.property)
      obtain ⟨hj,ej⟩ := rank_rep_iff.mp (List.mem_toFinset.mp j.property)
      obtain ⟨a,ha,ea⟩ := (listed_conj h hs hi hj).mp he
      obtain ⟨b,hb,eb⟩ := (listed_conj h hs hj hi).mp he.symm
      exact Subtype.ext (le_antisymm ((ei a ha).trans_eq ea) ((ej b hb).trans_eq eb))
    · intro c
      obtain ⟨u,rfl⟩ := ConjClasses.mk_surjective c
      obtain ⟨i,hi,he⟩ := u.property
      have hu : listedElement h hs hi = u := Subtype.ext he
      let T := (ccMembers s).toFinset.filter fun j =>
        ∃ hj : j ∈ ccMembers s, ConjClasses.mk (listedElement h hs hj) = ConjClasses.mk u
      have hn : T.Nonempty := ⟨i,mem_filter.mpr ⟨List.mem_toFinset.mpr hi,hi,
        congrArg ConjClasses.mk hu⟩⟩
      obtain ⟨j,hj,hm⟩ := exists_min_image T id hn
      obtain ⟨_,hj',e⟩ := mem_filter.mp hj
      have hrep : j ∈ rankReps s := by
        refine rank_rep_iff.mpr ⟨hj',fun k hk => ?_⟩
        have hx := conjugate_mem hs hk hj'
        have h' := (listed_conj h hs hj' hx).mpr ⟨k,hk,rfl⟩
        exact hm _ (mem_filter.mpr ⟨List.mem_toFinset.mpr hx,hx,h'.symm.trans e⟩)
      exact ⟨⟨j,List.mem_toFinset.mpr hrep⟩,e⟩
  have hd : (rankReps s).Nodup := (List.nodup_range.filter _).filter _
  rw [← Nat.card_congr (Equiv.ofBijective C hC),Nat.card_eq_fintype_card,Fintype.card_coe,
    List.toFinset_card_of_nodup hd]

theorem catalogue_classes {L : List ℕ} {J : ℕ → List ExtensionCode}
    (h : ranksValid n) (hl : catalogueProof n L J) :
    Nat.card (Σ H : Subgroup (Perm (Fin n)), ConjClasses H) =
      (L.map fun s => (rankReps s).length).sum := by
  let e := Equiv.ofBijective _ (decode_bijective h hl)
  rw [← Nat.card_congr (Equiv.sigmaCongrLeft (β := fun H : Subgroup (Perm (Fin n)) =>
    ConjClasses H) e),Nat.card_sigma,← List.sum_toFinset _ hl.2.1,
    ← Finset.sum_coe_sort L.toFinset (fun s => (rankReps s).length)]
  exact sum_congr rfl fun (s : L.toFinset) _ => class_card h (catalogue_valid hl (List.mem_toFinset.mp s.property))

end QuantumImmanantPetz
