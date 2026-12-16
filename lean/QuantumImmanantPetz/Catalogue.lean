module

public import QuantumImmanantPetz.ListedGroup

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Completeness of a finite subgroup catalogue. If a proposed group
contains a listed subgroup and an element in a certified double coset,
it contains all entries of the product history for that coset. -/

abbrev ExtensionCode := ℕ × ℕ × List ℕ

def extensionCheck (n : ℕ) (L : List ℕ) (s : ℕ) (w : ExtensionCode) : Bool :=
  let x := w.1
  let t := w.2.1
  let pool := w.2.2.foldl productHistory (x :: ccMembers s)
  decide (x < n.factorial) && decide (t ∈ L) &&
    decide ((ccMembers s).length < (ccMembers t).length) &&
    (ccMembers t).all fun a => decide (a ∈ pool)

def catalogueRow (n : ℕ) (L : List ℕ) (J : ℕ → List ExtensionCode) (s : ℕ) : Bool :=
  let cover := ccMembers s ++ (J s).flatMap (fun w => outsideRank s w.1)
  listedRule n s && (J s).all (extensionCheck n L s) &&
    (List.range n.factorial).all fun k => decide (k ∈ cover)

variable {n s : ℕ} {L : List ℕ} {J : ℕ → List ExtensionCode}

theorem catalogue_fields (h : catalogueRow n L J s = true) :
    (listedRule n s = true ∧ ∀ w ∈ J s, extensionCheck n L s w = true) ∧
      ∀ i < n.factorial, i ∈ ccMembers s ∨ ∃ w ∈ J s, i ∈ outsideRank s w.1 := by
  simpa only [catalogueRow,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    decide_eq_true_eq,List.mem_append,List.mem_flatMap] using h

theorem extension_fields {w : ExtensionCode} (h : extensionCheck n L s w = true) :
    w.1 < n.factorial ∧ w.2.1 ∈ L ∧ (ccMembers s).length < (ccMembers w.2.1).length ∧
      ∀ i ∈ ccMembers w.2.1, i ∈ w.2.2.foldl productHistory (w.1 :: ccMembers s) := by
  simpa only [extensionCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    and_assoc] using h

def catalogueProof (n : ℕ) (L : List ℕ) (J : ℕ → List ExtensionCode) : Prop :=
  1 ∈ L ∧ L.Nodup ∧ L.all (catalogueRow n L J) = true

theorem catalogue_valid (hl : catalogueProof n L J) (hs : s ∈ L) :
    listedRule n s = true :=
  (catalogue_fields (List.all_eq_true.mp hl.2.2 s hs)).1.1

def decodeGroup (h : ranksValid n) (hl : catalogueProof n L J) (s : ↥L.toFinset) :=
  listedGroup h (catalogue_valid hl (List.mem_toFinset.mp s.property))

theorem decode_bijective (h : ranksValid n) (hl : catalogueProof n L J) :
    Function.Bijective (decodeGroup h hl) := by
  constructor
  · intro s t e
    exact Subtype.ext (listed_injective h (catalogue_valid hl (List.mem_toFinset.mp s.property))
      (catalogue_valid hl (List.mem_toFinset.mp t.property)) e)
  intro K
  let F := fun s => representedInside h K (ccMembers s)
  let B := L.toFinset.filter F
  have h₀ : ccMembers 1 = [0] := by decide +kernel
  have hb : B.Nonempty := by
    refine ⟨1,mem_filter.mpr ⟨List.mem_toFinset.mpr hl.1,?_⟩⟩
    unfold F
    rw [h₀]
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    exact ⟨Nat.factorial_pos _,by rw [rank_unit]; exact K.one_mem⟩
  obtain ⟨s,hs,hm⟩ := exists_max_image B (fun u => (ccMembers u).length) hb
  obtain ⟨hs',hf⟩ := mem_filter.mp hs
  have ha := catalogue_fields (List.all_eq_true.mp hl.2.2 s (List.mem_toFinset.mp hs'))
  have hle : listedGroup h ha.1.1 ≤ K := by
    rintro _ ⟨i,hi,rfl⟩
    exact (hf i hi).2
  refine ⟨⟨s,hs'⟩,le_antisymm hle ?_⟩
  intro g hg
  obtain ⟨i,hi,rfl⟩ := rank_surjective h g
  rcases ha.2 i hi with e|⟨w,hw,he⟩
  · exact ⟨i,e,rfl⟩
  have hw' := extension_fields (ha.1.2 w hw)
  have hx := outside_sound h ha.1.1 hle hw'.1 he hg
  have hk : representedInside h K (w.1 :: ccMembers s) := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl|h'
    · exact ⟨hw'.1,hx⟩
    · exact hf _ h'
  have ht : w.2.1 ∈ B := mem_filter.mpr ⟨List.mem_toFinset.mpr hw'.2.1,
    fun j hj => history_sound h K w.2.2 _ hk j (hw'.2.2.2 j hj)⟩
  exact (not_lt_of_ge (hm _ ht) hw'.2.2.1).elim

theorem catalogue_card (h : ranksValid n) (hl : catalogueProof n L J) :
    Nat.card (Subgroup (Perm (Fin n))) = L.length := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (decode_bijective h hl)),Nat.card_eq_fintype_card,
    Fintype.card_coe,List.toFinset_card_of_nodup hl.2.1]

end QuantumImmanantPetz
