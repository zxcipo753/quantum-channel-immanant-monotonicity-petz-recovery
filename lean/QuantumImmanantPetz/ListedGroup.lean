module

public import QuantumImmanantPetz.PermutationRanking

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! A listed subset of ranks defines a subgroup. Repacking the
member list is an injectivity certificate for its numerical name. -/

def listedRule (n s : ℕ) : Bool :=
  let H := ccMembers s
  decide (0 ∈ H) && (H.foldl ccPutBit 0 == s) &&
    (H.all fun i => decide (i < n.factorial) && decide (rankInv i ∈ H) &&
      H.all fun j => decide (rankMul i j ∈ H))

variable {n s t i k : ℕ}

theorem listed_data (h : listedRule n s = true) :
    0 ∈ ccMembers s ∧ (ccMembers s).foldl ccPutBit 0 = s ∧
      ∀ i ∈ ccMembers s, i < n.factorial ∧ rankInv i ∈ ccMembers s ∧
        ∀ j ∈ ccMembers s, rankMul i j ∈ ccMembers s := by
  simpa only [listedRule,Bool.and_eq_true,List.all_eq_true,
    beq_iff_eq,decide_eq_true_eq,and_assoc] using h

theorem listed_lt (h : listedRule n s = true) (hi : i ∈ ccMembers s) :
    i < n.factorial := ((listed_data h).2.2 i hi).1

def listedGroup (h : ranksValid n) (hs : listedRule n s = true) : Subgroup (Perm (Fin n)) where
  carrier := {g | ∃ i ∈ ccMembers s, rankPerm h i = g}
  one_mem' := ⟨0,(listed_data hs).1,rank_unit h⟩
  mul_mem' := by
    rintro _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
    exact ⟨rankMul i j,((listed_data hs).2.2 i hi).2.2 j hj,
      (rank_mul h (listed_lt hs hi) (listed_lt hs hj)).2⟩
  inv_mem' := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨rankInv i,((listed_data hs).2.2 i hi).2.1,(rank_inv h (listed_lt hs hi)).2⟩

theorem listed_membership (h : ranksValid n) (hs : listedRule n s = true)
    (hi : i < n.factorial) :
    rankPerm h i ∈ listedGroup h hs ↔ i ∈ ccMembers s := by
  refine ⟨?_,fun e => ⟨i,e,rfl⟩⟩
  rintro ⟨j,hj,he⟩
  rwa [← rank_injective h (listed_lt hs hj) hi he]

theorem listed_injective (h : ranksValid n) (hs : listedRule n s = true)
    (ht : listedRule n t = true) (he : listedGroup h hs = listedGroup h ht) : s = t := by
  have e : ccMembers s = ccMembers t := by
    have hm (j : ℕ) : j ∈ ccMembers s ↔ j ∈ ccMembers t := by
      by_cases hj : j < n.factorial
      · rw [← listed_membership h hs hj,← listed_membership h ht hj,he]
      · exact iff_of_false (fun k => hj (listed_lt hs k)) (fun k => hj (listed_lt ht k))
    unfold ccMembers at hm ⊢
    apply List.filter_congr
    intro j hj
    have k := hm j
    rw [List.mem_filter,List.mem_filter,and_iff_right hj,and_iff_right hj] at k
    exact Bool.eq_iff_iff.mpr k
  exact (listed_data hs).2.1.symm.trans
    ((congrArg (fun l : List ℕ => l.foldl ccPutBit 0) e).trans (listed_data ht).2.1)

def productHistory (l : List ℕ) (a : ℕ) :=
  let i := a / 128
  let j := a % 128
  if decide (i ∈ l) && decide (j ∈ l) then rankMul i j :: l else l

def representedInside (h : ranksValid n) (K : Subgroup (Perm (Fin n))) (l : List ℕ) :=
  ∀ i ∈ l, i < n.factorial ∧ rankPerm h i ∈ K

theorem history_sound (h : ranksValid n) (K : Subgroup (Perm (Fin n))) (w l : List ℕ)
    (hl : representedInside h K l) : representedInside h K (w.foldl productHistory l) := by
  induction w generalizing l with
  | nil => exact hl
  | cons a w ih =>
    rw [List.foldl_cons]
    apply ih
    simp only [productHistory,Bool.and_eq_true,decide_eq_true_eq]
    split
    next he =>
      obtain ⟨hi,h₁⟩ := hl _ he.1
      obtain ⟨hj,h₂⟩ := hl _ he.2
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx'
      · exact ⟨(rank_mul h hi hj).1,by rw [(rank_mul h hi hj).2]; exact K.mul_mem h₁ h₂⟩
      · exact hl _ hx'
    next => exact hl

def outsideRank (s x : ℕ) :=
  (ccMembers s).flatMap fun a => (ccMembers s).map fun b => rankMul a (rankMul x b)

theorem outside_sound (h : ranksValid n) (hs : listedRule n s = true)
    {K : Subgroup (Perm (Fin n))} (hle : listedGroup h hs ≤ K)
    (hi : i < n.factorial) (hk : k ∈ outsideRank s i) (hx : rankPerm h k ∈ K) :
    rankPerm h i ∈ K := by
  obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp hk
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
  have ea := hle (show rankPerm h a ∈ listedGroup h hs from ⟨a,ha,rfl⟩)
  have eb := hle (show rankPerm h b ∈ listedGroup h hs from ⟨b,hb,rfl⟩)
  have e := rank_mul h hi (listed_lt hs hb)
  rw [(rank_mul h (listed_lt hs ha) e.1).2,e.2] at hx
  have z := K.mul_mem (K.mul_mem (K.inv_mem ea) hx) (K.inv_mem eb)
  rwa [inv_mul_cancel_left,mul_inv_cancel_right] at z

end QuantumImmanantPetz
