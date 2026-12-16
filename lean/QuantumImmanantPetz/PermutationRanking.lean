module

public import QuantumImmanantPetz.CensusEvaluation

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Relate the integer multiplication table to ordinary permutations
of Fin n. The first n factorial rows fix the initial 5 - n positions.
The remaining digits are shifted to start at zero. -/

def rankDigit (n i j : ℕ) := ccDigit ccBook i (5-n+j) - (5-n)
def rankMul := ccTimes ccTable
def rankInv := ccInverseAt ccBook

def rankCheck (n : ℕ) (i : ℕ) : Bool :=
  let r := List.range n
  let l := List.range n.factorial
  let f := rankDigit n i
  (r.all fun j => decide (f j < n) && (i != 0 || (f j == j))) &&
    (decide (rankInv i < n.factorial) && (rankMul (rankInv i) i == 0)) &&
    ((List.range i).all fun k => r.any fun j => f j != rankDigit n k j) &&
    (l.all fun k => decide (rankMul i k < n.factorial) &&
      r.all fun j => rankDigit n (rankMul i k) j == f (rankDigit n k j))

def ranksValid (n : ℕ) := (List.range n.factorial).all (rankCheck n) = true

variable {n i j k : ℕ}

theorem rank_data (h : ranksValid n) (hi : i < n.factorial) :
    (∀ j < n, rankDigit n i j < n ∧ (i ≠ 0 ∨ rankDigit n i j = j)) ∧
    (rankInv i < n.factorial ∧ rankMul (rankInv i) i = 0) ∧
    (∀ k < i, ∃ j < n, rankDigit n i j ≠ rankDigit n k j) ∧
    ∀ k < n.factorial, rankMul i k < n.factorial ∧
      ∀ j < n, rankDigit n (rankMul i k) j = rankDigit n i (rankDigit n k j) := by
  have z := List.all_eq_true.mp (show (List.range n.factorial).all (rankCheck n) = true
    from h) i (List.mem_range.mpr hi)
  simpa only [rankCheck,List.all_eq_true,List.any_eq_true,List.mem_range,Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq,and_assoc] using z

theorem rank_zero (h : ranksValid n) (hj : j < n) : rankDigit n 0 j = j :=
  ((rank_data h (Nat.factorial_pos n)).1 j hj).2.resolve_left (not_not.mpr rfl)

def rankMap (h : ranksValid n) (hi : i < n.factorial) (j : Fin n) : Fin n :=
  ⟨rankDigit n i j,((rank_data h hi).1 j j.isLt).1⟩

theorem rank_left (h : ranksValid n) (hi : i < n.factorial) :
    Function.LeftInverse (rankMap h (rank_data h hi).2.1.1) (rankMap h hi) := by
  intro x
  apply Fin.ext
  change rankDigit n (rankInv i) (rankDigit n i x) = x.val
  rw [← ((rank_data h (rank_data h hi).2.1.1).2.2.2 i hi).2 x x.isLt,
    (rank_data h hi).2.1.2,rank_zero h x.isLt]

def rankPerm (h : ranksValid n) (i : ℕ) : Perm (Fin n) :=
  if hi : i < n.factorial then
    Equiv.ofBijective (rankMap h hi) (Finite.injective_iff_bijective.mp (rank_left h hi).injective)
  else 1

theorem rank_action (h : ranksValid n) (hi : i < n.factorial) (x : Fin n) :
    (rankPerm h i x).val = rankDigit n i x := by
  rw [rankPerm,dite_eq_left hi]
  rfl

theorem rank_unit (h : ranksValid n) : rankPerm h 0 = 1 := by
  apply Equiv.ext
  intro x
  apply Fin.ext
  exact (rank_action h (Nat.factorial_pos n) x).trans (rank_zero h x.isLt)

theorem rank_mul (h : ranksValid n) (hi : i < n.factorial) (hk : k < n.factorial) :
    rankMul i k < n.factorial ∧ rankPerm h (rankMul i k) = rankPerm h i * rankPerm h k := by
  obtain ⟨hm,he⟩ := (rank_data h hi).2.2.2 k hk
  refine ⟨hm,?_⟩
  apply Equiv.ext
  intro x
  apply Fin.ext
  rw [Perm.mul_apply,rank_action h hm,rank_action h hi,rank_action h hk,he _ x.isLt]

theorem rank_inv (h : ranksValid n) (hi : i < n.factorial) :
    rankInv i < n.factorial ∧ rankPerm h (rankInv i) = (rankPerm h i)⁻¹ := by
  obtain ⟨hk,e⟩ := (rank_data h hi).2.1
  have he := (rank_mul h hk hi).2
  rw [e,rank_unit] at he
  exact ⟨hk,eq_inv_of_mul_eq_one_left he.symm⟩

theorem rank_injective (h : ranksValid n) (hi : i < n.factorial) (hk : k < n.factorial)
    (he : rankPerm h i = rankPerm h k) : i = k := by
  have sep (a b : ℕ) (ha : a < n.factorial) (hb : b < a)
      (e : rankPerm h a = rankPerm h b) : False := by
    obtain ⟨j,hj,hne⟩ := (rank_data h ha).2.2.1 b hb
    exact hne ((rank_action h ha ⟨j,hj⟩).symm.trans
      ((congrArg (fun g : Perm (Fin n) => (g ⟨j,hj⟩).val) e).trans
        (rank_action h (hb.trans ha) ⟨j,hj⟩)))
  exact le_antisymm (le_of_not_gt fun e => sep i k hi e he)
    (le_of_not_gt fun e => sep k i hk e he.symm)

theorem rank_surjective (h : ranksValid n) (g : Perm (Fin n)) :
    ∃ i < n.factorial, rankPerm h i = g := by
  let F := fun i : Fin n.factorial => rankPerm h i
  have hf : Function.Bijective F :=
    (Fintype.bijective_iff_injective_and_card F).mpr
      ⟨fun i j e => Fin.ext (rank_injective h i.isLt j.isLt e),by rw [Fintype.card_perm,
        Fintype.card_fin,Fintype.card_fin]⟩
  obtain ⟨i,hi⟩ := hf.surjective g
  exact ⟨i,i.isLt,hi⟩

end QuantumImmanantPetz
