module

public import QuantumImmanantPetz.PairTest

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The classical infinitesimal criterion for an arbitrary real
coefficient function on a subgroup. The two experiments in the segment
may have different alphabets. -/

variable {I X Y : Type} [Fintype X] [Fintype Y] {t a : ℝ}

def splitRows (P : Matrix I X ℝ) (Q : Matrix I Y ℝ) (t : ℝ) : Matrix I (X ⊕ Y) ℝ :=
  Matrix.of fun i => Sum.elim (fun x => (1-t)*P i x) (fun y => t*Q i y)

theorem split_stoch {P : Matrix I X ℝ} {Q : Matrix I Y ℝ} (hp : Stoch P) (hq : Stoch Q)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : Stoch (splitRows P Q t) := by
  intro i
  constructor
  · rintro (x|y)
    · exact mul_nonneg (sub_nonneg.mpr ht.2) ((hp i).1 x)
    · exact mul_nonneg ht.1 ((hq i).1 y)
  · simp only [splitRows,Matrix.of_apply,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      ← mul_sum,(hp i).2,(hq i).2,mul_one,sub_add_cancel]

theorem split_overlaps {P : Matrix I X ℝ} {Q : Matrix I Y ℝ} (hp : Stoch P) (hq : Stoch Q)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (a : ℝ) :
    overlaps a (splitRows P Q t) = segmentArray (overlaps a P) (overlaps a Q) t := by
  ext i j
  simp only [overlaps,Matrix.of_apply,overlap,splitRows,Fintype.sum_sum_type,Sum.elim_inl,
    Sum.elim_inr,segmentArray,mul_sum]
  have u := sub_nonneg.mpr ht.2
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun x _ => ?_
    rw [ker_mul a u u ((hp i).1 x) ((hp j).1 x),ker_diag a u]
  · refine sum_congr rfl fun y _ => ?_
    rw [ker_mul a ht.1 ht.1 ((hq i).1 y) ((hq j).1 y),ker_diag a ht.1]

variable [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

theorem split_move [DecidableEq X] (P : Matrix I X ℝ) {T : Matrix I I ℝ} (hT : Stoch T) (t : ℝ) :
    ∃ R : Matrix (X ⊕ I) (X ⊕ I) ℝ, Stoch R ∧
      splitRows P (Matrix.of atom) t * R = splitRows P T t := by
  let R := Matrix.fromBlocks (Matrix.of (atom (I := X))) 0 0 T
  refine ⟨R,?_,?_⟩
  · rintro (x|i)
    · constructor
      · rintro (y|j)
        · exact (atom_law x).1 y
        · exact le_rfl
      · rw [Fintype.sum_sum_type]
        change (∑ y, atom x y) + (∑ _j : I, (0:ℝ)) = 1
        rw [(atom_law _).2,sum_const_zero,add_zero]
    · constructor
      · rintro (y|j)
        · exact le_rfl
        · exact (hT i).1 j
      · rw [Fintype.sum_sum_type]
        change (∑ _x : X, (0:ℝ)) + (∑ j, T i j) = 1
        rw [(hT _).2,sum_const_zero,zero_add]
  · ext i k
    cases k <;> simp [Matrix.mul_apply,Fintype.sum_sum_type,splitRows,R,atom]

def classicalDecreasing (a : ℝ) (c : H → ℝ) : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (P : Matrix I X ℝ) (T : Matrix X Y ℝ),
    Stoch P → Stoch T → polynomial c (overlaps a (P*T)) ≤ polynomial c (overlaps a P)

theorem classical_derivative_iff (ha : a ∈ Set.Ioo (0:ℝ) 1) (c : H → ℝ) :
    classicalDecreasing a c ↔
      ∀ (X : Type) [Fintype X] (P : Matrix I X ℝ), Stoch P → localSigns a c (overlaps a P) := by
  constructor
  · intro h J _ P hp
    apply signs_of_moves ha
    intro i j _ u hu
    apply derivative_compare
    intro t ht
    have hm := move_stoch i j hu
    obtain ⟨R,hR,e⟩ := split_move P hm t
    have h₀ : Stoch (Matrix.of (atom (I := I))) := fun k => atom_law k
    have e₀ : overlaps a (Matrix.of (atom (I := I))) = Matrix.of atom :=
      Matrix.ext fun k l => atom_overlap ha.1 ha.2 k l
    have p := h _ _ _ R (split_stoch hp h₀ ht) hR
    rwa [e,split_overlaps hp hm ht,split_overlaps hp h₀ ht,e₀] at p
  · intro h J K _ _ P T hp ht
    have hq := stoch_mul hp ht
    apply segment_antitone
    intro t hu
    have s := h _ _ (split_stoch hp hq hu)
    rw [split_overlaps hp hq hu] at s
    refine direction_nonpos ?_ (fun i j => sub_nonneg.mpr (classical_dpi ha.1 ha.2 hp ht i j)) ?_ s
    · intro i
      change overlap a ((P*T) i) ((P*T) i) - overlap a (P i) (P i) = 0
      rw [overlap_self _ (hq i),overlap_self _ (hp i),sub_self]
    · intro he i j
      have e (U : Type) [Fintype U] (p q : U → ℝ) : overlap a p q = overlap a q p := by
        have u := overlap_flip a q p
        rwa [show 1-a = a by linarith] at u
      change overlap a ((P*T) i) ((P*T) j) - overlap a (P i) (P j) = _
      rw [e _ ((P*T) i), e _ (P i)]
      rfl

end QuantumImmanantPetz
