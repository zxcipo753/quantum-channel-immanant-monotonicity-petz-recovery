module

public import QuantumImmanantPetz.SectorOptics
public import QuantumImmanantPetz.ClassicalCriterion

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Support of the character projector on individual words. If a
basis word is annihilated, every simultaneous linear substitution of
its letters is annihilated as well. -/

variable {I X D : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype D] [DecidableEq D] {H : Subgroup (Perm I)}
    {U : H →* unitary (Matrix D D ℂ)}

def basisLetter (x y : X) : ℂ := if x = y then 1 else 0
def basisWord (v : I → X) := word (basisLetter ∘ v)

omit [Fintype X] [DecidableEq I] in
theorem basisWord_value (v w : I → X) : basisWord v w = if v = w then 1 else 0 := by
  by_cases e : v = w
  · subst w
    simp [basisWord,word,basisLetter]
  rw [ite_eq_right e,basisWord,word]
  obtain ⟨i,h⟩ := Function.ne_iff.mp e
  exact prod_eq_zero (mem_univ i) (by simp [basisLetter,h])

omit [Fintype X] [DecidableEq I] in
theorem basisWord_move (v w : I → X) (g : Perm I) :
    basisWord v (wordMove g w) = if v ∘ g = w then 1 else 0 := by
  rw [basisWord,word_shift]
  exact basisWord_value (v ∘ g) w

theorem basisWord_pair (v : I → X) (f : (I → X) → ℂ) :
    wordPair (basisWord v) f = f v := by
  simp [wordPair,basisWord_value]

def seen (U : H →* unitary (Matrix D D ℂ)) (v : I → X) :=
  sector U (basisWord v) v ≠ 0

theorem seen_iff [Nonempty D] (hu : irreducible U) (v : I → X) :
    seen U v ↔ sector U (basisWord v) ≠ 0 := by
  constructor
  · intro h e
    exact h (congrFun e v)
  · intro h he
    have e := sector_positive hu (basisWord v)
    rw [basisWord_pair,he,eq_comm,Complex.ofReal_eq_zero] at e
    apply h
    funext w
    exact Complex.normSq_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp e w (mem_univ w))

theorem basis_substitution (U : H →* unitary (Matrix D D ℂ)) (v : I → X)
    (L : X → X → ℂ) (w : I → X) :
    sector U (word (L ∘ v)) w =
      ∑ b : I → X, sector U (basisWord v) b * word (L ∘ b) w := by
  have e (g : H) : word (L ∘ v) (wordMove g.val w) =
      ∑ b : I → X, basisWord v (wordMove g.val b)*word (L ∘ b) w := by
    simp only [basisWord_move,ite_mul,one_mul,zero_mul,sum_ite_eq,
      ite_eq_left (mem_univ _),word_shift]
    rfl
  rw [sector]
  simp_rw [e]
  simp only [sector,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem unseen_kernel [Nonempty D] (hu : irreducible U) {v : I → X} (hv : ¬seen U v)
    (L : X → X → ℂ) (w : I → X) : sector U (word (L ∘ v)) w = 0 := by
  have he := not_ne_iff.mp (mt (seen_iff hu v).mpr hv)
  rw [basis_substitution,he]
  simp

omit [DecidableEq X] in
theorem expand_letters (U : H →* unitary (Matrix D D ℂ)) (C L : X → X → ℂ)
    (v : I → X) (w : I → X) :
    sector U (word (fun i x => ∑ y, C (v i) y*L y x)) w =
      ∑ b : I → X, (∏ i, C (v i) (b i))*sector U (word (L ∘ b)) w := by
  have e (g : H) :
      word (fun i x => ∑ y, C (v i) y*L y x) (wordMove g.val w) =
      ∑ b : I → X, (∏ i, C (v i) (b i))*word (L ∘ b) (wordMove g.val w) := by
    unfold word
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun b _ => by rw [prod_mul_distrib]; rfl
  rw [sector]
  simp_rw [e]
  simp only [sector,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem identity_seen [Nonempty D] (U : H →* unitary (Matrix D D ℂ)) :
    seen U (id : I → I) := by
  have h (g : H) : id ∘ g.val = (id : I → I) ↔ g = 1 := by
    constructor
    · intro e
      exact Subtype.ext (Equiv.ext fun i => congrFun e i)
    · rintro rfl
      rfl
  simp only [seen,sector,basisWord_move,h,mul_ite,mul_one,mul_zero,sum_ite_eq',
    ite_eq_left (mem_univ _),character_one]
  unfold sectorFactor
  positivity

end QuantumImmanantPetz
