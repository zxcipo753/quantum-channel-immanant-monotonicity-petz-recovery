module

public import QuantumImmanantPetz.PairCentralizer

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! If two negative transpositions are conjugate, their product
acts trivially in the irreducible representation. Every matrix of the
representation then commutes with the image of a pair exchange. -/

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {H : Subgroup (Perm I)} {U : H →* unitary (Matrix D D ℂ)} {a : ℝ}

variable [Nonempty D] {s t g : H}

omit [Fintype I] [DecidableEq I] in
theorem image_character (hu : irreducible U) (h : ∀ k, U g*U k = U k*U g) (k : H) :
    character U (g*k) = character U g * character U k := by
  obtain ⟨z,hz⟩ := scalar_commutant hu (A := (U g).val) (fun k => congrArg Subtype.val (h k))
  have hd : (Fintype.card D : ℂ) ≠ 0 := by positivity
  rw [character,character,character,← rep_mul,hz,Matrix.smul_mul,Matrix.one_mul,
    Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,smul_eq_mul,
    mul_div_cancel_right₀ _ hd,mul_div_assoc]

omit [Fintype I] [DecidableEq I] in
theorem image_sign (hu : irreducible U) (h : ∀ k, U g*U k = U k*U g)
    (h₁ : U (g*g) = 1) : character U g = 1 ∨ character U g = -1 := by
  have he : character U (g*g) = 1 := by
    rw [← character_one U]
    unfold character
    rw [h₁,map_one]
  rw [image_character hu h] at he
  have hz : (character U g - 1)*(character U g + 1) = 0 := by
    linear_combination he
  exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

omit [Fintype I] [DecidableEq I] in
theorem image_negative (hu : irreducible U) (h : ∀ k, U g*U k = U k*U g)
    (h₁ : g*g = 1) (h₂ : charReal U g ≤ 0) : character U g = -1 := by
  refine (image_sign hu h (by rw [h₁,map_one])).resolve_left ?_
  intro e
  rw [charReal,e,Complex.one_re] at h₂
  exact one_pos.not_ge h₂

omit [Fintype I] in
theorem exchangePair.image (he : exchangePair s t) (hu : irreducible U)
    (hn : charReal U s < 0) (hn' : charReal U t < 0) : U t = U s := by
  have hc : ∀ k, U (s*t)*U k = U k*U (s*t) := by
    intro k
    rw [← map_mul,← map_mul]
    rcases he.2.2.2.2 k with h|h
    · rw [← mul_assoc k,h.1,mul_assoc s k,h.2,mul_assoc]
    · rw [← mul_assoc k,h.1,mul_assoc t k,h.2,← mul_assoc t,← disjoint_commutes he.2.2.1]
  have hs := swap_square he.1
  have ht := swap_square he.2.1
  have hst : s*t*(s*t) = 1 := by
    rw [mul_assoc,← mul_assoc t,← disjoint_commutes he.2.2.1,mul_assoc s t,ht,mul_one,hs]
  have e : character U (s*t) = 1 := by
    refine (image_sign hu hc (by rw [hst,map_one])).resolve_right ?_
    intro e
    have hz := image_character hu hc t
    rw [mul_assoc,ht,mul_one,e,neg_one_mul] at hz
    have hz' := congrArg Complex.re hz
    rw [Complex.neg_re] at hz'
    unfold charReal at hn hn'
    linarith
  have hu' := character_maximal U (s*t) (by rw [e,Complex.one_re])
  apply mul_left_cancel (a := U s)
  rw [← map_mul,← map_mul,hu',hs,map_one]

omit [Fintype I] [Nonempty D] in
theorem exchangePair.comm (he : exchangePair s t) (e : U t = U s) (k : H) :
    U s*U k = U k*U s := by
  rcases he.2.2.2.2 k with h|h
  · rw [← map_mul,← map_mul,h.1]
  · rw [← map_mul,← map_mul,h.1,map_mul U t,e,map_mul]

omit [Nonempty D] in
theorem exchangePair.exchange_image (he : exchangePair s t) (hl : Fintype.card I ≤ 5)
    (e : U t = U s) (hg : g*s = t*g) :
    (∀ k, U g*U k = U k*U g) ∧ U (g*g) = 1 := by
  have h₁ (k : H) (hk : k*s = s*k) (hk' : k*t = t*k) :
      U g*U k = U k*U g := by
    have h := he.comm e g
    rcases he.centralizer hl hk hk' with rfl|rfl|rfl|rfl
    · rw [map_one,mul_one,one_mul]
    · exact h.symm
    · rw [e,h]
    · rw [map_mul,e,← map_mul,swap_square he.1,map_one,mul_one,one_mul]
  constructor
  · intro k
    rcases he.2.2.2.2 k with h|h
    · exact h₁ k h.1 h.2
    have ht : g*t = s*g := ((he.2.2.2.2 g).resolve_left
      (fun h => he.2.2.2.1 (mul_right_cancel (h.1.symm.trans hg)))).2
    have hz := h₁ (g*k) (by rw [mul_assoc,h.1,← mul_assoc,ht,mul_assoc])
      (by rw [mul_assoc,h.2,← mul_assoc,hg,mul_assoc])
    rw [map_mul,mul_assoc (U g) (U k)] at hz
    exact mul_left_cancel hz
  · obtain ⟨h,h'⟩ := he.square hg
    have hne : g*s ≠ s*g := fun eq => he.2.2.2.1 (mul_right_cancel (eq.symm.trans hg))
    rcases he.centralizer hl h h' with u|u|u|u
    · rw [u,map_one]
    · exact (hne (by rw [← u,mul_assoc])).elim
    · have hh : g*t = t*g := by rw [← u,mul_assoc]
      exact (hne ((he.2.2.2.2 g).resolve_right
        (fun h => he.2.2.2.1 (mul_right_cancel (h.2.symm.trans hh)))).1).elim
    · rw [u,map_mul,e,← map_mul,swap_square he.1,map_one]

end QuantumImmanantPetz
