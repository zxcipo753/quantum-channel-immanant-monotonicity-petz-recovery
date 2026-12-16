module

public import QuantumImmanantPetz.CharacterSupport

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {G D : Type} [Group G] [Fintype D] [DecidableEq D]
    {U : G →* unitary (Matrix D D ℂ)}

def asRep (U : G →* unitary (Matrix D D ℂ)) : Representation ℂ G (D → ℂ) where
  toFun g := Matrix.toLin' (U g).val
  map_one' := by rw [map_one]; exact Matrix.toLin'_one
  map_mul' g h := by rw [map_mul]; exact Matrix.toLin'_mul _ _

theorem asRep_trace (g : G) : (asRep U).character g = (U g).val.trace :=
  Matrix.trace_toLin'_eq _

variable [Nonempty D]

theorem asRep_simple (h : irreducible U) : Representation.IsIrreducible (asRep U) := by
  have hinj : Function.Injective (Subrepresentation.toSubmodule (ρ := asRep U)) :=
    Subrepresentation.toSubmodule_injective
  refine { exists_pair_ne := ⟨⊥,⊤,?_⟩, eq_bot_or_eq_top := ?_ }
  · intro e
    exact (bot_ne_top : (⊥ : Submodule ℂ (D → ℂ)) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule e)
  · intro W
    exact (h W.toSubmodule (fun g _ hv => W.apply_mem_toSubmodule g hv)).imp
      (fun h' => hinj h') (fun h' => hinj h')

variable [Fintype G]

theorem character_square_norm (h : irreducible U) :
    (∑ g, Complex.normSq (character U g)) * (Fintype.card D : ℝ)^2 = Fintype.card G := by
  let := asRep_simple h
  have hn : (Nat.card G : ℂ) ≠ 0 := by rw [Nat.card_eq_fintype_card]; positivity
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hn
  have e := Representation.char_orthonormal (asRep U) (asRep U)
  rw [ite_eq_left (show Nonempty (Representation.Equiv (asRep U) (asRep U)) from
    ⟨Representation.Equiv.refl _⟩), inv_mul_eq_iff_eq_mul₀ hn, mul_one, Nat.card_eq_fintype_card] at e
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_natCast, sum_mul, ← e]
  refine sum_congr rfl fun g _ => ?_
  rw [asRep_trace,asRep_trace,map_inv]
  change _ = (U g).val.trace * (U g).valᴴ.trace
  rw [← Complex.mul_conj,Matrix.trace_conjTranspose,Complex.star_def,character,map_div₀,
    map_natCast]
  have hd : (Fintype.card D : ℂ) ≠ 0 := by positivity
  field_simp

theorem character_bilinear (h : irreducible U) (hn : ¬∀ g, (character U g).im = 0) :
    ∑ g, character U g * character U g = 0 := by
  obtain ⟨z,hz⟩ := scalar_commutant h (central_commutes U (character U) (character_cycle U))
  have e (k : G) : ∑ g, character U g * character U (g*k) = z * character U k := by
    have p := congrArg (fun M : Matrix D D ℂ => (M * (U k).val).trace / (Fintype.card D : ℂ)) hz
    rw [Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, smul_eq_mul, div_eq_mul_inv, sum_mul] at p
    simp only [character, map_mul, Submonoid.coe_mul, div_eq_mul_inv]
    simpa only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, character, div_eq_mul_inv,
      mul_assoc] using p
  have hzero : z = 0 := by
    by_contra hz'
    apply hn
    intro k
    have t : z * character U k = z * character U k⁻¹ := by
      rw [← e, ← e, ← (Group.mulRight_bijective k).sum_comp
        (fun g => character U g * character U (g*k⁻¹))]
      exact sum_congr rfl fun g _ => by rw [mul_inv_cancel_right,mul_comm]
    have v := congrArg Complex.im (mul_left_cancel₀ hz' t)
    rw [character_inv,Complex.star_def,Complex.conj_im] at v
    linarith
  simpa only [mul_one,hzero,zero_mul] using e 1

def realMultiplicity (U : G →* unitary (Matrix D D ℂ)) : ℝ :=
  if ∀ g, (character U g).im = 0 then 1 else 2

theorem degree_identity (h : irreducible U) :
    (∑ g, charReal U g ^ 2) * (realMultiplicity U * (Fintype.card D : ℝ)^2) = Fintype.card G := by
  have e : realMultiplicity U * ∑ g, charReal U g ^ 2 = ∑ g, Complex.normSq (character U g) := by
    unfold realMultiplicity charReal
    split
    next hr =>
      rw [one_mul]
      exact sum_congr rfl fun g _ => by rw [Complex.normSq_apply, hr, zero_mul, add_zero, pow_two]
    next hr =>
      have he := congrArg Complex.re (character_bilinear h hr)
      rw [Complex.re_sum, Complex.zero_re] at he
      rw [mul_sum, ← add_zero (∑ g, Complex.normSq (character U g)), ← he, ← sum_add_distrib]
      exact sum_congr rfl fun g _ => by rw [Complex.normSq_apply, Complex.mul_re]; ring
  rw [← mul_assoc, mul_comm _ (realMultiplicity U), e, character_square_norm h]

end QuantumImmanantPetz
