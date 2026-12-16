module

public import QuantumImmanantPetz.CharacterConvolution

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The measurement acts on functions of internal basis words. Pulling
a word back by the inverse permutation puts the coefficient χ(g) in
front of the monomial with arrows i ↦ g i. -/

variable {I X D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {H : Subgroup (Perm I)} {U : H →* unitary (Matrix D D ℂ)}

def wordMove (g : Perm I) : Perm (I → X) where
  toFun w i := w (g⁻¹ i)
  invFun w i := w (g i)
  left_inv w := funext fun i => by simp
  right_inv w := funext fun i => by simp

omit [DecidableEq I] [Fintype I] in
theorem word_multiply (g h : Perm I) (w : I → X) :
    wordMove h (wordMove g w) = wordMove (h*g) w := by
  funext i
  change w (g⁻¹ (h⁻¹ i)) = w ((h*g)⁻¹ i)
  rw [mul_inv_rev,Perm.mul_apply]

def sector (U : H →* unitary (Matrix D D ℂ)) (v : (I → X) → ℂ) (w : I → X) :=
  sectorFactor H D * ∑ g : H, character U g * v (wordMove g.val w)

theorem sector_idempotent [Nonempty D] (hu : irreducible U) (v : (I → X) → ℂ) :
    sector U (sector U v) = sector U v := by
  funext w
  let F := fun k : H => v (wordMove k.val w)
  have e (g : H) : character U g * sector U v (wordMove g.val w) =
      sectorFactor H D * (character U g * (∑ h : H, character U h * F (h*g))) := by
    rw [sector,mul_left_comm]
    simp only [F,word_multiply,Subgroup.coe_mul]
  change sectorFactor H D * ∑ g : H, character U g * sector U v (wordMove g.val w) =
    sector U v w
  simp_rw [e]
  rw [← mul_sum]
  exact congrArg (sectorFactor H D * ·) (sector_twice hu F)

variable [Fintype X]

def wordPair (u v : (I → X) → ℂ) := ∑ w, star (u w)*v w

theorem word_transport (u v : (I → X) → ℂ) (g : Perm I) :
    ∑ w, star (u (wordMove g w))*v w = ∑ w, star (u w)*v (wordMove g⁻¹ w) := by
  rw [← Equiv.sum_comp (wordMove g) (fun w => star (u w)*v (wordMove g⁻¹ w))]
  exact sum_congr rfl fun w _ => by
    rw [word_multiply,inv_mul_cancel]
    rfl

theorem sector_pair (U : H →* unitary (Matrix D D ℂ)) (u v : (I → X) → ℂ) :
    wordPair u (sector U v) =
      sectorFactor H D * ∑ g : H, character U g * ∑ w, star (u w)*v (wordMove g.val w) := by
  simp only [wordPair,sector,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem sector_adjoint (U : H →* unitary (Matrix D D ℂ)) (u v : (I → X) → ℂ) :
    wordPair (sector U u) v = wordPair u (sector U v) := by
  have hf : star (sectorFactor H D) = sectorFactor H D := by
    rw [sectorFactor,star_div₀,star_pow,star_natCast,star_natCast]
  rw [sector_pair,wordPair]
  have e (w : I → X) : star (sector U u w)*v w =
      ∑ g : H, sectorFactor H D * (character U g⁻¹ * (star (u (wordMove g.val w))*v w)) := by
    rw [sector,star_mul,hf,star_sum,sum_mul,sum_mul]
    exact sum_congr rfl fun g _ => by rw [star_mul,character_inv]; ring
  simp_rw [e]
  rw [sum_comm,mul_sum,← Equiv.sum_comp (Equiv.inv H) (fun g => sectorFactor H D *
    (character U g * ∑ w, star (u w)*v (wordMove g.val w)))]
  refine sum_congr rfl fun g _ => ?_
  rw [← mul_sum,← mul_sum,word_transport,Equiv.inv_apply,Subgroup.coe_inv]

theorem word_norm (u : (I → X) → ℂ) :
    wordPair u u = ((∑ w, Complex.normSq (u w) : ℝ):ℂ) := by
  simp only [wordPair,Complex.star_def,Complex.normSq_eq_conj_mul_self,Complex.ofReal_sum]

theorem sector_positive [Nonempty D] (hu : irreducible U) (v : (I → X) → ℂ) :
    wordPair v (sector U v) = ((∑ w, Complex.normSq (sector U v w) : ℝ):ℂ) := by
  rw [← word_norm,sector_adjoint,sector_idempotent hu]

end QuantumImmanantPetz
