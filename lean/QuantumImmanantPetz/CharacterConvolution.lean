module

public import QuantumImmanantPetz.ExceptionalCriterion

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {G D : Type} [Group G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]
    {U : G →* unitary (Matrix D D ℂ)}

def sectorFactor (G D : Type) [Fintype G] [Fintype D] : ℂ :=
  (Fintype.card D : ℂ)^2 / (Fintype.card G : ℂ)

theorem sector_mass (hu : irreducible U) :
    sectorFactor G D * (∑ g : G, character U g⁻¹ * character U g) = 1 := by
  have h := congrArg Complex.ofReal (character_square_norm hu)
  rw [Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_natCast] at h
  have he (g : G) : character U g⁻¹*character U g = (Complex.normSq (character U g) : ℂ) := by
    rw [character_inv,Complex.star_def,Complex.normSq_eq_conj_mul_self]
  simp_rw [he]
  rw [sectorFactor,div_mul_eq_mul_div,mul_comm _ (∑ g : G, _),h,div_self (by positivity)]

theorem sector_convolution (hu : irreducible U) (k : G) :
    sectorFactor G D * (∑ g : G, character U g * character U (k*g⁻¹)) = character U k := by
  have hc (g k : G) : character U (g*k)⁻¹ = character U (k*g)⁻¹ := by
    rw [character_inv,character_inv,character_cycle U]
  have he : (∑ g : G, character U g * character U (k*g⁻¹)) =
      ∑ g : G, character U g⁻¹ * character U (g*k) := by
    rw [← Equiv.sum_comp (Equiv.inv G) (fun g => character U g * character U (k*g⁻¹))]
    exact sum_congr rfl fun g _ => by rw [Equiv.inv_apply,inv_inv,character_cycle U k g]
  rw [he,character_translate hu (fun g => character U g⁻¹) hc,← mul_assoc,sector_mass hu,one_mul]

theorem sector_twice (hu : irreducible U) (F : G → ℂ) :
    sectorFactor G D * (∑ g : G, character U g *
      (∑ h : G, character U h * F (h*g))) = ∑ k : G, character U k * F k := by
  have he (g : G) : (∑ h : G, character U h*F (h*g)) =
      ∑ k : G, character U (k*g⁻¹)*F k := by
    rw [← (Group.mulRight_bijective g).sum_comp (fun k => character U (k*g⁻¹)*F k)]
    exact sum_congr rfl fun h _ => by rw [mul_inv_cancel_right]
  simp_rw [he,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← sector_convolution hu k,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

end QuantumImmanantPetz
