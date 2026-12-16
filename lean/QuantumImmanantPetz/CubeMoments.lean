module

public import QuantumImmanantPetz.CubeSeparation

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The normalized Lebesgue functional used in the weight test is
the monomial functional with rational entries specified in the paper. -/

open MeasureTheory

def cubeMoment (n : ℕ) : ℝ := if Even n then 1/((n:ℝ)+1) else 0

theorem interval_moment (n : ℕ) :
    (∫ x in Set.Icc (-1:ℝ) 1, x^n) / 2 = cubeMoment n := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    integral_pow,one_pow,pow_succ,cubeMoment]
  rcases Nat.even_or_odd n with h|h
  · rw [ite_eq_left h,h.neg_one_pow]
    ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr h),h.neg_one_pow]
    ring

variable {J : Type} [Fintype J]

theorem cube_monomial (n : J → ℕ) :
    (∫ x in rowCube J, ∏ j, (x j)^(n j)) / 2^(Fintype.card J) = ∏ j, cubeMoment (n j) := by
  rw [rowCube,← Set.pi_univ_Icc,volume_pi,Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun j (x : ℝ) => x^(n j))]
  have he : (2:ℝ)^(Fintype.card J) = ∏ _j : J, (2:ℝ) := by rw [prod_const,card_univ]
  rw [he,← prod_div_distrib]
  exact prod_congr rfl fun j _ => interval_moment _

theorem cube_finite_expansion {K : Type} [Fintype K] (c : K → ℝ) (n : K → J → ℕ) :
    (∫ x in rowCube J, ∑ k, c k * ∏ j, (x j)^(n k j)) / 2^(Fintype.card J) =
    ∑ k, c k * ∏ j, cubeMoment (n k j) := by
  have hc (k : K) : Continuous (fun x : J → ℝ => c k * ∏ j, (x j)^(n k j)) :=
    continuous_const.mul (continuous_finsetProd _ fun j _ => (continuous_apply j).pow _)
  rw [integral_finsetSum _ (f := fun k (x : J → ℝ) => c k * ∏ j, (x j)^(n k j))
    (fun k _ => (hc k).continuousOn.integrableOn_compact (cube_compact J)),sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_const_mul,mul_div_assoc,cube_monomial]

end QuantumImmanantPetz
