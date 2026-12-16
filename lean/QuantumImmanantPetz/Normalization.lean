module

public import QuantumImmanantPetz.BetaRotation
public import QuantumImmanantPetz.IntegralBounds

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder


/-! Reconcile the scalar constant in the resolvent representation
with the convention in the recovery estimates. -/

open MeasureTheory

def paperMellin (a : ℝ) := ∫ t in Set.Ioi (0:ℝ), t ^ (-a) / (1+t)

theorem mellin_inversion {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    mellin a = paperMellin a := by
  rw [mellin,paperMellin,← integral_comp_rpow_Ioi
    (fun t => Real.rpowIntegrand₀₁ a t 1) (show (-1:ℝ) ≠ 0 by norm_num)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hp : 0 < t := ht
  dsimp only
  rw [abs_neg,abs_one,one_mul,smul_eq_mul,Real.rpow_neg_one,
    Real.rpowIntegrand₀₁_eq_pow_div ha (inv_pos.mpr hp).le zero_le_one,mul_one,
    Real.inv_rpow hp.le,Real.rpow_sub_one hp.ne' a,
    Real.rpow_sub_one hp.ne' (-1),Real.rpow_neg_one,Real.rpow_neg hp.le]
  have he : t⁻¹ + 1 = (1+t)/t := by field_simp
  rw [he]
  have hk := Real.rpow_pos_of_pos hp a
  field_simp

theorem mellin_complement {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    paperMellin a = paperMellin (1-a) := by
  rw [← mellin_inversion ha,mellin,paperMellin]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [Real.rpowIntegrand₀₁_eq_pow_div ha (le_of_lt ht) zero_le_one,
    mul_one,neg_sub,add_comm t 1]

theorem recovery_constant {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    0 < paperMellin a ∧ paperMellin (1/2) = Real.pi ∧
    paperMellin a = paperMellin (1-a) ∧
    transferConst a =
      Real.sqrt (paperMellin a * (1/a + 1/(1-a))) / paperMellin (1/2) := by
  refine ⟨(mellin_pos ha).trans_eq (mellin_inversion ha),?_,mellin_complement ha,?_⟩
  · rw [← mellin_inversion (by norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1),mellin_half]
  · rw [transferConst,mellin_inversion ha,
      mellin_inversion (by norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1),add_comm (1/a)]

end QuantumImmanantPetz
