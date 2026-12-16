module

public import QuantumImmanantPetz.BinaryRecovery

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Allow an arbitrary observable in place of the identity in the
quadratic test. This gives a contraction on the weighted space with
squared norm tr(√A X √A X*). -/

open MeasureTheory

variable {X Y E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] {A : Matrix X X ℂ} {V : E → Matrix Y X ℂ}

def balance (A U : Matrix X X ℂ) : ℝ := (root A * U * root A * Uᴴ).trace.re

def balanceMinimum (h : A.PosSemidef) (U : Matrix X X ℂ) (t : ℝ) :=
  ∑ i, ∑ j, harmonic (levels h i) (levels h j) t *
    Complex.normSq (((basis h)ᴴ * U * basis h) i j)

def balanceSolution (h : A.PosSemidef) (U : Matrix X X ℂ) (t : ℝ) :=
  basis h * Matrix.of (fun i j => solveEntry (levels h i) (levels h j) t
    (((basis h)ᴴ * U * basis h) i j)) * (basis h)ᴴ

def balanceLayer (h : A.PosSemidef) (U : Matrix X X ℂ) (t : ℝ) :=
  ∑ i, ∑ j, layer (1/2) (levels h i) (levels h j) t *
    Complex.normSq (((basis h)ᴴ * U * basis h) i j)

def balanceCost (A U : Matrix X X ℂ) (t : ℝ) (Z : Matrix X X ℂ) :=
  charge A (U-Z)ᴴ + t * charge A Z

theorem balance_spectral (h : A.PosSemidef) (U : Matrix X X ℂ) :
    balance A U = ∑ i, ∑ j, ker (1/2) (levels h i) (levels h j) *
      Complex.normSq (((basis h)ᴴ * U * basis h) i j) := by
  have e : Real.sqrt = fun x : ℝ => x ^ (1/2:ℝ) := funext Real.sqrt_eq_rpow
  simp only [balance,ker,show (1:ℝ)-1/2 = 1/2 by norm_num,root,e,← spectral_power h]
  exact trace_two_bases _ _ _ _ _

theorem balance_cost_spectral (h : A.PosSemidef) (U : Matrix X X ℂ) (t : ℝ)
    (Z : Matrix X X ℂ) :
    balanceCost A U t Z =
      ∑ i, ∑ j, testValue (levels h i) (levels h j) t
        (((basis h)ᴴ * U * basis h) i j) (((basis h)ᴴ * Z * basis h) i j) := by
  have l := trace_two_bases (basis h) (basis h) (U-Z) (levels h) (fun _ => 1)
  rw [diagonalize,diagonalize_one,Matrix.mul_one,Matrix.mul_sub (basis h)ᴴ,
    Matrix.sub_mul,Matrix.mul_assoc A] at l
  have r := trace_two_bases (basis h) (basis h) Z (fun _ => 1) (levels h)
  rw [diagonalize_one,diagonalize,Matrix.one_mul,Matrix.trace_mul_cycle,
    Matrix.trace_mul_comm] at r
  rw [balanceCost,charge,charge,Matrix.conjTranspose_conjTranspose,l,r]
  simp only [Matrix.sub_apply,mul_one,one_mul,mul_sum,← sum_add_distrib,testValue]

theorem balance_minimum (h : A.PosSemidef) (U : Matrix X X ℂ)
    {t : ℝ} (ht : 0 < t) (Z : Matrix X X ℂ) :
    balanceMinimum h U t ≤ balanceCost A U t Z := by
  rw [balance_cost_spectral h]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [test_excess (level_nonneg h i) (level_nonneg h j) ht]
  exact le_add_of_nonneg_right (mul_nonneg
    (add_nonneg (level_nonneg h i) (mul_nonneg ht.le (level_nonneg h j)))
    (Complex.normSq_nonneg _))

theorem balance_attains (h : A.PosSemidef) (U : Matrix X X ℂ)
    {t : ℝ} (ht : 0 < t) :
    balanceCost A U t (balanceSolution h U t) = balanceMinimum h U t := by
  rw [balance_cost_spectral h,balanceSolution,← Matrix.mul_assoc,← Matrix.mul_assoc,basis_left,
    Matrix.one_mul,Matrix.mul_assoc _ (basis h)ᴴ,basis_left,Matrix.mul_one]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Matrix.of_apply,test_excess (level_nonneg h i) (level_nonneg h j) ht,
    sub_self,Complex.normSq_zero,mul_zero,add_zero]

omit [DecidableEq Y] in
theorem balance_cost_pull (hv : TP V) (h : A.PosSemidef) (U : Matrix Y Y ℂ)
    {t : ℝ} (ht : 0 < t) (Z : Matrix Y Y ℂ) :
    balanceCost A (pull V U) t (pull V Z) ≤ balanceCost (push V A) U t Z := by
  have e := charge_pull hv h (U-Z)ᴴ
  rw [pull_adjoint,pull_sub] at e
  exact add_le_add e (mul_le_mul_of_nonneg_left (charge_pull hv h Z) ht.le)

theorem balance_layer_eq (h : A.PosSemidef) (U : Matrix X X ℂ) {t : ℝ} (ht : 0 < t) :
    balanceLayer h U t = density (1/2) t * balanceMinimum h U t := by
  unfold balanceMinimum balanceLayer
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [layer_eq (by norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1) (level_nonneg h i) (level_nonneg h j) ht,mul_assoc]

theorem balance_integrable (h : A.PosSemidef) (U : Matrix X X ℂ) :
    IntegrableOn (balanceLayer h U) (Set.Ioi 0) := by
  unfold balanceLayer IntegrableOn
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (layer_integrable (by norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1) (level_nonneg h i) (level_nonneg h j)).mul_const _

theorem balance_integral (h : A.PosSemidef) (U : Matrix X X ℂ) :
    (∫ t in Set.Ioi 0, balanceLayer h U t) = balance A U * mellin (1/2) := by
  let f := fun i j t => layer (1/2) (levels h i) (levels h j) t *
    Complex.normSq (((basis h)ᴴ * U * basis h) i j)
  have hi (i j : X) : IntegrableOn (f i j) (Set.Ioi 0) :=
    (layer_integrable (by norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1) (level_nonneg h i) (level_nonneg h j)).mul_const _
  unfold balanceLayer
  rw [integral_finsetSum univ (f := fun i t => ∑ j, f i j t)
    (fun i _ => integrable_finsetSum _ fun j _ => hi i j),balance_spectral h,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum univ (f := f i) (fun j _ => hi i j),sum_mul]
  refine sum_congr rfl fun j _ => ?_
  unfold f
  rw [integral_mul_const,layer_integral (by norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1) (level_nonneg h i) (level_nonneg h j),
    mul_right_comm]

theorem balance_pull (hv : TP V) (h : A.PosSemidef) (U : Matrix Y Y ℂ) :
    balance A (pull V U) ≤ balance (push V A) U := by
  apply le_of_mul_le_mul_right _ (mellin_pos (by norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1))
  rw [← balance_integral h,← balance_integral (push_psd V h)]
  apply setIntegral_mono_on (balance_integrable _ _) (balance_integrable _ _) measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  rw [balance_layer_eq _ _ ht,balance_layer_eq _ _ ht]
  exact mul_le_mul_of_nonneg_left ((balance_minimum h _ ht _).trans
    ((balance_cost_pull hv h U ht _).trans_eq (balance_attains (push_psd V h) U ht)))
    (div_nonneg (Real.rpow_nonneg ht.le _) ht.le)

end QuantumImmanantPetz
