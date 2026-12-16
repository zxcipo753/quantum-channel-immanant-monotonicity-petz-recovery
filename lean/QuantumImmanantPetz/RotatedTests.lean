module

public import QuantumImmanantPetz.ModularAction

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

open MeasureTheory
open scoped Real

variable {X Y E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] {A : Matrix X X ℂ} {V : E → Matrix Y X ℂ}

theorem pairing_integral (h : A.PosSemidef) (t : ℝ) (U : Matrix X X ℂ) :
    (∫ v in Set.Ioi 0, phaseFactor t v * (balanceLayer h U v : ℂ)) =
      (rotationCoeff t : ℂ) * pairing A t U U := by
  let F := fun i j v => phaseFactor t v * (layer (1/2) (levels h i) (levels h j) v : ℂ)
  let w := fun i j => (↑(Complex.normSq (((basis h)ᴴ * U * basis h) i j)) : ℂ)
  let f := fun i j v => F i j v * w i j
  have hi (i j : X) : IntegrableOn (f i j) (Set.Ioi 0) :=
    (phaseFactor_int t (layer_integrable (by norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1)
      (level_nonneg h i) (level_nonneg h j))).mul_const _
  have e (v : ℝ) : phaseFactor t v * (balanceLayer h U v : ℂ) = ∑ i, ∑ j, f i j v := by
    simp only [balanceLayer,Complex.ofReal_sum,mul_sum,Complex.ofReal_mul,f,F,w,mul_assoc]
  simp_rw [e]
  rw [integral_finsetSum univ (f := fun i v => ∑ j, f i j v)
    (fun i _ => integrable_finsetSum _ fun j _ => hi i j),pairing_spectral h,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum univ (f := f i) (fun j _ => hi i j),mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold f F
  rw [integral_mul_const,layer_rotation t (level_nonneg h i) (level_nonneg h j),mul_assoc]

theorem balance_layer_pull (hv : TP V) (h : A.PosSemidef) (U : Matrix Y Y ℂ)
    {v : ℝ} (hp : 0 < v) :
    balanceLayer h (pull V U) v ≤ balanceLayer (push_psd V h) U v := by
  rw [balance_layer_eq _ _ hp,balance_layer_eq _ _ hp]
  exact mul_le_mul_of_nonneg_left ((balance_minimum h _ hp _).trans
    ((balance_cost_pull hv h U hp _).trans_eq (balance_attains (push_psd V h) U hp)))
    (div_nonneg (Real.rpow_nonneg hp.le _) hp.le)

def rotationDefect (V : E → Matrix Y X ℂ) (A : Matrix X X ℂ) (t : ℝ) (U Z : Matrix Y Y ℂ) :=
  pairing (push V A) t U Z - pairing A t (pull V U) (pull V Z)

def balanceDefect (V : E → Matrix Y X ℂ) (A : Matrix X X ℂ) (U : Matrix Y Y ℂ) :=
  balance (push V A) U - balance A (pull V U)

theorem rotation_diagonal (hv : TP V) (h : A.PosSemidef) (t : ℝ) (U : Matrix Y Y ℂ) :
    ‖rotationDefect V A t U U‖ ≤ Real.cosh (π*t) * balanceDefect V A U := by
  let f := balanceLayer (push_psd V h) U
  let g := balanceLayer h (pull V U)
  have hf : IntegrableOn f (Set.Ioi 0) := balance_integrable _ _
  have hg : IntegrableOn g (Set.Ioi 0) := balance_integrable _ _
  have z : ‖∫ v in Set.Ioi 0, phaseFactor t v * (f v : ℂ) - phaseFactor t v * (g v : ℂ)‖ ≤
      ∫ v in Set.Ioi 0, f v - g v := by
    apply norm_integral_le_of_norm_le (hf.sub hg)
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro v hp
    rw [← mul_sub,← Complex.ofReal_sub,norm_mul,phaseFactor_norm,one_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (balance_layer_pull hv h U hp))]
    exact le_rfl
  rw [integral_sub (phaseFactor_int t hf) (phaseFactor_int t hg),integral_sub hf hg] at z
  unfold f g at z
  rw [pairing_integral,pairing_integral,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (coeff_pos t),balance_integral,balance_integral,mellin_half,← sub_mul] at z
  change rotationCoeff t * ‖rotationDefect V A t U U‖ ≤ balanceDefect V A U * π at z
  apply le_of_mul_le_mul_left _ (coeff_pos t)
  refine z.trans_eq ?_
  rw [← mul_assoc,rotationCoeff,div_mul_cancel₀ _ (Real.cosh_pos _).ne',mul_comm]

theorem rotation_defect_zero (h : A.PosSemidef) (U : Matrix Y Y ℂ) :
    (rotationDefect V A 0 U U).re = balanceDefect V A U := by
  rw [rotationDefect,Complex.sub_re,pairing_zero (push_psd V h),pairing_zero h]
  rfl

end QuantumImmanantPetz
