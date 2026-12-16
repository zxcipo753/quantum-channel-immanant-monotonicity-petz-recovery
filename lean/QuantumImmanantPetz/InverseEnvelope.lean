module

public import QuantumImmanantPetz.InverseWeights

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

open MeasureTheory
open scoped ENNReal

variable {I : Type} [Fintype I] [DecidableEq I] {u : Matrix I I ℂ} {A : Matrix I I ℝ}
    {s z : I → ℝ}

def freeWeight (s z : I → ℝ) :=
  ∏ i, (z i ^ (s i-1) / Real.Gamma (s i)) / (1+z i)

def scaledMoment (s : I → ℝ) (u : Matrix I I ℂ) (A : Matrix I I ℝ) (z : I → ℝ) :=
  freeWeight s z / unitDet u A z

def deviation (u : Matrix I I ℂ) (A : Matrix I I ℝ) :=
  ∑ g : (⊤ : Subgroup (Perm I)), |probeWeights true 1 (-1) u g| *
    |term A g.val - term (Matrix.of atom) g.val|

def safeDomain (u : Matrix I I ℂ) :=
  dominantRegion 1 1 u ∩ {A : Matrix I I ℝ | deviation u A < 1/2}

theorem safe_open (u : Matrix I I ℂ) : IsOpen (safeDomain u) := by
  refine (dominant_open _ _ _).inter (isOpen_lt ?_ continuous_const)
  exact continuous_finsetSum _ fun g _ => continuous_const.mul
    (((continuous_finsetProd _ fun i _ => continuous_apply_apply i (g.val i)).sub
      continuous_const).abs)

theorem safe_atom (u : Matrix I I ℂ) : Matrix.of atom ∈ safeDomain u := by
  refine ⟨diagonal_dominant zero_lt_one _ _,?_⟩
  change deviation u (Matrix.of atom) < 1/2
  norm_num [deviation]

theorem unitDet_atom (u : Matrix I I ℂ) (z : I → ℝ) :
    unitDet u (Matrix.of atom) z = 1 := by
  rw [unitDet,polynomial,sum_eq_single_of_mem 1 (mem_univ _)]
  · rw [Subgroup.coe_one,term_id (fun i => show (Matrix.of atom) i i = 1 from ite_eq_left rfl),
      inverseCoeff_one,one_mul]
  intro g _ hg
  have he : ∃ i : I, i ≠ g.val i := by
    by_contra! h
    exact hg (Subtype.ext (Equiv.ext fun i => (h i).symm))
  obtain ⟨i,hi⟩ := he
  rw [term,prod_eq_zero (mem_univ i) (show (Matrix.of atom) i (g.val i) = 0 from ite_eq_right hi),
    mul_zero]

theorem unitDet_lower (h : A ∈ safeDomain u) (hz : z ∈ orthant I) :
    1/2 < unitDet u A z := by
  have e : |unitDet u A z - unitDet u (Matrix.of atom) z| ≤ deviation u A := by
    simp only [unitDet,polynomial,← sum_sub_distrib,← mul_sub]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (inverseCoeff_bound hz u g) (abs_nonneg _)
  rw [unitDet_atom] at e
  have he : deviation u A < 1/2 := h.2
  linarith only [he,(abs_le.mp e).1]

omit [DecidableEq I] in
theorem freeWeight_pos (hs : ∀ i, 0 < s i) (hz : z ∈ orthant I) : 0 < freeWeight s z :=
  prod_pos fun i _ => div_pos (div_pos (Real.rpow_pos_of_pos (hz i) _)
    (Real.Gamma_pos_of_pos (hs i))) (add_pos zero_lt_one (hz i))

omit [DecidableEq I] in
theorem freeWeight_integrable (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) 1) :
    IntegrableOn (freeWeight s) (orthant I) := by
  have he : orthant I = Set.univ.pi (fun _ : I => Set.Ioi (0:ℝ)) := by
    ext z
    simp [orthant,Set.mem_pi]
  rw [IntegrableOn,he,volume_pi,Measure.restrict_pi_pi]
  apply Integrable.fintype_prod
    (f := fun i v => (v ^ (s i-1) / Real.Gamma (s i)) / (1+v))
  intro i
  have hl : IntegrableOn (layer (s i) 1 1) (Set.Ioi 0) :=
    layer_integrable (hs i) zero_le_one zero_le_one
  refine (Integrable.div_const hl (Real.Gamma (s i))).congr ?_
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro v hv
  change layer (s i) 1 1 v / _ = _
  rw [layer,one_mul,div_one,Real.rpowIntegrand₀₁_eq_pow_div (hs i) (le_of_lt hv) zero_le_one,
    mul_one,div_right_comm,add_comm]

omit [DecidableEq I] in
theorem freeWeight_measurable (s : I → ℝ) : Measurable (freeWeight s) := by
  unfold freeWeight
  exact Finset.measurable_fun_prod (f := fun i (z : I → ℝ) =>
    (z i ^ (s i-1) / Real.Gamma (s i)) / (1+z i)) univ fun i _ =>
      (((measurable_pi_apply i).pow_const _).div_const _).div (measurable_const.add
        (measurable_pi_apply i))

theorem inverseCoeff_measurable (u : Matrix I I ℂ) (g : (⊤ : Subgroup (Perm I))) :
    Measurable (fun z => inverseCoeff u z g) := by
  unfold inverseCoeff term
  apply Measurable.const_mul
  apply Finset.measurable_fun_prod
  intro i _
  by_cases he : i = g.val i
  · simp only [edgeAttenuation,Matrix.of_apply,ite_eq_left he]
    exact measurable_const
  · simp only [edgeAttenuation,Matrix.of_apply,ite_eq_right he,attenuation]
    fun_prop

theorem unitDet_measurable (u : Matrix I I ℂ) (A : Matrix I I ℝ) :
    Measurable (unitDet u A) :=
  Finset.measurable_fun_sum (f := fun g z => inverseCoeff u z g * term A g.val)
    univ fun g _ => (inverseCoeff_measurable u g).mul_const _

theorem scaled_integrable (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) 1) (h : A ∈ safeDomain u) :
    IntegrableOn (scaledMoment s u A) (orthant I) := by
  refine ((freeWeight_integrable hs).const_mul (2:ℝ)).mono'
    ((freeWeight_measurable s).div (unitDet_measurable u A)).aestronglyMeasurable ?_
  apply ae_restrict_of_forall_mem (orthant_open I).measurableSet
  intro z hz
  have hd := unitDet_lower h hz
  have hw := freeWeight_pos (fun i => (hs i).1) hz
  have hp : 0 < unitDet u A z := by linarith
  rw [Real.norm_eq_abs,scaledMoment,abs_of_pos (div_pos hw hp),div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left hd.le hw.le]

theorem scaled_identity (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) 1)
    (h : A ∈ safeDomain u) (hA : ∀ i, A i i = 1) :
    inverseMoment s u A = ENNReal.ofReal (∫ z in orthant I, scaledMoment s u A z) := by
  have hn : 0 ≤ᵐ[volume.restrict (orthant I)] scaledMoment s u A := by
    apply ae_restrict_of_forall_mem (orthant_open I).measurableSet
    intro z hz
    exact div_nonneg (freeWeight_pos (fun i => (hs i).1) hz).le
      ((by norm_num : (0:ℝ) ≤ 1/2).trans (unitDet_lower h hz).le)
  rw [ofReal_integral_eq_lintegral_ofReal (scaled_integrable hs h) hn,inverseMoment]
  apply lintegral_congr_ae
  apply ae_restrict_of_forall_mem (orthant_open I).measurableSet
  intro z hz
  change inverseIntegrand s u A z = ENNReal.ofReal (scaledMoment s u A z)
  rw [inverseIntegrand]
  apply congrArg ENNReal.ofReal
  rw [unitDet_scale u hz hA,scaledMoment,freeWeight,prod_div_distrib,inverseWeight]
  simp only [div_eq_mul_inv,mul_inv]
  ring

end QuantumImmanantPetz
