module

public import QuantumImmanantPetz.InverseEnvelope

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Differentiate the Mellin integral in a neighborhood of the
diagonal experiment. The varying direction is bounded by a finite
majorant independent of the Mellin coordinates. -/

open MeasureTheory Filter Topology

variable {I : Type} [Fintype I] [DecidableEq I] {u : Matrix I I ℂ} {M : Matrix I I ℝ}
    {s z : I → ℝ}

def slopeBound (u : Matrix I I ℂ) (A V : Matrix I I ℝ) :=
  ∑ g : (⊤ : Subgroup (Perm I)), |probeWeights true 1 (-1) u g| *
    |∑ i, (∏ k ∈ univ.erase i, A k (g.val k)) * V i (g.val i)|

def inverseSlope (s : I → ℝ) (u : Matrix I I ℂ) (A V : Matrix I I ℝ) (z : I → ℝ) :=
  -(freeWeight s z * direction (inverseCoeff u z) A V) / unitDet u A z ^ 2

theorem slope_continuous (u : Matrix I I ℂ) (V : Matrix I I ℝ) :
    Continuous (fun A => slopeBound u A V) := by
  apply continuous_finsetSum
  intro g _
  apply continuous_const.mul
  apply Continuous.abs
  apply continuous_finsetSum
  intro i _
  exact (continuous_finsetProd _ fun k _ => continuous_apply_apply k (g.val k)).mul continuous_const

theorem slope_bound (u : Matrix I I ℂ) (A V : Matrix I I ℝ) (hz : z ∈ orthant I) :
    |direction (inverseCoeff u z) A V| ≤ slopeBound u A V := by
  rw [direction_expand]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (inverseCoeff_bound hz _ _) (abs_nonneg _)

theorem inverseSlope_measurable (s : I → ℝ) (u : Matrix I I ℂ) (A V : Matrix I I ℝ) :
    Measurable (inverseSlope s u A V) := by
  have h : Measurable (fun z => direction (inverseCoeff u z) A V) := by
    simp_rw [direction_expand]
    exact Finset.measurable_fun_sum (f := fun g z => inverseCoeff u z g *
      ∑ i, (∏ k ∈ univ.erase i, A k (g.val k)) * V i (g.val i))
      univ fun g _ => (inverseCoeff_measurable u g).mul_const _
  exact ((freeWeight_measurable s).mul h).neg.div ((unitDet_measurable u A).pow_const (2:ℕ))

theorem slope_dominated (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) 1)
    (h : M ∈ safeDomain u) {V : Matrix I I ℝ} {L : ℝ} (hl : slopeBound u M V < L)
    (hz : z ∈ orthant I) :
    ‖inverseSlope s u M V z‖ ≤ freeWeight s z * (4*L) := by
  have he := (slope_bound u M V hz).trans hl.le
  have hL := (abs_nonneg _).trans he
  have hh := (freeWeight_pos (fun i => (hs i).1) hz).le
  have hd := unitDet_lower h hz
  have hd' : 0 < unitDet u M z ^ 2 := sq_pos_of_pos (by linarith)
  have hd'' : 1 ≤ 4 * unitDet u M z ^ 2 := by nlinarith
  rw [Real.norm_eq_abs,inverseSlope,abs_div,abs_of_pos hd',abs_neg,abs_mul,abs_of_nonneg hh,
    div_le_iff₀ hd']
  linarith only [mul_le_mul_of_nonneg_left he hh,
    mul_le_mul_of_nonneg_left hd'' (mul_nonneg hh hL)]

theorem scaled_derivative (s : I → ℝ) (M N : Matrix I I ℝ)
    (hz : z ∈ orthant I) {t : ℝ} (h : segmentArray M N t ∈ safeDomain u) :
    HasDerivAt (fun r => scaledMoment s u (segmentArray M N r) z)
      (inverseSlope s u (segmentArray M N t) (N-M) z) t := by
  have he := unitDet_lower h hz
  have hn : unitDet u (segmentArray M N t) z ≠ 0 := by linarith
  have hd := (hasDerivAt_const t (freeWeight s z)).fun_div
    (polynomial_derivative (inverseCoeff u z) M N t) hn
  rw [zero_mul,zero_sub] at hd
  exact hd

theorem scaled_differentiate (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) 1)
    (h : M ∈ safeDomain u) (N : Matrix I I ℝ) :
    IntegrableOn (inverseSlope s u M (N-M)) (orthant I) ∧
      HasDerivAt (fun t => ∫ z in orthant I, scaledMoment s u (segmentArray M N t) z)
        (∫ z in orthant I, inverseSlope s u M (N-M) z) 0 := by
  let L := slopeBound u M (N-M)+1
  let U := {t | segmentArray M N t ∈ safeDomain u ∧ slopeBound u (segmentArray M N t) (N-M) < L}
  have hu : U ∈ 𝓝 (0:ℝ) := by
    have h₁ := (safe_open u).preimage (segment_continuous M N)
    have h₂ := isOpen_lt ((slope_continuous u (N-M)).comp (segment_continuous M N))
      (continuous_const (y := L))
    apply (h₁.inter h₂).mem_nhds
    change segmentArray M N 0 ∈ safeDomain u ∧ slopeBound u (segmentArray M N 0) (N-M) < L
    rw [segment_start]
    exact ⟨h,lt_add_of_pos_right _ zero_lt_one⟩
  let F := fun t => scaledMoment s u (segmentArray M N t)
  let G := fun t => inverseSlope s u (segmentArray M N t) (N-M)
  have hF (t : ℝ) : Measurable (F t) :=
    (freeWeight_measurable s).div (unitDet_measurable u _)
  have hI : IntegrableOn (F 0) (orthant I) := by
    unfold F
    rw [segment_start]
    exact scaled_integrable hs h
  have hμ := (orthant_open I).measurableSet
  have hb : IntegrableOn (fun z => freeWeight s z * (4*L)) (orthant I) :=
    (freeWeight_integrable hs).mul_const _
  have e := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (μ := volume.restrict (orthant I)) (bound := fun z => freeWeight s z * (4*L))
    hu (Eventually.of_forall fun t => (hF t).aestronglyMeasurable) hI
    (inverseSlope_measurable _ _ _ _).aestronglyMeasurable
    (ae_restrict_of_forall_mem hμ fun _ hz _ ht => slope_dominated hs ht.1 ht.2 hz) hb
    (ae_restrict_of_forall_mem hμ fun _ hz _ ht => scaled_derivative s M N hz ht.1)
  change Integrable (inverseSlope s u M (N - M)) (volume.restrict (orthant I)) ∧ _
  simpa only [F,G,segment_start] using e

end QuantumImmanantPetz
