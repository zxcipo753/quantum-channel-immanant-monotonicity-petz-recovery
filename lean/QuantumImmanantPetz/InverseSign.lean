module

public import QuantumImmanantPetz.InverseDerivative

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

open MeasureTheory Filter Topology

variable {I : Type} [Fintype I] [DecidableEq I] {u : Matrix I I ℂ} {s : I → ℝ}
    {M A B : Matrix I I ℝ}

theorem scaled_order (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) 1)
    (ha : A ∈ safeDomain u) (hb : B ∈ safeDomain u) (da : ∀ i, A i i = 1)
    (db : ∀ i, B i i = 1) (h : inverseMoment s u A ≤ inverseMoment s u B) :
    (∫ z in orthant I, scaledMoment s u A z) ≤ ∫ z in orthant I, scaledMoment s u B z := by
  have hn : 0 ≤ᵐ[volume.restrict (orthant I)] scaledMoment s u B := by
    apply ae_restrict_of_forall_mem (orthant_open I).measurableSet
    intro z hz
    exact div_nonneg (freeWeight_pos (fun i => (hs i).1) hz).le
      ((by norm_num : (0:ℝ) ≤ 1/2).trans (unitDet_lower hb hz).le)
  rwa [scaled_identity hs ha da,scaled_identity hs hb db,
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hn)] at h

theorem inverse_direction_pos (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) 1)
    (hm : M ∈ safeDomain u)
    (h : ∀ z ∈ orthant I, 0 < direction (inverseCoeff u z) M (B-A)) :
    0 < (∫ z in orthant I, inverseSlope s u M (A-M) z) -
      ∫ z in orthant I, inverseSlope s u M (B-M) z := by
  let F := fun z => inverseSlope s u M (A-M) z - inverseSlope s u M (B-M) z
  have hk (z : I → ℝ) (hz : z ∈ orthant I) : 0 < F z := by
    have he : direction (inverseCoeff u z) M (B-A) =
        direction (inverseCoeff u z) M (B-M) - direction (inverseCoeff u z) M (A-M) := by
      simp only [direction,← sum_sub_distrib,← mul_sub,Matrix.sub_apply,sub_sub_sub_cancel_right]
    have hd := unitDet_lower hm hz
    have he' := h z hz
    rw [he] at he'
    have hh := mul_pos (freeWeight_pos (fun i => (hs i).1) hz) he'
    unfold F inverseSlope
    rw [← sub_div]
    exact div_pos (by linarith only [hh]) (sq_pos_of_pos (by linarith))
  have ha := (scaled_differentiate hs hm A).1
  have hb := (scaled_differentiate hs hm B).1
  rw [← integral_sub ha hb]
  have hn : 0 ≤ᵐ[volume.restrict (orthant I)] F :=
    ae_restrict_of_forall_mem (orthant_open I).measurableSet fun z hz => (hk z hz).le
  apply (integral_pos_iff_support_of_nonneg_ae hn (ha.sub hb)).mpr
  have he : orthant I ⊆ Function.support F := fun z hz => (hk z hz).ne'
  have hp : 0 < volume (orthant I) :=
    IsOpen.measure_pos volume (orthant_open I) ⟨fun _ => 1,fun _ => zero_lt_one⟩
  rw [Measure.restrict_apply' (orthant_open I).measurableSet]
  exact hp.trans_le (measure_mono (Set.subset_inter he (Set.Subset.refl _)))

theorem exclude_inverse_direction (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) 1)
    (hm : M ∈ safeDomain u)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ),
      (∫ z in orthant I, scaledMoment s u (segmentArray M A t) z) ≤
      ∫ z in orthant I, scaledMoment s u (segmentArray M B t) z) :
    ¬ ∀ z ∈ orthant I, 0 < direction (inverseCoeff u z) M (B-A) := by
  intro he
  have hd := (scaled_differentiate hs hm A).2.sub (scaled_differentiate hs hm B).2
  apply (inverse_direction_pos hs hm he).not_ge
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,h] with t ht h'
  simp only [Pi.sub_apply,zero_add,segment_start,sub_self,sub_zero,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ht)) (sub_nonpos.mpr h')

def universalInverse (s : I → ℝ) (u : Matrix I I ℂ) :=
  universalObservation u (fun A B => inverseMoment s u A ≤ inverseMoment s u B)

theorem inverse_pair_exclusion (hu : u.IsHermitian) (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) 1)
    (h : universalInverse s u) {X : Type} [Fintype X] [DecidableEq X] {P : Matrix I X ℝ}
    (hp : Stoch P) (hm : overlaps (1/2) P ∈ safeDomain u) (i j : I) :
    ¬ ∀ z ∈ orthant I, 0 < direction (inverseCoeff u z) (overlaps (1/2) P)
      (overlaps (1/2) (pairMove i j 1) - Matrix.of atom) := by
  have hv := move_stoch i j (Set.right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
  have h₀ : Stoch (Matrix.of (atom (I := I))) := fun k => atom_law k
  have e₀ : overlaps (1/2) (Matrix.of (atom (I := I))) = Matrix.of atom :=
    Matrix.ext fun k l => atom_overlap (by norm_num : (0:ℝ) < 1/2) (by norm_num) k l
  apply exclude_inverse_direction hs hm
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
    segment_event (safe_open u) hm (Matrix.of atom),
    segment_event (safe_open u) hm (overlaps (1/2) (pairMove i j 1))] with t ht h₁ h₂
  obtain ⟨R,hR,e⟩ := split_move P hv t
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have hp' := split_stoch hp h₀ ht'
  have ea := (split_overlaps hp h₀ ht' (1/2)).trans (congrArg (fun N =>
    segmentArray (overlaps (1/2) P) N t) e₀)
  have eb := (congrArg (overlaps (1/2)) e).trans (split_overlaps hp hv ht' (1/2))
  rw [← ea] at h₁ ⊢
  rw [← eb] at h₂ ⊢
  apply scaled_order hs h₁ h₂ (half_overlap_diag hp') (half_overlap_diag (stoch_mul hp' hR))
  unfold universalInverse at h
  exact observe_diagonal h hp' hR
    (dominant_posDef hu (half_overlap_symm _) h₁.1).posSemidef
    (dominant_posDef hu (half_overlap_symm _) h₂.1).posSemidef

end QuantumImmanantPetz
