module

public import QuantumImmanantPetz.Faithful

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder


open scoped Topology

/-! The ordered gap can be perturbed simultaneously in every entry.
The slack is independent of the dimension of the recovery environment. -/

theorem faithful_ordered {a g C : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hg : 1/4 < g) (hc : 0 ≤ C) :
    ∃ (ρ : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) (b δ : ℝ),
      (∀ i, (ρ i).PosSemidef) ∧ (∀ i, (ρ i).trace = 1) ∧ TP forgetFlag ∧ 0 < b ∧ 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ →
      let η := perturbed ρ t
      (∀ i, (η i).PosDef) ∧ (∀ i, (η i).trace = 1) ∧
      (∀ i j, gain a forgetFlag (η i) (η j) ≤ b) ∧
      ∀ (F : Type) [Fintype F] (R : F → Matrix (Fin 4) (Fin 3) ℂ), TP R → ∃ i,
        C * b^g < traceSize (push R (push forgetFlag (η i)) - η i) := by
  obtain ⟨ρ,b,hρ,ht,hv,hb,he,ho⟩ := ordered_obstruction ha hg
    (show 0 ≤ C * (2:ℝ)^g + 1 by positivity)
  have hp : 0 < b^g := Real.rpow_pos_of_pos hb g
  let T := fun t i j => gain a forgetFlag (perturbed ρ t i) (perturbed ρ t j)
  have cont (i j : Fin 2) : Continuous (fun t => T t i j) := by
    simp only [T,perturbed,gain,push_blend]
    exact (blend_overlap_continuous (push_psd forgetFlag (hρ i))
      (push_psd forgetFlag (hρ j)) (push_psd forgetFlag white_pd.posSemidef) ha).sub
        (blend_overlap_continuous (hρ i) (hρ j) white_pd.posSemidef ha)
  have near : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i j, T t i j < 2*b := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    have h : T 0 i j < 2*b := by
      simp only [T,perturbed,blend_zero]
      linarith only [hb,he i j]
    exact (cont i j).continuousAt.eventually (gt_mem_nhds h)
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨ρ,2*b,min 1 (min d (b^g/4)),hρ,ht,hv,by positivity,by positivity,?_⟩
  intro t h₁ h₂
  have hu := lt_min_iff.mp h₂
  have hl := lt_min_iff.mp hu.2
  have hball : t ∈ Metric.ball (0:ℝ) d := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos h₁]
    exact hl.1
  have hpair : ∀ i j, T t i j < 2*b := hd' hball
  refine ⟨fun i => blend_faithful (hρ i) ⟨h₁,hu.1⟩,
    fun i => blend_trace (ht i) white_trace t,fun i j => (hpair i j).le,?_⟩
  intro F _ R hr
  obtain ⟨i,hi⟩ := ho F R hr
  refine ⟨i,?_⟩
  have hm := hi.trans_le (perturbation_error hv hr (hρ i) (ht i)
    white_pd.posSemidef white_trace h₁.le)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hb.le]
  change C * ((2:ℝ)^g * b^g) <
    traceSize (push R (push forgetFlag (blend white (ρ i) t)) - blend white (ρ i) t)
  linarith only [hm,hl.2]

end QuantumImmanantPetz
