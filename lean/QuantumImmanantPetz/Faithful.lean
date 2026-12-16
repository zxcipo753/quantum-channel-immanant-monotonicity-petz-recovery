module

public import QuantumImmanantPetz.Perturbation

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The loss estimate is strict with an extra unit in the prefactor.
This buys a single open interval of perturbation parameters that works
against every decoder, without needing compactness of a Kraus model. -/

variable {I : Type} [Fintype I] [DecidableEq I]
    {ρ : I → Matrix (Fin 4) (Fin 4) ℂ} {V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ}
    {a g C : ℝ}

def perturbed (ρ : I → Matrix (Fin 4) (Fin 4) ℂ) (t : ℝ) :=
  fun i => blend white (ρ i) t

def loss (a : ℝ) (V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ)
    (ρ : I → Matrix (Fin 4) (Fin 4) ℂ) :=
  (quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent

theorem loss_continuous (hr : ∀ i, (ρ i).PosSemidef) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ) :
    Continuous (fun t => loss a V (perturbed ρ t)) := by
  have e (t : ℝ) : outputs V (perturbed ρ t) =
      fun i => blend (push V white) (push V (ρ i)) t := funext fun _ => push_blend _ _ _ _
  simp only [loss,e]
  exact (blend_permanent_continuous (fun i => push_psd V (hr i))
    (push_psd V white_pd.posSemidef) ha).sub (blend_permanent_continuous hr white_pd.posSemidef ha)

def obstruction (a g C : ℝ) (V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ)
    (ρ : I → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∀ (F : Type) [Fintype F] (R : F → Matrix (Fin 4) (Fin 3) ℂ), TP R → ∃ i,
    C * (loss a V ρ)^g < traceSize (push R (push V (ρ i)) - ρ i)

theorem obstruction_pos (hr : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1)
    (hv : TP V) (ha : a ∈ Set.Ioo (0:ℝ) 1) (hg : 0 < g)
    (h : obstruction a g C V ρ) : 0 < loss a V ρ := by
  apply (show 0 ≤ loss a V ρ from sub_nonneg.mpr (quantum_permanent hr hv ha)).lt_of_ne
  intro hz
  have he := (sub_eq_zero.mp hz.symm).symm
  obtain ⟨R,hR,e⟩ := (quantum_exact (I := I) id Function.surjective_id 0 hr ht hv ha).mp he
  obtain ⟨i,hi⟩ := h _ R hR
  rw [← hz, Real.zero_rpow hg.ne', mul_zero, e, sub_self] at hi
  exact hi.not_ge (traceSize_le fun U _ => by
    rw [Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re,abs_zero])

def faithfulFamily (I : Type) [Fintype I] [DecidableEq I] (a g C : ℝ) : Prop :=
  ∃ (ρ : I → Matrix (Fin 4) (Fin 4) ℂ) (V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ) (δ : ℝ),
    (∀ i, (ρ i).PosSemidef) ∧ (∀ i, (ρ i).trace = 1) ∧ TP V ∧ 0 < δ ∧
    ∀ t : ℝ, 0 < t → t < δ →
      (∀ i, (perturbed ρ t i).PosDef) ∧ (∀ i, (perturbed ρ t i).trace = 1) ∧
      obstruction a g C V (perturbed ρ t)

theorem faithful_interval (hr : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1)
    (hv : TP V) (ha : a ∈ Set.Ioo (0:ℝ) 1) (hg : 0 < g)
    (h : obstruction a g (C+1) V ρ) : faithfulFamily I a g C := by
  let f := fun t : ℝ => C * loss a V (perturbed ρ t)^g + 4*t
  have hf : Continuous f := (continuous_const.mul
    ((loss_continuous hr ha V).rpow_const (p := g) (fun _ => Or.inr hg.le))).add
      (continuous_const.mul continuous_id)
  have hp := Real.rpow_pos_of_pos (obstruction_pos hr ht hv ha hg h) g
  obtain ⟨δ,hδ,he⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := 0)) _ hp
  refine ⟨ρ,V,min 1 δ,hr,ht,hv,lt_min zero_lt_one hδ,?_⟩
  intro t h₁ h₂
  have hu := lt_min_iff.mp h₂
  refine ⟨fun i => blend_faithful (hr i) ⟨h₁,hu.1⟩, fun i => blend_trace (ht i) white_trace t,?_⟩
  have hm := he (show dist t 0 < δ by rw [Real.dist_eq,sub_zero,abs_of_pos h₁]; exact hu.2)
  have hz : f 0 = C * loss a V ρ ^ g := by
    have h₀ : perturbed ρ 0 = ρ := funext fun _ => blend_zero _ _
    unfold f
    rw [h₀,mul_zero,add_zero]
  rw [Real.dist_eq,hz] at hm
  have hi : f t < (C+1) * loss a V ρ ^ g := by linarith only [(abs_lt.mp hm).2]
  intro F _ R hR
  obtain ⟨i,hi'⟩ := h F R hR
  refine ⟨i,?_⟩
  have hl := (hi.trans hi').trans_le (perturbation_error hv hR (hr i) (ht i)
    white_pd.posSemidef white_trace h₁.le)
  exact lt_of_add_lt_add_right hl

theorem faithful_two (ha : a ∈ Set.Ioo (0:ℝ) 1) (hg : 1/4 < g) (hc : 0 ≤ C) :
    faithfulFamily (Fin 2) a g C := by
  obtain ⟨ρ,V,hr,ht,hv,h⟩ := two_obstruction ha hg (add_nonneg hc zero_le_one)
  exact faithful_interval hr ht hv ha (by linarith : 0 < g) h

theorem faithful_three (ha : a ∈ Set.Ioo (0:ℝ) 1) (hg : 1/5 < g) (hc : 0 ≤ C) :
    faithfulFamily (Fin 3) a g C := by
  obtain ⟨ρ,V,hr,ht,hv,h⟩ := three_obstruction ha hg (add_nonneg hc zero_le_one)
  exact faithful_interval hr ht hv ha (by linarith : 0 < g) h

theorem faithful_many (hi : 4 ≤ Fintype.card I) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hg : 1/8 < g) (hc : 0 ≤ C) : faithfulFamily I a g C := by
  obtain ⟨ρ,V,hr,ht,hv,h⟩ := four_or_more hi ha hg (add_nonneg hc zero_le_one)
  exact faithful_interval hr ht hv ha (by linarith : 0 < g) h

theorem ordered_obstruction (ha : a ∈ Set.Ioo (0:ℝ) 1) (hg : 1/4 < g) (hc : 0 ≤ C) :
    ∃ (η : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) (b : ℝ),
      (∀ i, (η i).PosSemidef) ∧ (∀ i, (η i).trace = 1) ∧ TP forgetFlag ∧ 0 < b ∧
      (∀ i j, gain a forgetFlag (η i) (η j) ≤ b) ∧
      ∀ (F : Type) [Fintype F] (R : F → Matrix (Fin 4) (Fin 3) ℂ), TP R → ∃ i,
        C * b^g < traceSize (push R (push forgetFlag (η i)) - η i) := by
  obtain ⟨r,hr,hu,hsmall⟩ := beat_power (g := g) (d := 4) (k := 1) (C := 256*C)
    (by norm_num; linarith) (by positivity) zero_le_one
  rw [one_mul] at hsmall
  let t := r/16
  let c := Real.sqrt (1-t^2)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/16 := by unfold t; linarith
  have he : c^2+t^2 = 1 := by
    unfold c
    rw [Real.sq_sqrt (by nlinarith only [ht,ht'])]
    ring
  have hp : 1/2 ≤ c := Real.le_sqrt_of_sq_le (by nlinarith only [ht,ht'] : (1/2:ℝ)^2 ≤ 1-t^2)
  obtain ⟨h₁,h₂⟩ := binary_laws he
  refine ⟨binary c t,r^4,h₁,h₂,forgetFlag_tp,by positivity,fun i j => ?_,?_⟩
  · exact ((binary_deficit he ha).2 i j).trans
      (pow_le_pow_left₀ ht.le (by unfold t; linarith) 4)
  · intro F _ R hR
    obtain ⟨i,hi⟩ := binary_error hR he hp ht ht'
    refine ⟨i, lt_of_lt_of_le ?_ hi⟩
    unfold t
    linarith only [hsmall]

end QuantumImmanantPetz
