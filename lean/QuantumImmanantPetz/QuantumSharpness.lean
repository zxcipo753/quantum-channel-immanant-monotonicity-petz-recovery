module

public import QuantumImmanantPetz.Contrast

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]

theorem tilt_deficit (s : I → Fin 4) {a c t : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (h : c^2+t^2 = 1) :
    let ρ := fun i => tiltStates c t (s i)
    (quantumArray a (outputs forgetFlag ρ)).permanent - (quantumArray a ρ).permanent ≤
      (Fintype.card I).factorial * t^8 := by
  intro ρ
  have hp (i : I) : (ρ i).PosSemidef := ray_psd _
  have ho (i : I) := push_psd forgetFlag (hp i)
  have ht (i : I) : (push forgetFlag (ρ i)).trace = 1 :=
    (push_trace forgetFlag_tp _).trans (ray_trace (tiltIn_unit h (s i)))
  have h₁ := (tilt_arrays ha h).1
  have h₂ := (tilt_arrays ha h).2
  rw [show t^8 = (t^4)^2 by ring]
  refine block_permanent_bound (fun i => flagIndex (s i)) (by positivity)
    (fun i j => qOverlap_nonneg (hp i) (hp j) a)
    (fun i j => qOverlap_nonneg (ho i) (ho j) a)
    (fun i j => qOverlap_le_one (ho i) (ho j) (ht i) (ht j) ha) ?_ ?_
  · intro i j e
    change quantumArray a (tiltStates c t) (s i) (s j) =
      quantumArray a (outputs forgetFlag (tiltStates c t)) (s i) (s j)
    rw [h₁,h₂]
    exact (flag_entry _ _).1 e
  · intro i j e
    change quantumArray a (outputs forgetFlag (tiltStates c t)) (s i) (s j) ≤ _
    rw [h₂]
    exact ((flag_entry _ _).2 e).le

theorem four_or_more (hi : 4 ≤ Fintype.card I) {a g C : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hg : 1/8 < g) (hc : 0 ≤ C) :
    ∃ (ρ : I → Matrix (Fin 4) (Fin 4) ℂ) (V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ),
      (∀ i, (ρ i).PosSemidef) ∧ (∀ i, (ρ i).trace = 1) ∧ TP V ∧
      ∀ (F : Type) [Fintype F] (R : F → Matrix (Fin 4) (Fin 3) ℂ), TP R → ∃ i,
        C * ((quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent)^g <
          traceSize (push R (push V (ρ i)) - ρ i) := by
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 4) ≤ Fintype.card I by simpa only [Fintype.card_fin] using hi)
  let s := Function.invFun b
  have hs : Function.Surjective s := Function.invFun_surjective b.injective
  let K := ((Fintype.card I).factorial : ℝ)
  obtain ⟨r,hr,hr',hsmall⟩ := beat_power (d := 8) (g := g) (k := K) (C := 8*C)
    (by norm_num; linarith) (by positivity) (by unfold K; positivity)
  let t := r/2
  let c := Real.sqrt (1-t^2)
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 1/2 := by unfold t; linarith
  have hc' : 1/2 ≤ c := (Real.le_sqrt_of_sq_le (by nlinarith only [ht,hu] : (1/2:ℝ)^2 ≤ 1-t^2))
  have he : c^2+t^2 = 1 := by
    unfold c
    rw [Real.sq_sqrt (by nlinarith only [ht,hu])]
    ring
  let ρ := fun i => tiltStates c t (s i)
  have hp (i : I) : (ρ i).PosSemidef := ray_psd _
  have hm := quantum_permanent hp forgetFlag_tp ha
  have hl : (quantumArray a (outputs forgetFlag ρ)).permanent - (quantumArray a ρ).permanent ≤
      K*r^8 := (tilt_deficit s ha he).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ht.le (by unfold t; linarith) 8) (by positivity))
  have hx := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (sub_nonneg.mpr hm) hl (show 0 ≤ g by linarith)) hc
  refine ⟨ρ,forgetFlag,hp,fun i => ray_trace (tiltIn_unit he (s i)),forgetFlag_tp,?_⟩
  intro F _ R hR
  obtain ⟨j,hj⟩ := tilt_obstruction (by linarith : 0 ≤ c) ht.le hR
  obtain ⟨i,hi'⟩ := hs j
  refine ⟨i, hx.trans_lt ?_⟩
  unfold ρ
  rw [hi']
  apply lt_of_lt_of_le _ hj
  have hct := mul_le_mul_of_nonneg_right hc' ht.le
  unfold t at hct ⊢
  linarith only [hct,hsmall]

end QuantumImmanantPetz
