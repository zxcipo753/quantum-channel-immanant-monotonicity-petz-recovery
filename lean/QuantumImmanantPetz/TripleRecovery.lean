module

public import QuantumImmanantPetz.FifthRoot

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Simultaneous recovery of three states. The common contraction
comes from one minimax problem. A weighted trace estimate controls
each positive spectral window without a nonsingularity assumption. -/

variable {X Y J E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype J] [DecidableEq J] [Fintype E]
  {V : E → Matrix Y X ℂ} {ρ : Fin 3 → Matrix X X ℂ} {a : ℝ}

theorem triple_linear_loss (hr : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1)
    (hv : TP V) (h : a ∈ Set.Ioo (0:ℝ) 1)
    {W : Fin 3 → Matrix J Y ℂ} (hc : preservesCross V ρ W) :
    ∃ U : Matrix J Y ℂ, shortMap U ∧ ∀ i,
      nuclear (W i*outputs V ρ i-U*outputs V ρ i) ≤
        (2*tripleB (transferConst a))^(8/5:ℝ)*tripleDeficit a V ρ^(1/5:ℝ) := by
  let σ := outputs V ρ
  let d := tripleDeficit a V ρ
  obtain ⟨U,T,L,hu,hT,hl,he,hn⟩ := optimal_tests σ (lifted W σ)
  let H := modulus (totalColumn σ T)
  have hh : H.PosSemidef := modulus_psd _
  have hd : 0 ≤ d := sub_nonneg.mpr (quantum_permanent hr hv h)
  have h₀ := psd_trace_re hl
  have hs : 0 ≤ scaleBudget (transferConst a) d L.trace.re := by
    unfold scaleBudget
    positivity
  have h₁ : L.trace.re ≤ scaleBudget (transferConst a) d L.trace.re / (1-dyadicRatio) := by
    refine dyadic_windows hl hh hs ?_
    intro η hη hη' P hp
    have hx := hp.column hl hh hη.le
    exact (local_window hr ht hv h hT hc hl (H := H) rfl hn hp hη hη').trans
      (scale_decay hη hη' h₀ hd (nuclear_nonneg _) hx)
  have hb := fifth_bound h₀ hd (transferConst_one h) h₁
  rw [he] at hb
  refine ⟨U,hu,fun i => ?_⟩
  exact (single_le_sum (f := fun j => nuclear (lifted W σ j-U*σ j))
    (fun j _ => nuclear_nonneg _) (mem_univ i)).trans hb

theorem three_recovery (x : X) (hr : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1)
    (hv : TP V) (h : a ∈ Set.Ioo (0:ℝ) 1) :
    ∃ R : E ⊕ Y → Matrix X Y ℂ, TP R ∧ ∀ i,
      traceSize (push R (push V (ρ i)) - ρ i) ≤
        4*(2*tripleB (transferConst a))^(8/5:ℝ)*
        ((quantumArray a (outputs V ρ)).permanent-(quantumArray a ρ).permanent)^(1/5:ℝ) := by
  obtain ⟨W,hw,hc,he⟩ := lifted_family hr hv
  obtain ⟨U,hu,hU⟩ := triple_linear_loss hr ht hv h hc
  refine ⟨finishMap x U,finish_tp x hu,fun i => ?_⟩
  rw [mul_assoc 4]
  exact (finish_error x (push_psd V (hr i)) (push_trace hv (ρ i)) hu (hw i) (he i)).trans
    (mul_le_mul_of_nonneg_left (hU i) (by norm_num))

end QuantumImmanantPetz
