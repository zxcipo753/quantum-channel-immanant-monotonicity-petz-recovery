module

public import QuantumImmanantPetz.TraceFormula

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

def fidelityDecreasing (c : H → ℝ) : Prop :=
  ∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) →
    (∀ i, (ρ i).trace = 1) → TP V →
    polynomial c (fidelityArray (outputs V ρ)) ≤ polynomial c (fidelityArray ρ)

theorem fidelity_derivative_iff (c : H → ℝ) :
    fidelityDecreasing c ↔ ∀ (X : Type) [Fintype X] [DecidableEq X]
      (ρ : I → Matrix X X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) →
      localSigns (1/2) c (fidelityArray ρ) := by
  have ha : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  constructor
  · intro h X _ _ ρ hr hx
    apply signs_of_moves ha
    intro i j _ u hu
    apply derivative_compare
    intro t ht
    let P : Matrix I I ℝ := Matrix.of atom
    let T := pairMove i j u
    let W := stochasticKraus T
    let σ := fun k => diagonalState (P k)
    let μ := fun k => joined (ρ k) (σ k) t
    have hp : Stoch P := fun k => atom_law k
    have hT : Stoch T := move_stoch i j hu
    have hW : TP W := stochastic_tp hT
    have hs (k : I) : (σ k).PosSemidef := diagonal_psd (hp k)
    have hσ (k : I) : (σ k).trace = 1 := diagonal_trace (hp k)
    have eP : fidelityArray σ = Matrix.of atom :=
      (fidelity_diagonal_array hp).trans (Matrix.ext fun k l => atom_overlap ha.1 ha.2 k l)
    have eT : fidelityArray (outputs W σ) = overlaps (1/2) T := by
      have e : P*T = T := by ext k l; simp [P,Matrix.mul_apply,atom]
      exact (fidelity_diagonal_output hp hT).trans (congrArg (overlaps (1/2)) e)
    have eM : outputs (keepLeft X W) μ =
        fun k => joined (ρ k) (outputs W σ k) t := funext fun _ => keepLeft_push _ _ _ _
    have hμ := h _ _ _ μ (keepLeft X W) (fun k => joined_psd (hr k) (hs k) ht)
      (fun k => joined_trace (hx k) (hσ k) t) (keepLeft_tp X hW)
    rw [eM,fidelity_joined_array hr (show ∀ k, (outputs W σ k).PosSemidef from
      fun k => push_psd W (hs k)) ht,eT] at hμ
    unfold μ at hμ
    rwa [fidelity_joined_array hr hs ht,eP] at hμ
  · intro h X Y E _ _ _ _ _ ρ V hr hx hv
    let σ := outputs V ρ
    have hs (i : I) : (σ i).PosSemidef := push_psd V (hr i)
    have hy (i : I) : (σ i).trace = 1 := (push_trace hv _).trans (hx i)
    apply segment_antitone
    intro t ht
    have s := h _ (fun i => joined (ρ i) (σ i) t) (fun i => joined_psd (hr i) (hs i) ht)
      (fun i => joined_trace (hx i) (hy i) t)
    rw [fidelity_joined_array hr hs ht] at s
    refine direction_nonpos ?_ ?_ ?_ s
    · intro i
      change fidelity (σ i) (σ i) - fidelity (ρ i) (ρ i) = 0
      rw [fidelity_self (hs i),fidelity_self (hr i),hy,hx,sub_self]
    · exact fun i j => sub_nonneg.mpr (fidelity_dpi (hr i) (hr j) hv)
    · intro _ i j
      change fidelity (σ i) (σ j) - fidelity (ρ i) (ρ j) = _
      rw [fidelity_symm (hs i) (hs j),fidelity_symm (hr i) (hr j)]
      rfl

end QuantumImmanantPetz
