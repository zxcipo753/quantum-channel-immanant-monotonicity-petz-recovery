module

public import QuantumImmanantPetz.Characters

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
variable {H : Subgroup (Perm I)}

def increasing (a : ℝ) (U : H →* unitary (Matrix D D ℂ)) : Prop :=
  ∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → TP V →
    let z := statistic (character U) (quantumArray a ρ)
    let z' := statistic (character U) (quantumArray a (outputs V ρ))
    z.im = 0 ∧ z'.im = 0 ∧ z.re ≤ z'.re

theorem increase_iff [Nonempty D] {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (U : H →* unitary (Matrix D D ℂ)) (hir : irreducible U) :
    increasing a U ↔ ∀ g : H, U g = 1 := by
  constructor
  · intro h
    by_contra hn
    let P : Matrix I I ℝ := Matrix.of atom
    let T : Matrix I Unit ℝ := Matrix.of fun _ _ => 1
    have hp : Stoch P := fun i => atom_law i
    have ht : Stoch T := fun _ => ⟨fun _ => zero_le_one, by simp [T]⟩
    have e : overlaps a P = Matrix.of atom :=
      Matrix.ext fun i j => atom_overlap ha.1 ha.2 i j
    have e' : overlaps a (P*T) = Matrix.of fun _ _ => 1 := by
      have he (i : I) : (P*T) i = fun _ => 1 := by
        funext y
        simp only [Matrix.mul_apply, T, Matrix.of_apply, mul_one]
        exact (hp i).2
      apply Matrix.ext
      intro i j
      change overlap a ((P*T) i) ((P*T) j) = 1
      rw [show (P*T) j = (P*T) i from (he j).trans (he i).symm]
      exact overlap_self a (stoch_mul hp ht i)
    have hh := (h _ _ _ (fun i => diagonalState (P i)) (stochasticKraus T)
      (fun i => diagonal_psd (hp i)) (fun i => diagonal_trace (hp i)) (stochastic_tp ht)).2.2
    rw [diagonal_output hp ht, diagonal_array hp, e, e', statistic_atom,
      statistic_ones U hir hn, Complex.one_re, Complex.zero_re] at hh
    exact one_pos.not_ge hh
  · intro hu X Y E _ _ _ _ _ ρ V hr _ hv
    dsimp only
    rw [trivial_statistic hu, trivial_statistic hu, Complex.ofReal_re, Complex.ofReal_re]
    exact ⟨rfl, rfl, subper_mono H (fun i j => qOverlap_nonneg (hr i) (hr j) a)
      (fun i j => quantum_dpi (hr i) (hr j) hv ha)⟩

omit [Fintype I] [DecidableEq I] in
theorem midpoint_symmetric {X : Type} [Fintype X] [DecidableEq X]
    (ρ : I → Matrix X X ℂ) (i j : I) :
    quantumArray (1/2) ρ i j = quantumArray (1/2) ρ j i := by
  simp only [quantumArray, Matrix.of_apply, qOverlap, show (1:ℝ)-1/2 = 1/2 by norm_num]
  rw [Matrix.trace_mul_comm]

theorem midpoint_decrease {X Y E : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype E] {ρ : I → Matrix X X ℂ} {V : E → Matrix Y X ℂ}
    (U : H →* unitary (Matrix D D ℂ)) (hc : ∀ g : H, g ≠ 1 → (character U g).re ≤ 0)
    (hr : ∀ i, (ρ i).PosSemidef) (hv : TP V) :
    let z := statistic (character U) (quantumArray (1/2) ρ)
    let z' := statistic (character U) (quantumArray (1/2) (outputs V ρ))
    z.im = 0 ∧ z'.im = 0 ∧ z'.re ≤ z.re := by
  refine ⟨symmetric_reality U (midpoint_symmetric ρ),
    symmetric_reality U (midpoint_symmetric (outputs V ρ)), ?_⟩
  refine coefficient_decrease _ hc (fun i j => qOverlap_nonneg (hr i) (hr j) _)
    (fun i j => quantum_dpi (hr i) (hr j) hv (by norm_num)) ?_
  intro i
  change qOverlap _ (ρ i) (ρ i) = qOverlap _ (push V (ρ i)) (push V (ρ i))
  rw [qOverlap_self (hr i), qOverlap_self (push_psd V (hr i)), push_trace hv]

end QuantumImmanantPetz
