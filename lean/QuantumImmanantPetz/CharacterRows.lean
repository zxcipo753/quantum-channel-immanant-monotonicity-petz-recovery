module

public import QuantumImmanantPetz.ClassicalRows
public import QuantumImmanantPetz.Reality

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Combine reality and the half-space test. For the directed experiment
the imaginary coefficients are forced to vanish, even on diagonal inputs. -/

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {H : Subgroup (Perm I)} {a : ℝ}

def characterDecrease (a : ℝ) (U : H →* unitary (Matrix D D ℂ)) : Prop :=
  ∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → TP V →
    let z := statistic (character U) (quantumArray a ρ)
    let z' := statistic (character U) (quantumArray a (outputs V ρ))
    z.im = 0 ∧ z'.im = 0 ∧ z'.re ≤ z.re

theorem character_halfspaces (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (U : H →* unitary (Matrix D D ℂ)) :
    characterDecrease a U ↔ (a ≠ 1/2 → ∀ g, (character U g).im = 0) ∧
      ∀ (X : Type) [Fintype X] [DecidableEq X] (Z : I → X → X → ℚ × ℚ),
        (∀ i, 1/2 < hs (rationalFactor Z i)) →
        localSigns a (fun g => (character U g).re)
          (quantumArray a (fun i => rowState (rationalFactor Z i))) := by
  rw [← quantum_rational_iff ha]
  constructor
  · intro h
    constructor
    · intro hn
      apply (quantum_reality ha hn _).mp
      intro X _ _ ρ hr ht
      have hv : TP (fun _ : Unit => (1 : Matrix X X ℂ)) := by simp [TP]
      exact (h X X Unit ρ _ hr ht hv).1
    · intro X Y E _ _ _ _ _ ρ V hr ht hv
      have e := (h X Y E ρ V hr ht hv).2.2
      rw [statistic_re,statistic_re] at e
      exact e
  · rintro ⟨hi,hm⟩ X Y E _ _ _ _ _ ρ V hr ht hv
    have h (J : Type) [Fintype J] [DecidableEq J] (σ : I → Matrix J J ℂ)
        (hp : ∀ i, (σ i).PosSemidef) (hs : ∀ i, (σ i).trace = 1) :
        (statistic (character U) (quantumArray a σ)).im = 0 := by
      by_cases e : a = 1/2
      · rw [e]
        exact symmetric_reality U (midpoint_symmetric σ)
      exact (quantum_reality ha e _).mpr (hi e) _ σ hp hs
    refine ⟨h X ρ hr ht,h Y (outputs V ρ) (fun i => push_psd V (hr i))
      (fun i => (push_trace hv _).trans (ht i)),?_⟩
    rw [statistic_re,statistic_re]
    exact hm X Y E ρ V hr ht hv

theorem single_cycle_necessary (ha : a ∈ Set.Ioo (0:ℝ) 1) {c : H → ℝ}
    (hs : ∀ g, c g⁻¹ = c g) (hm : classicalDecreasing a c)
    (g : H) (hc : g.val.IsCycle) (hn : 3 ≤ g.val.support.card) : c g ≤ 0 := by
  by_cases he : a = 1/2
  · subst a
    exact symmetric_cycle_sign isOpen_univ (Set.mem_univ _) (fun X _ _ P T hp ht _ _ =>
      hm X X P T hp ht) hs g hc hn
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr
    (show g.val.support ≠ ∅ from fun h => hc.ne_one (Perm.support_eq_empty_iff.mp h))
  obtain ⟨P,hp,hg⟩ := realize_graph ha.1 ha.2 (openPath_symm g.val i (g.val i))
  have hi' := Perm.mem_support.mp hi
  have hd (x : I) : overlaps a P x x = 1 := overlap_self _ (hp x)
  have hp' (x y : I) : 0 ≤ overlaps a P x y := overlap_nonneg _ (hp x) (hp y)
  obtain ⟨r,hr,er⟩ := path_derivative c hc hn g.property hi' hd hp' hg
  have e := (classical_derivative_iff ha c).mp hm _ P hp i _ hi'.symm
  rw [ite_eq_right he,er] at e
  exact nonpos_of_mul_nonpos_left e hr

end QuantumImmanantPetz
