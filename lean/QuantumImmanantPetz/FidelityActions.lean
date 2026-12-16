module

public import QuantumImmanantPetz.Fidelity

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
variable {H : Subgroup (Perm I)}

def fidelityIncreasing (U : H →* unitary (Matrix D D ℂ)) : Prop :=
  ∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → TP V →
    let z := statistic (character U) (fidelityArray ρ)
    let z' := statistic (character U) (fidelityArray (outputs V ρ))
    z.im = 0 ∧ z'.im = 0 ∧ z.re ≤ z'.re

theorem fidelity_increase_iff [Nonempty D]
    (U : H →* unitary (Matrix D D ℂ)) (hir : irreducible U) :
    fidelityIncreasing U ↔ ∀ g : H, U g = 1 := by
  constructor
  · intro h
    by_contra hn
    let P : Matrix I I ℝ := Matrix.of atom
    let T : Matrix I Unit ℝ := Matrix.of fun _ _ => 1
    have hp : Stoch P := fun i => atom_law i
    have ht : Stoch T := fun _ => ⟨fun _ => zero_le_one, by simp [T]⟩
    have e : overlaps (1/2) P = Matrix.of atom :=
      Matrix.ext fun i j => atom_overlap (by norm_num) (by norm_num) i j
    have e' : overlaps (1/2) (P*T) = Matrix.of fun _ _ => 1 := by
      have he (i : I) : (P*T) i = fun _ => 1 := by
        funext y
        simp only [Matrix.mul_apply, T, Matrix.of_apply, mul_one]
        exact (hp i).2
      apply Matrix.ext
      intro i j
      change overlap (1/2) ((P*T) i) ((P*T) j) = 1
      rw [show (P*T) j = (P*T) i from (he j).trans (he i).symm]
      exact overlap_self (1/2) (stoch_mul hp ht i)
    have hh := (h _ _ _ (fun i => diagonalState (P i)) (stochasticKraus T)
      (fun i => diagonal_psd (hp i)) (fun i => diagonal_trace (hp i)) (stochastic_tp ht)).2.2
    rw [fidelity_diagonal_output hp ht, fidelity_diagonal_array hp, e, e', statistic_atom,
      statistic_ones U hir hn, Complex.one_re, Complex.zero_re] at hh
    exact one_pos.not_ge hh
  · intro hu X Y E _ _ _ _ _ ρ V hr _ hv
    dsimp only
    rw [trivial_statistic hu, trivial_statistic hu, Complex.ofReal_re, Complex.ofReal_re]
    exact ⟨rfl, rfl, subper_mono H (fun i j => traceSize_nonneg (root (ρ i)*root (ρ j)))
      (fun i j => fidelity_dpi (hr i) (hr j) hv)⟩

variable {O : Type} [Fintype O] [DecidableEq O] {l : I → O}

def fidelityAntitone (c : H → ℂ) : Prop :=
  ∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) →
    (∀ i, (ρ i).trace = 1) → TP V →
    (statistic c (fidelityArray (outputs V ρ))).re ≤ (statistic c (fidelityArray ρ)).re

theorem fidelity_corners (hc : ∀ g h : H, g*h = h*g)
    (hl : ∀ i j, l i = l j ↔ ∃ g : H, g.val i = j) (hs : ∀ k, (fiber l k).card ≤ 3) (c : H → ℂ) :
    fidelityAntitone c ↔ ∀ x y : O → ℝ, (∀ k, x k = 0 ∨ x k = 1) → (∀ k, y k = 0 ∨ y k = 1) →
      (∀ k, x k ≤ y k) → orbitPoly l (fun g => (c g).re) y ≤ orbitPoly l (fun g => (c g).re) x := by
  constructor
  · intro h x y hx hy hxy
    obtain ⟨T,ht,he⟩ := lump_channel hy hxy l
    have hp : Stoch (cornerRows l x) := fun _ => atom_law _
    have e := h _ _ _ (fun i => diagonalState (cornerRows l x i)) (stochasticKraus T)
      (fun i => diagonal_psd (hp i)) (fun i => diagonal_trace (hp i)) (stochastic_tp ht)
    rw [fidelity_diagonal_output hp ht, fidelity_diagonal_array hp, he, corner_eval hl c hy, corner_eval hl c hx] at e
    exact e
  · intro h X Y E _ _ _ _ _ ρ V hr ht hv
    have ho (i : I) := push_psd V (hr i)
    have ht' (i : I) : (push V (ρ i)).trace = 1 := (push_trace hv _).trans (ht i)
    have da (i : I) : fidelity (ρ i) (ρ i) = 1 := by
      rw [fidelity_self (hr i), ht, Complex.one_re]
    have db (i : I) : fidelity (push V (ρ i)) (push V (ρ i)) = 1 := by
      rw [fidelity_self (ho i), ht', Complex.one_re]
    obtain ⟨x,y,hx,hy,hxy,ex,ey⟩ := orbit_factor hc hl hs (A := fidelityArray ρ)
      (B := fidelityArray (outputs V ρ)) (fun i j => fidelity_symm (hr i) (hr j))
      (fun i j => fidelity_symm (ho i) (ho j)) da db
      (fun i j => traceSize_nonneg (root (ρ i)*root (ρ j)))
      (fun i j => fidelity_dpi (hr i) (hr j) hv)
      (fun i j => fidelity_le_one (ho i) (ho j) (ht' i) (ht' j))
    rw [statistic_re,statistic_re]
    simp_rw [ex,ey]
    exact corner_antitone (orbitPoly_linear l (fun g => (c g).re)) h hx hy hxy

end QuantumImmanantPetz
