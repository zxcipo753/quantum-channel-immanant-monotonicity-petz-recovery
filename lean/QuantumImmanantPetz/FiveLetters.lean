module

public import QuantumImmanantPetz.FactorBounds

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Structural classification for at most five letters. The argument
does not require a choice of representatives of the subgroup classes. -/

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {H : Subgroup (Perm I)} {U : H →* unitary (Matrix D D ℂ)} {a : ℝ}

variable [Nonempty D]

theorem five_quantum (hu : irreducible U) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hc : fiveCases U) : quantumDecreasing a (charReal U) := by
  intro X Y E _ _ _ _ _ ρ V hp ht hv
  have ho (i : I) := push_psd V (hp i)
  have hn (i : I) : (push V (ρ i)).trace = 1 := (push_trace hv _).trans (ht i)
  have eq (Z : Type) [Fintype Z] [DecidableEq Z] {A : Matrix Z Z ℂ}
      (hp' : A.PosSemidef) (ht' : A.trace = 1) : qOverlap a A A = 1 := by
    rw [qOverlap_self hp',ht',Complex.one_re]
  exact five_monotone hu hc (M := quantumArray a ρ) (N := quantumArray a (outputs V ρ))
    (fun i => eq X (hp i) (ht i)) (fun i => eq Y (ho i) (hn i))
    (fun i j => qOverlap_nonneg (hp i) (hp j) a)
    (fun i j => quantum_dpi (hp i) (hp j) hv ha)
    (fun i j => qOverlap_le_one (ho i) (ho j) (hn i) (hn j) ha)

theorem five_fidelity (hu : irreducible U) (hc : fiveCases U) :
    fidelityDecreasing (charReal U) := by
  intro X Y E _ _ _ _ _ ρ V hp ht hv
  have ho (i : I) := push_psd V (hp i)
  have hn (i : I) : (push V (ρ i)).trace = 1 := (push_trace hv _).trans (ht i)
  have eq (Z : Type) [Fintype Z] [DecidableEq Z] {A : Matrix Z Z ℂ}
      (hp' : A.PosSemidef) (ht' : A.trace = 1) : fidelity A A = 1 := by
    rw [fidelity_self hp',ht',Complex.one_re]
  exact five_monotone hu hc (M := fidelityArray ρ) (N := fidelityArray (outputs V ρ))
    (fun i => eq X (hp i) (ht i)) (fun i => eq Y (ho i) (hn i))
    (fun i j => traceSize_nonneg (root (ρ i)*root (ρ j)))
    (fun i j => fidelity_dpi (hp i) (hp j) hv)
    (fun i j => fidelity_le_one (ho i) (ho j) (hn i) (hn j))

theorem five_letters_iff (hu : irreducible U) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hl : Fintype.card I ≤ 5) :
    (characterDecrease a U ↔ (a ≠ 1/2 → ∀ g, (character U g).im = 0) ∧ fiveCases U) ∧
    (classicalDecreasing a (charReal U) ↔ fiveCases U) ∧
    (fidelityDecreasing (charReal U) ↔ fiveCases U) := by
  refine ⟨⟨fun h => ⟨((character_halfspaces ha U).mp h).1,
    five_necessary hu ha (classical_of_character h) hl⟩,?_⟩,
    ⟨fun h => five_necessary hu ha h hl,?_⟩,⟨?_,five_fidelity hu⟩⟩
  · rintro ⟨hr,hc⟩
    exact (character_halfspaces ha U).mpr ⟨hr,(quantum_rational_iff ha _).mp (five_quantum hu ha hc)⟩
  · intro hc X Y _ _ P T hp ht
    have ho := stoch_mul hp ht
    exact five_monotone hu hc (M := overlaps a P) (N := overlaps a (P*T))
      (fun i => overlap_self a (hp i)) (fun i => overlap_self a (ho i))
      (fun i j => overlap_nonneg a (hp i) (hp j)) (classical_dpi ha.1 ha.2 hp ht)
      (fun i j => overlap_le_one ha.1.le ha.2.le (ho i) (ho j))
  · intro h
    exact five_necessary hu (by norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1)
      (classical_of_fidelity h) hl

end QuantumImmanantPetz
