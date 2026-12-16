module

public import QuantumImmanantPetz.SmallCharacters
public import QuantumImmanantPetz.FidelityCriterion

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The full group classification in all three domains. -/

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {H : Subgroup (Perm I)} {a : ℝ}

theorem classical_of_character {U : H →* unitary (Matrix D D ℂ)} (hd : characterDecrease a U) :
    classicalDecreasing a (charReal U) := by
  intro X Y _ _ P T hp ht
  have e := (hd _ _ _ (fun i => diagonalState (P i)) (stochasticKraus T)
    (fun i => diagonal_psd (hp i)) (fun i => diagonal_trace (hp i)) (stochastic_tp ht)).2.2
  rw [diagonal_output hp ht,diagonal_array hp,statistic_re,statistic_re] at e
  exact e

theorem classical_of_fidelity {c : H → ℝ} (hd : fidelityDecreasing c) :
    classicalDecreasing (1/2) c := by
  intro X Y _ _ P T hp ht
  have e := hd _ _ _ (fun i => diagonalState (P i)) (stochasticKraus T)
    (fun i => diagonal_psd (hp i)) (fun i => diagonal_trace (hp i)) (stochastic_tp ht)
  rw [fidelity_diagonal_output hp ht,fidelity_diagonal_array hp] at e
  exact e

theorem decrease_of_signs {U : H →* unitary (Matrix D D ℂ)} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hc : ∀ g, (character U g).im = 0) (hs : ∀ g, g ≠ 1 → charReal U g ≤ 0) :
    characterDecrease a U := by
  intro X Y E _ _ _ _ _ ρ V hr _ hv
  have hr' (M : Matrix I I ℝ) : (statistic (character U) M).im = 0 := by
    simp [statistic_im,hc]
  refine ⟨hr' _,hr' _,coefficient_decrease _ hs
    (fun i j => qOverlap_nonneg (hr i) (hr j) _) (fun i j => quantum_dpi (hr i) (hr j) hv ha) ?_⟩
  intro i
  change qOverlap a (ρ i) (ρ i) = qOverlap a (push V (ρ i)) (push V (ρ i))
  rw [qOverlap_self (hr i),qOverlap_self (push_psd V (hr i)),push_trace hv]

theorem fidelity_of_signs {U : H →* unitary (Matrix D D ℂ)}
    (hs : ∀ g, g ≠ 1 → charReal U g ≤ 0) : fidelityDecreasing (charReal U) := by
  intro X Y E _ _ _ _ _ ρ V hr _ hv
  have he : (statistic (character U) (fidelityArray (outputs V ρ))).re ≤
      (statistic (character U) (fidelityArray ρ)).re := by
    refine coefficient_decrease _ hs (fun i j => traceSize_nonneg (root (ρ i) * root (ρ j)))
      (fun i j => fidelity_dpi (hr i) (hr j) hv) ?_
    intro i
    change fidelity (ρ i) (ρ i) = fidelity (push V (ρ i)) (push V (ρ i))
    rw [fidelity_self (hr i),fidelity_self (push_psd V (hr i)),push_trace hv]
  rw [statistic_re,statistic_re] at he
  exact he

theorem symmetric_group_iff [Nonempty D] {U : (⊤ : Subgroup (Perm I)) →* unitary (Matrix D D ℂ)}
    (hu : irreducible U) (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    (characterDecrease a U ↔ smallTable U) ∧
    (classicalDecreasing a (charReal U) ↔ smallTable U) ∧
    (fidelityDecreasing (charReal U) ↔ smallTable U) := by
  have h (ht : smallTable U) := decrease_of_signs ha (full_reality U) ht.signs
  exact ⟨⟨fun hd => full_table hu ha (classical_of_character hd),h⟩,
    ⟨full_table hu ha,fun ht => classical_of_character (h ht)⟩,
    ⟨fun hd => full_table hu (by norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1)
      (classical_of_fidelity hd),fun ht => fidelity_of_signs ht.signs⟩⟩

end QuantumImmanantPetz
