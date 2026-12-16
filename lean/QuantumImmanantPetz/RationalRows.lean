module

public import QuantumImmanantPetz.GramRows

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {I X : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
    [Fintype X] [DecidableEq X] {a : ℝ} {c : H → ℝ}

theorem gram_rows_iff (M : (I → Matrix X X ℂ) → Matrix I I ℝ)
    (hm : Continuous (fun W : I → Matrix X X ℂ => M (fun i => rowState (W i)))) :
    (∀ ρ : I → Matrix X X ℂ, (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → localSigns a c (M ρ)) ↔
    ∀ Z : I → X → X → ℚ × ℚ, (∀ i, 1/2 < hs (rationalFactor Z i)) →
      localSigns a c (M (fun i => rowState (rationalFactor Z i))) := by
  constructor
  · exact fun h Z hz => h _ (fun _ => rowState_psd _) (fun i => rowState_trace (hz i))
  · intro h ρ hr ht
    let W := fun i => root (ρ i)
    have hw : W ∈ largeFactors I X := Set.mem_iInter.mpr fun i =>
      (normalized_root (hr i) (ht i)).1
    have e : (fun i => rowState (W i)) = ρ :=
      funext fun i => (normalized_root (hr i) (ht i)).2
    have s := dense_signs factors_dense large_open hm (a := a) (c := c)
      (fun z hz => h z (Set.mem_iInter.mp hz)) W hw
    rwa [e] at s

theorem quantum_rational_iff (ha : a ∈ Set.Ioo (0:ℝ) 1) (c : H → ℝ) :
    quantumDecreasing a c ↔
    ∀ (X : Type) [Fintype X] [DecidableEq X] (Z : I → X → X → ℚ × ℚ),
      (∀ i, 1/2 < hs (rationalFactor Z i)) →
      localSigns a c (quantumArray a (fun i => rowState (rationalFactor Z i))) := by
  rw [quantum_derivative_iff ha]
  exact ⟨fun h X _ _ => (gram_rows_iff (a := a) (c := c) (quantumArray a)
    (gram_overlap_continuous ha)).mp (h X),fun h X _ _ =>
    (gram_rows_iff (a := a) (c := c) (quantumArray a) (gram_overlap_continuous ha)).mpr (h X)⟩

theorem fidelity_rational_iff (c : H → ℝ) :
    fidelityDecreasing c ↔
    ∀ (X : Type) [Fintype X] [DecidableEq X] (Z : I → X → X → ℚ × ℚ),
      (∀ i, 1/2 < hs (rationalFactor Z i)) →
      localSigns (1/2) c (fidelityArray (fun i => rowState (rationalFactor Z i))) := by
  rw [fidelity_derivative_iff]
  exact ⟨fun h X _ _ => (gram_rows_iff (a := 1/2) (c := c) fidelityArray
    gram_fidelity_continuous).mp (h X),fun h X _ _ =>
    (gram_rows_iff (a := 1/2) (c := c) fidelityArray gram_fidelity_continuous).mpr (h X)⟩

end QuantumImmanantPetz
