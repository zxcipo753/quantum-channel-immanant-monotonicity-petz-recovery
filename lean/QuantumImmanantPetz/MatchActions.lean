module

public import QuantumImmanantPetz.MatchProduct

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! For actions of exponent two the same matching test classifies
the directed and the two symmetric statistics. -/

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
    {g k m : H}

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {U : H →* unitary (Matrix D D ℂ)} {a : ℝ}

omit [Fintype I] [DecidableEq I] [Nonempty D] in
theorem involution_real (U : H →* unitary (Matrix D D ℂ)) (hg : g*g = 1) :
    (character U g).im = 0 := by
  have e := character_inv U g
  rw [inv_eq_of_mul_eq_one_right hg,Complex.star_def] at e
  have h := congrArg Complex.im e
  rw [Complex.conj_im] at h
  linarith

theorem match_quantum (hu : irreducible U) (hc : ∀ x y : H, x*y = y*x)
    (ht : independentMatches U) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hr : a ≠ 1/2 → ∀ g : H, g*g = 1)
    (hm : ∀ A : Matrix I I ℝ, (a = 1/2 → ∀ i j, A i j = A j i) →
      polynomial (charReal U) A = ∑ g ∈ matchSet H univ, charReal U g * term A g.val) :
    characterDecrease a U := by
  intro X Y E _ _ _ _ _ ρ V hp htr hv
  have h₀ (Z : Type) [Fintype Z] [DecidableEq Z] (σ : I → Matrix Z Z ℂ) :
      (statistic (character U) (quantumArray a σ)).im = 0 ∧
      (statistic (character U) (quantumArray a σ)).re =
      ∑ g ∈ matchSet H univ, charReal U g * term (quantumArray a σ) g.val := by
    constructor
    · by_cases he : a = 1/2
      · rw [he]
        exact symmetric_reality U (midpoint_symmetric σ)
      rw [statistic_im]
      exact sum_eq_zero fun g _ => mul_eq_zero_of_left (involution_real U (hr he g)) _
    · rw [statistic_re]
      exact hm _ (fun e => by rw [e]; exact midpoint_symmetric σ)
  obtain ⟨h₁,e₁⟩ := h₀ X ρ
  obtain ⟨h₂,e₂⟩ := h₀ Y (outputs V ρ)
  refine ⟨h₁,h₂,?_⟩
  rw [e₁,e₂]
  have ho (i : I) := push_psd V (hp i)
  have hn (i : I) : (push V (ρ i)).trace = 1 := (push_trace hv _).trans (htr i)
  have eq (Z : Type) [Fintype Z] [DecidableEq Z] {A : Matrix Z Z ℂ}
      (hp' : A.PosSemidef) (ht' : A.trace = 1) : qOverlap a A A = 1 := by
    rw [qOverlap_self hp',ht',Complex.one_re]
  exact match_monotone hu hc ht (A := quantumArray a ρ) (B := quantumArray a (outputs V ρ))
    (fun i => eq X (hp i) (htr i))
    (fun i => eq Y (ho i) (hn i)) (fun i j => qOverlap_nonneg (hp i) (hp j) a)
    (fun i j => quantum_dpi (hp i) (hp j) hv ha)
    (fun i j => qOverlap_le_one (ho i) (ho j) (hn i) (hn j) ha)

theorem match_fidelity (hu : irreducible U) (hc : ∀ x y : H, x*y = y*x)
    (ht : independentMatches U)
    (hm : ∀ A : Matrix I I ℝ, (∀ i j, A i j = A j i) →
      polynomial (charReal U) A = ∑ g ∈ matchSet H univ, charReal U g * term A g.val) :
    fidelityDecreasing (charReal U) := by
  intro X Y E _ _ _ _ _ ρ V hp htr hv
  have ho (i : I) := push_psd V (hp i)
  have hn (i : I) : (push V (ρ i)).trace = 1 := (push_trace hv _).trans (htr i)
  rw [hm (fidelityArray (outputs V ρ)) (fun i j => fidelity_symm (ho i) (ho j)),
    hm (fidelityArray ρ) (fun i j => fidelity_symm (hp i) (hp j))]
  have eq (Z : Type) [Fintype Z] [DecidableEq Z] {A : Matrix Z Z ℂ}
      (hp' : A.PosSemidef) (ht' : A.trace = 1) : fidelity A A = 1 := by
    rw [fidelity_self hp',ht',Complex.one_re]
  exact match_monotone hu hc ht (A := fidelityArray ρ) (B := fidelityArray (outputs V ρ))
    (fun i => eq X (hp i) (htr i))
    (fun i => eq Y (ho i) (hn i)) (fun i j => traceSize_nonneg (root (ρ i)*root (ρ j)))
    (fun i j => fidelity_dpi (hp i) (hp j) hv)
    (fun i j => fidelity_le_one (ho i) (ho j) (hn i) (hn j))

theorem exponent_two_iff (hu : irreducible U) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (he : ∀ g : H, g*g = 1) :
    (characterDecrease a U ↔ independentMatches U) ∧
    (classicalDecreasing a (charReal U) ↔ independentMatches U) ∧
    (fidelityDecreasing (charReal U) ↔ independentMatches U) := by
  have hc (g k : H) : g*k = k*g := by
    rw [← inv_eq_of_mul_eq_one_right (he (g*k)),mul_inv_rev,
      inv_eq_of_mul_eq_one_right (he g),inv_eq_of_mul_eq_one_right (he k)]
  have hs : matchSet H univ = univ := eq_univ_of_forall fun g =>
    mem_filter.mpr ⟨mem_univ _,he _,subset_univ _⟩
  have h₁ (ht : independentMatches U) : characterDecrease a U :=
    match_quantum hu hc ht ha (fun _ => he) (fun _ _ => by rw [hs]; rfl)
  exact ⟨⟨fun hd => match_necessity hu hc ha (classical_of_character hd),h₁⟩,
    ⟨match_necessity hu hc ha,fun ht => classical_of_character (h₁ ht)⟩,
    ⟨fun hd => match_necessity hu hc (by norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1)
      (classical_of_fidelity hd),fun ht => match_fidelity hu hc ht (fun _ _ => by rw [hs]; rfl)⟩⟩

end QuantumImmanantPetz
