module

public import QuantumImmanantPetz.DiagonalRows
public import QuantumImmanantPetz.CharacterRows
public import QuantumImmanantPetz.CentralAverage

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! In normalized character coordinates the uniform mass allowance
is the order of the subgroup. -/

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Nonempty D] {H : Subgroup (Perm I)} {a : ℝ}

theorem character_mass (U : H →* unitary (Matrix D D ℂ)) :
    ∑ g, |charReal U g| ≤ (Fintype.card H : ℝ) := by
  have he (g : H) : |charReal U g| ≤ 1 := by
    refine abs_le.mpr ⟨?_,character_le_one U _⟩
    let V : unitary (Matrix D D ℂ) := ⟨-(U g).val,by
      constructor
      · rw [star_neg,neg_mul_neg]
        exact (U g).property.1
      · rw [star_neg,neg_mul_neg]
        exact (U g).property.2⟩
    have h := trace_defect_nonneg V
    rw [trace_defect] at h
    change 0 ≤ 2*((Fintype.card D : ℝ) - (-(U g).val).trace.re) at h
    rw [Matrix.trace_neg,Complex.neg_re] at h
    rw [charReal,character_re,le_div_iff₀ (by positivity : (0:ℝ) < Fintype.card D)]
    linarith
  exact (sum_le_sum (fun g _ => he g)).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul,mul_one])

theorem character_arithmetic (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (U : H →* unitary (Matrix D D ℂ)) :
    characterDecrease a U ↔ (a ≠ 1/2 → ∀ g, (character U g).im = 0) ∧
      overlapRows a (charReal U) (Fintype.card H) := by
  rw [← quantum_arithmetic ha (character_mass U),quantum_rational_iff ha,
    character_halfspaces ha]
  rfl

end QuantumImmanantPetz
