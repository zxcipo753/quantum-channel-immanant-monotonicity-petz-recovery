module

public import QuantumImmanantPetz.SpectralInterior
public import QuantumImmanantPetz.Bounds

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder


/-! A single positive interior point is equivalent to exact recovery.
Use the larger matrix to construct an admissible point in the converse. -/

variable {I X Y E : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] {ρ : I → Matrix X X ℂ}
    {V : E → Matrix Y X ℂ} {a : ℝ}

theorem point_equivalence (x : X) (hr : ∀ i, (ρ i).PosSemidef)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hv : TP V) :
    ((∃ z : I → ℝ, (∀ i, 0 < z i) ∧
      spectralRadius ℂ ((Matrix.diagonal z * quantumArray a ρ).map Complex.ofRealHom) < 1 ∧
      spectralRadius ℂ ((Matrix.diagonal z * quantumArray a (outputs V ρ)).map Complex.ofRealHom) < 1 ∧
      (1 - Matrix.diagonal z * quantumArray a ρ).det⁻¹ =
        (1 - Matrix.diagonal z * quantumArray a (outputs V ρ)).det⁻¹) ↔
      ∃ R : E ⊕ Y → Matrix X Y ℂ, TP R ∧ ∀ i, push R (push V (ρ i)) = ρ i) := by
  have hC (i j : I) : 0 ≤ quantumArray a (outputs V ρ) i j :=
    qOverlap_nonneg (push_psd V (hr i)) (push_psd V (hr j)) a
  have hM (z : I → ℝ) (hz : ∀ i, 0 < z i) (i j : I) :
      0 ≤ (Matrix.diagonal z * quantumArray a (outputs V ρ)) i j := by
    rw [Matrix.diagonal_mul]
    exact mul_nonneg (hz i).le (hC i j)
  constructor
  · rintro ⟨z,hz,_,hs,h⟩
    obtain ⟨v,hi⟩ := vector_of_radius (hM z hz) hs
    exact (determinant_decoder x hr hv ha hz hi).mp h
  · rintro ⟨R,hR,e⟩
    obtain ⟨z,v,hz,hi⟩ := interior_point hC
    have h := radius_of_vector (hM z hz) hi
    refine ⟨z,hz,?_⟩
    rw [quantum_converse hr hv hR e ha]
    exact ⟨h,h,rfl⟩

theorem weighted_cap (x : X) (j : I × Y) (hr : ∀ i, (ρ i).PosSemidef)
    (ht : ∀ i, (ρ i).trace = 1) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    {p : I → ℝ} (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hv : TP V) :
    ∃ R : DecoderSpace I Y E → Matrix X Y ℂ, TP R ∧
      ∑ i, p i * traceSize (push R (push V (ρ i)) - ρ i)^2 ≤
      min 4 (4 * transferConst a * ∑ i, ∑ k ∈ univ.erase i, Real.sqrt (p i * p k) *
        Real.sqrt (min (gain a V (ρ i) (ρ k)) (gain a V (ρ k) (ρ i)))) := by
  obtain ⟨R,hR,he⟩ := weighted_recovery x j hr ht hv ha hp
  refine ⟨R,hR,le_min ?_ he⟩
  calc
    _ ≤ ∑ i, p i * 2^2 := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (traceSize_nonneg _) ?_ _) (hp i).le
      exact state_cap (push_psd R (push_psd V (hr i)))
        (by rw [push_trace hR,push_trace hv,ht]) (hr i) (ht i)
    _ = 4 := by rw [← sum_mul,hs]; norm_num

end QuantumImmanantPetz
