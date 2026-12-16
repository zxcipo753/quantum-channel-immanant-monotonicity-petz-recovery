module

public import QuantumImmanantPetz.MatrixApprox

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Entrywise allowances in the arithmetic rows. The estimates also
hold for subnormalized blocks before completion by private labels. -/

variable {X : Type} [Fintype X] [DecidableEq X] {A B : Matrix X X ℂ} {a : ℝ}

theorem approx_controls (ha : a ∈ Set.Ioo (0:ℝ) 1) (hA : A.PosSemidef)
    (ht : A.trace.re ≤ 1) (m : ℕ) :
    let T := cfc (fun x : ℝ => x^a) A
    let P := matrixApprox a m A
    P.PosSemidef ∧ (1-P).PosSemidef ∧ T.PosSemidef ∧ (1-T).PosSemidef ∧
    (T-P).PosSemidef ∧ (T-P).trace.re ≤ Fintype.card X * remainderFactor a m := by
  have he (i : X) := approx_error ha (level_bound hA ht i) m
  have hp (i : X) := powerApprox_nonneg ha (level_bound hA ht i) m
  have hu (i : X) : levels hA i ^ a ≤ 1 :=
    Real.rpow_le_one (level_nonneg hA i) (level_bound hA ht i).2 ha.1.le
  have h (f : X → ℝ) (hf : ∀ i, f i ≤ 1) : (1-spectrumMatrix (basis hA) f).PosSemidef := by
    have h' := spectrum_pos (basis hA) (fun i => 1-f i) (fun i => sub_nonneg.mpr (hf i))
    rwa [← spectrum_diff,diagonalize_one] at h'
  dsimp only
  rw [← spectral_power hA,matrixApprox_spectral hA,spectrum_diff]
  refine ⟨spectrum_pos _ _ hp,h _ (fun i => (sub_nonneg.mp (he i).1).trans (hu i)),
    spectrum_pos _ _ (fun i => Real.rpow_nonneg (level_nonneg hA i) _),h _ hu,
    spectrum_pos _ _ (fun i => (he i).1),?_⟩
  rw [spectrum_total]
  exact (sum_le_sum (fun i _ => (he i).2)).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul])

theorem positive_pair_bound (hA : A.PosSemidef) (hB : (1-B).PosSemidef) :
    (A*B).trace.re ≤ A.trace.re := by
  have h := trace_positive_pair hA hB
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,Complex.sub_re] at h
  exact sub_nonneg.mp h

def overlapApprox (a : ℝ) (m : ℕ) (A B : Matrix X X ℂ) :=
  (matrixApprox a m A * matrixApprox (1-a) m B).trace.re

def overlapAllowance (X : Type) [Fintype X] (a : ℝ) (m : ℕ) :=
  Fintype.card X * (remainderFactor a m + remainderFactor (1-a) m)

def fidelityApprox (m : ℕ) (A B : Matrix X X ℂ) :=
  (matrixApprox (1/2) m (A*B)).trace.re

def fidelityAllowance (X : Type) [Fintype X] (m : ℕ) :=
  Fintype.card X * remainderFactor (1/2) m

theorem overlap_error (ha : a ∈ Set.Ioo (0:ℝ) 1) (hA : A.PosSemidef)
    (hB : B.PosSemidef) (ht : A.trace.re ≤ 1) (hs : B.trace.re ≤ 1) (m : ℕ) :
    0 ≤ overlapApprox a m A B ∧ 0 ≤ qOverlap a A B - overlapApprox a m A B ∧
    qOverlap a A B - overlapApprox a m A B ≤ overlapAllowance X a m := by
  have hb : 1-a ∈ Set.Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ha.2,sub_lt_self _ ha.1⟩
  obtain ⟨h₁,h₂,_,_,h₃,h₄⟩ := approx_controls ha hA ht m
  obtain ⟨k₁,_,k₂,k₃,k₄,k₅⟩ := approx_controls hb hB hs m
  let T := cfc (fun x : ℝ => x^a) A
  let V := cfc (fun x : ℝ => x^(1-a)) B
  let P := matrixApprox a m A
  let Q := matrixApprox (1-a) m B
  have he : qOverlap a A B - overlapApprox a m A B =
      ((T-P)*V).trace.re + ((V-Q)*P).trace.re := by
    change (T*V).trace.re - (P*Q).trace.re = _
    rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.trace_sub,Matrix.trace_sub,Complex.sub_re,
      Complex.sub_re,Matrix.trace_mul_comm V,Matrix.trace_mul_comm Q]
    ring
  rw [he,overlapAllowance,mul_add]
  exact ⟨trace_positive_pair h₁ k₁,
    add_nonneg (trace_positive_pair h₃ k₂) (trace_positive_pair k₄ h₁),
    add_le_add ((positive_pair_bound h₃ k₃).trans h₄)
      ((positive_pair_bound k₄ h₂).trans k₅)⟩

theorem fidelity_error (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ht : A.trace.re ≤ 1) (hs : B.trace.re ≤ 1) (m : ℕ) :
    0 ≤ fidelityApprox m A B ∧ 0 ≤ fidelity A B - fidelityApprox m A B ∧
    fidelity A B - fidelityApprox m A B ≤ fidelityAllowance X m := by
  let C := (root A * root B)ᴴ * (root A * root B)
  have hc : C.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
  have he : C = root B * (A * root B) := by
    unfold C
    rw [Matrix.conjTranspose_mul,root_star hA,root_star hB,Matrix.mul_assoc,
      ← Matrix.mul_assoc (root A),root_sq hA]
  have hh : C.trace.re ≤ 1 := by
    rw [he,Matrix.trace_mul_comm,Matrix.mul_assoc,root_sq hB]
    exact product_trace_le hA hB ht hs
  have h : fidelityApprox m A B = (matrixApprox (1/2) m C).trace.re := by
    rw [he,approx_cyclic (root B),Matrix.mul_assoc,root_sq hB]
    rfl
  obtain ⟨hp,_,_,_,hd,hu⟩ := approx_controls
    (by norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1) hc hh m
  have hf : fidelity A B = (cfc (fun x : ℝ => x^(1/2:ℝ)) C).trace.re := by
    rw [fidelity,trace_formula,root,show Real.sqrt = fun x : ℝ => x^(1/2:ℝ) from
      funext fun x => Real.sqrt_eq_rpow x]
  rw [h,hf,← Complex.sub_re,← Matrix.trace_sub]
  exact ⟨(Complex.nonneg_iff.mp hp.trace_nonneg).1,(Complex.nonneg_iff.mp hd.trace_nonneg).1,hu⟩

open Filter Topology

theorem overlap_allowance_limit (X : Type) [Fintype X] (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (overlapAllowance X a) atTop (𝓝 0) := by
  have hb : 1-a ∈ Set.Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ha.2,sub_lt_self _ ha.1⟩
  unfold overlapAllowance
  simpa only [add_zero,mul_zero] using
    ((remainder_limit ha).add (remainder_limit hb)).const_mul (Fintype.card X : ℝ)

theorem fidelity_allowance_limit (X : Type) [Fintype X] :
    Tendsto (fidelityAllowance X) atTop (𝓝 0) := by
  unfold fidelityAllowance
  simpa only [mul_zero] using
    (remainder_limit (by norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1)).const_mul (Fintype.card X : ℝ)

end QuantumImmanantPetz
