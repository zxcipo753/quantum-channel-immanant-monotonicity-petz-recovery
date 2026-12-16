module

public import QuantumImmanantPetz.ReferenceEstimate

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Prescribed Petz channels, with the explicit weight dependence in
(P), the bound on the reference loss, and the averaged prefactor. -/

open scoped Real

variable {I X Y E : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] {V : E → Matrix Y X ℂ}
    {ρ : I → Matrix X X ℂ} {p : I → ℝ} {a : ℝ}

theorem reference_loss_bound (hr : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1)
    (hv : TP V) (h : a ∈ Set.Ioo (0:ℝ) 1) (hp : ∀ i, 0 < p i) (hw : ∑ i, p i = 1) :
    referenceLoss p V ρ a ≤ transferConst a * (((Fintype.card I).choose 2 : ℝ) ^ (3/4:ℝ) *
      ((quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent) ^ (1/4:ℝ)) := by
  let n := ((Fintype.card I).choose 2 : ℝ)
  let A := quantumArray a ρ
  let B := quantumArray a (outputs V ρ)
  let d := B.permanent-A.permanent
  let s := ∑ i, ∑ j ∈ univ.erase i, Real.sqrt (min (B i j - A i j) (B j i - A j i))
  have hn : 0 ≤ n := by unfold n; positivity
  have hd : 0 ≤ d := sub_nonneg.mpr (quantum_permanent hr hv h)
  have ha (i j : I) : 0 ≤ A i j := qOverlap_nonneg (hr i) (hr j) a
  have hab (i j : I) : A i j ≤ B i j := quantum_dpi (hr i) (hr j) hv h
  have da (i : I) : A i i = 1 := by
    change qOverlap a (ρ i) (ρ i) = 1
    rw [qOverlap_self (hr i),ht,Complex.one_re]
  have db (i : I) : B i i = 1 := by
    change qOverlap a (push V (ρ i)) (push V (ρ i)) = 1
    rw [qOverlap_self (push_psd V (hr i)),push_trace hv,ht,Complex.one_re]
  have k : s^4 ≤ (2*n)^3 * (2*d) := gap_fourth ha hab da db
  have hs₀ : 0 ≤ s := sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have he : (1/2:ℝ)*s ≤ n ^ (3/4:ℝ) * d ^ (1/4:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
    rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hn,← Real.rpow_mul_natCast hd,
      show (3/4:ℝ)*↑(4:ℕ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast,
      show (1/4:ℝ)*↑(4:ℕ) = 1 by norm_num,Real.rpow_one]
    linarith only [k]
  apply mul_le_mul_of_nonneg_left _ (transferConst_nonneg a)
  apply le_trans _ he
  unfold s
  simp_rw [mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have h₁ := single_le_sum (f := p) (fun k _ => (hp k).le) hj
  have h₂ := add_sum_erase univ p (mem_univ i)
  rw [hw] at h₂
  have h₃ : p i + p j ≤ 1 := by linarith only [h₁,h₂]
  have h₄ : (p i + p j) ^ 2 ≤ 1 ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (hp i).le (hp j).le) h₃ 2
  apply Real.sqrt_le_iff.mpr
  exact ⟨by norm_num,by nlinarith only [sq_nonneg (p i - p j),h₄]⟩

theorem prescribed_pointwise (x : X) (j : I × Y) (hr : ∀ i, (ρ i).PosSemidef)
    (ht : ∀ i, (ρ i).trace = 1) (hv : TP V) (h : a ∈ Set.Ioo (0:ℝ) 1)
    (hp : ∀ i, 0 < p i) (hw : ∑ i, p i = 1) (t : ℝ) (i : I) :
    traceSize (push (rotatedChannel x V (mix p ρ) t) (push V (ρ i)) - ρ i) ≤
      Real.cosh (π*t) * referenceBound (p i) (referenceKappa (referenceLoss p V ρ a) (p i)) := by
  let S := mix p ρ
  have hS := mix_psd hp hr
  have ho (k : I) : (outputs V ρ k).PosSemidef := push_psd V (hr k)
  have hf : root (push V S) * invRoot (push V S) * root (push V (ρ i)) = root (push V (ρ i)) := by
    unfold S
    rw [mix_push]
    exact member_projection hp ho i
  have hd : (1 - (p i : ℂ) • scoreMatrix (push V S) (push V (ρ i))).PosSemidef := by
    unfold S
    rw [mix_push]
    exact prior_defect hp ho i
  have hz := frame_cubic x hv (hr i) hS (ht i) (hp i) (member_projection hp hr i) hf
    (prior_defect hp hr i) hd t
  apply (frame_to_trace x hv (hr i) hS (ht i) t hf).trans
  apply cubic_to_reference (Real.sqrt_nonneg _) (hp i)
  exact hz.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (reference_affinity x j hr ht hv h hp hw i) Real.pi_pos.le)
    (by norm_num)) (Real.sqrt_nonneg _))

theorem prescribed_both (x : X) (j : I × Y) (hr : ∀ i, (ρ i).PosSemidef)
    (ht : ∀ i, (ρ i).trace = 1) (hv : TP V) (h : a ∈ Set.Ioo (0:ℝ) 1)
    (hp : ∀ i, 0 < p i) (hw : ∑ i, p i = 1) :
    let R := rotatedChannel x V (mix p ρ)
    let b := fun i => referenceBound (p i) (referenceKappa (referenceLoss p V ρ a) (p i))
    (∀ t, TP (R t)) ∧ ∀ i,
      (∀ t, traceSize (push (R t) (push V (ρ i)) - ρ i) ≤ Real.cosh (π*t) * b i) ∧
      traceSize (rotationAverage (fun t => push (R t) (push V (ρ i))) - ρ i) ≤ π / 2 * b i := by
  intro R b
  refine ⟨fun t => rotated_tp x V (mix_psd hp hr) t,fun i => ?_⟩
  have e := fun t => prescribed_pointwise x j hr ht hv h hp hw t i
  exact ⟨e,average_error (bounded_rotated x V (mix_psd hp hr) (push V (ρ i))) (ρ i) e⟩

end QuantumImmanantPetz
