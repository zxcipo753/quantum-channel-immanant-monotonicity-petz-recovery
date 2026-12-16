module

public import QuantumImmanantPetz.MixtureSupport

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! A stability comparison for the unrotated Petz map. Input and
output scores are sandwiched densities. The argument uses the same
quadratic contraction first for the channel and then for any decoder. -/

variable {X Y E F : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype E] [Fintype F] {V : E → Matrix Y X ℂ} {R : F → Matrix X Y ℂ}
    {S A U : Matrix X X ℂ} {W : Matrix Y Y ℂ}

theorem balance_loss (hv : TP V) (hS : S.PosSemidef) (ht : S.trace = 1)
    (hu : Uᴴ = U) (hw : Wᴴ = W) (ea : sandwich S U = A)
    (eb : sandwich (push V S) W = push V A) :
    traceSize (A - sandwich S (pull V W))^2 ≤ balance S U - balance (push V S) W := by
  have h : (pull V W)ᴴ = pull V W := by rw [← pull_adjoint,hw]
  have e : (sandwich S U * pull V W).trace.re = balance (push V S) W := by
    rw [ea,pull_trace,← eb]
    change _ = (sandwich (push V S) W*Wᴴ).trace.re
    rw [hw]
  have z := sandwich_bound hS ht (U-pull V W)
  rw [sandwich_sub,ea,balance_difference S hu h,e] at z
  linarith only [z,balance_pull hv hS W]

theorem balance_reverse (hr : TP R) (hv : TP V) (hS : S.PosSemidef) (ht : S.trace = 1)
    (hu : Uᴴ = U) (hc : contractive U) (hw : Wᴴ = W) (ea : sandwich S U = A)
    (eb : sandwich (push V S) W = push V A) :
    balance S U - balance (push V S) W ≤
      2 * Real.sqrt (hs (root (push R (push V S)) - root S)) +
      2 * traceSize (push R (push V A) - A) := by
  have hb := push_psd V hS
  have hu' : (pull R U)ᴴ = pull R U := by rw [← pull_adjoint,hu]
  have hn := balance_nonneg hb (W - pull R U)
  rw [balance_difference _ hw hu',eb,pull_trace] at hn
  have h₁ := balance_pull hr hb U
  have h₂ := balance_change hS (push_psd R hb) ht
    (by rw [push_trace hr,push_trace hv,ht]) hc hu
  have he : balance S U = (A*U).trace.re := by
    change (sandwich S U * Uᴴ).trace.re = _
    rw [ea,hu]
  have h₃ := (neg_le_abs _).trans (traceSize_test (push R (push V A)-A) hc)
  rw [Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re,← he] at h₃
  linarith only [h₁,h₂,h₃,hn]

variable {I : Type} [Fintype I] {p : I → ℝ} {ρ : I → Matrix X X ℂ}

theorem petz_comparison (hp : ∀ i, 0 < p i) (hw : ∑ i, p i = 1)
    (ha : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1)
    (hv : TP V) (hr : TP R) (i : I) :
    let S := mix p ρ
    (p i * traceSize (petz V S (push V (ρ i)) - ρ i))^2 ≤
      2 * Real.sqrt (hs (root (push R (push V S)) - root S)) +
      2 * (p i * traceSize (push R (push V (ρ i)) - ρ i)) := by
  intro S
  let B := push V S
  let A := (p i : ℂ) • ρ i
  let U := (p i : ℂ) • scoreMatrix S (ρ i)
  let W := (p i : ℂ) • scoreMatrix B (push V (ρ i))
  have hS : S.PosSemidef := mix_psd hp ha
  have hT : S.trace = 1 := mixture_trace ht hw
  have hU : Uᴴ = U := ((score_psd hS (ha i)).smul
    (Complex.zero_le_real.mpr (hp i).le)).isHermitian.eq
  have hW : Wᴴ = W := ((score_psd (push_psd V hS) (push_psd V (ha i))).smul
    (Complex.zero_le_real.mpr (hp i).le)).isHermitian.eq
  have ea : sandwich S U = A := by
    unfold U A
    rw [sandwich,Matrix.mul_smul,Matrix.smul_mul]
    exact congrArg ((p i : ℂ) • ·) (score_member hp ha i)
  have eb : sandwich (push V S) W = push V A := by
    unfold W B A S
    rw [push_smul,sandwich,Matrix.mul_smul,Matrix.smul_mul,mix_push]
    exact congrArg ((p i : ℂ) • ·) (score_member hp
      (ρ := outputs V ρ) (fun k => push_psd V (ha k)) i)
  have z := (balance_loss hv hS hT hU hW ea eb).trans
    (balance_reverse hr hv hS hT hU (score_effect hp ha i) hW ea eb)
  have ep : sandwich S (pull V W) = (p i : ℂ) • petz V S (push V (ρ i)) := by
    unfold W B
    have e (M : Matrix Y Y ℂ) : pull V ((p i : ℂ) • M) = (p i : ℂ) • pull V M := by
      simp only [pull,Matrix.mul_smul,Matrix.smul_mul,smul_sum]
    rw [e,sandwich,Matrix.mul_smul,Matrix.smul_mul]
    rfl
  have es (C D : Matrix X X ℂ) : traceSize (C-D) = traceSize (D-C) := by
    rw [trace_formula,trace_formula,← neg_sub C D,Matrix.conjTranspose_neg,neg_mul_neg]
  rw [ep,es A] at z
  unfold A at z
  rw [← smul_sub,traceSize_scale _ (hp i).le,push_smul,push_smul,← smul_sub,
    traceSize_scale _ (hp i).le] at z
  exact z

end QuantumImmanantPetz
