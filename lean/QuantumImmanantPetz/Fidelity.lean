module

public import QuantumImmanantPetz.CrossCompression

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Root fidelity is the dual trace norm of the product of the two
positive square roots. Data processing follows by lifting a test, with
each state allowed its own dilation. -/

variable {I X Y E : Type} [Fintype X] [DecidableEq X] {A B : Matrix X X ℂ}

def fidelity (A B : Matrix X X ℂ) := traceSize (root A * root B)

def fidelityArray (ρ : I → Matrix X X ℂ) := Matrix.of fun i j => fidelity (ρ i) (ρ j)

theorem traceSize_positive (ha : A.PosSemidef) : traceSize A = A.trace.re := by
  have h₀ := (Complex.nonneg_iff.mp ha.trace_nonneg).1
  have h₁ : contractive (1 : Matrix X X ℂ) := by
    rw [contractive,Matrix.conjTranspose_one,Matrix.one_mul,sub_self]
    exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩
  refine le_antisymm (traceSize_le fun U hu => ?_) ?_
  · have e := dual_pair ha Uᴴ (1 : Matrix X X ℂ)
    have h : charge A (1 : Matrix X X ℂ) = A.trace.re := by
      rw [charge, Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
    rw [Matrix.one_mul, Matrix.conjTranspose_conjTranspose,h] at e
    apply le_of_sq_le_sq _ h₀
    rw [sq_abs, sq A.trace.re]
    exact e.trans (mul_le_mul_of_nonneg_right (charge_le_trace ha hu.adjoint.1) h₀)
  · have e := traceSize_test A h₁
    rwa [Matrix.mul_one, abs_of_nonneg h₀] at e

theorem traceSize_star_le (A : Matrix X X ℂ) : traceSize Aᴴ ≤ traceSize A := by
  apply traceSize_le
  intro U hu
  have h := traceSize_test A hu.adjoint
  have e := Matrix.trace_conjTranspose (A*Uᴴ)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm] at e
  rw [e, Complex.star_def, Complex.conj_re]
  exact h

theorem fidelity_symm (ha : A.PosSemidef) (hb : B.PosSemidef) : fidelity A B = fidelity B A := by
  have e : traceSize (root A * root B)ᴴ = traceSize (root A * root B) := by
    refine le_antisymm (traceSize_star_le _) ?_
    have h := traceSize_star_le (root A * root B)ᴴ
    rwa [Matrix.conjTranspose_conjTranspose] at h
  rw [Matrix.conjTranspose_mul, root_star ha, root_star hb] at e
  exact e.symm

theorem fidelity_self (ha : A.PosSemidef) : fidelity A A = A.trace.re := by
  rw [fidelity,root_sq ha,traceSize_positive ha]

theorem diagonal_fidelity {p q : X → ℝ} (hp : Law p) (hq : Law q) :
    fidelity (diagonalState p) (diagonalState q) = overlap (1/2) p q := by
  have h : Real.sqrt = fun u : ℝ => u ^ (1/2:ℝ) := funext Real.sqrt_eq_rpow
  rw [fidelity,root,root,h,diagonal_power hp,diagonal_power hq]
  have he : (diagonalState (fun i => p i ^ (1/2:ℝ)) *
      diagonalState (fun i => q i ^ (1/2:ℝ))).PosSemidef := by
    rw [diagonalState,diagonalState,Matrix.diagonal_mul_diagonal]
    exact Matrix.posSemidef_diagonal_iff.mpr fun i =>
      mul_nonneg (Complex.zero_le_real.mpr (Real.rpow_nonneg (hp.1 i) _))
        (Complex.zero_le_real.mpr (Real.rpow_nonneg (hq.1 i) _))
  rw [traceSize_positive he, ← diagonal_overlap hp hq,qOverlap,
    show (1:ℝ)-1/2 = 1/2 by norm_num,diagonal_power hp,diagonal_power hq]

theorem fidelity_diagonal_array {P : Matrix I X ℝ} (hp : Stoch P) :
    fidelityArray (fun i => diagonalState (P i)) = overlaps (1/2) P :=
  Matrix.ext fun i j => diagonal_fidelity (hp i) (hp j)

variable [Fintype Y] [DecidableEq Y] [Fintype E] {V : E → Matrix Y X ℂ}

theorem fidelity_dpi (ha : A.PosSemidef) (hb : B.PosSemidef) (hv : TP V) :
    fidelity A B ≤ fidelity (push V A) (push V B) := by
  obtain ⟨S,hs,he⟩ := root_dilation V hb
  obtain ⟨T,ht,hf⟩ := root_dilation V ha
  apply traceSize_le
  intro U hu
  have e : root (push V B) * cross S T U * root (push V A) = push V (root B * U * root A) := by
    rw [cross, Matrix.mul_sum, Matrix.sum_mul]
    conv_rhs => rw [push]
    refine sum_congr rfl fun i _ => ?_
    have h := congrArg Matrix.conjTranspose (he i)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, root_star (push_psd V hb),
      root_star hb,Matrix.conjTranspose_conjTranspose] at h
    calc
      root (push V B) * ((S i)ᴴ * U * T i) * root (push V A)
          = (root (push V B) * (S i)ᴴ) * U * (T i * root (push V A)) := by
            simp only [Matrix.mul_assoc]
      _ = (V i * root B) * U * (root A * (V i)ᴴ) := by rw [h, hf]
      _ = V i * (root B * U * root A) * (V i)ᴴ := by simp only [Matrix.mul_assoc]
  have h := traceSize_test (root (push V A) * root (push V B)) (cross_contractive hs ht hu)
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, e, push_trace hv,
    Matrix.trace_mul_cycle] at h
  exact h

theorem fidelity_diagonal_output {P : Matrix I X ℝ} {T : Matrix X Y ℝ} (hp : Stoch P) (ht : Stoch T) :
    fidelityArray (outputs (stochasticKraus T) (fun i => diagonalState (P i))) =
      overlaps (1/2) (P*T) := by
  have e : outputs (stochasticKraus T) (fun i => diagonalState (P i)) =
      fun i => diagonalState ((P*T) i) := funext fun i => stochastic_push ht P i
  rw [e,fidelity_diagonal_array (stoch_mul hp ht)]

theorem fidelity_le_one (ha : A.PosSemidef) (hb : B.PosSemidef) (hA : A.trace = 1) (hB : B.trace = 1) :
    fidelity A B ≤ 1 := by
  let W := eraseTo (Y := X) ()
  have hw : TP W := eraseTo_tp ()
  have e : push W A = push W B := by
    have eq : (push W A).trace = (push W B).trace := by rw [push_trace hw,push_trace hw,hA,hB]
    ext i j
    obtain rfl := Subsingleton.elim i ()
    obtain rfl := Subsingleton.elim j ()
    simpa only [Matrix.trace,Fintype.sum_unique,Matrix.diag_apply] using eq
  have h := fidelity_dpi ha hb hw
  rwa [e, fidelity_self (push_psd W hb), push_trace hw, hB, Complex.one_re] at h

end QuantumImmanantPetz
