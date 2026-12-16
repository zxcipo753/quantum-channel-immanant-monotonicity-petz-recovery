module

public import QuantumImmanantPetz.BinomialTail
public import QuantumImmanantPetz.TraceFormula

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Ordinary matrix powers suffice for both arithmetic substitutions.
In the fidelity row cyclicity moves a square root between the two
ends of each trace. -/

variable {X : Type} [Fintype X] [DecidableEq X] {A B : Matrix X X ℂ}

def matrixApprox (a : ℝ) (m : ℕ) (T : Matrix X X ℂ) :=
  ∑ j ∈ range m, (binomialWeight a j : ℂ) • (1 - (1-T)^(j+1))

theorem spectrum_diff (V : Matrix X X ℂ) (p q : X → ℝ) :
    spectrumMatrix V p - spectrumMatrix V q = spectrumMatrix V (fun i => p i-q i) := by
  have h : Matrix.diagonal (fun i => ((p i - q i : ℝ) : ℂ)) =
      Matrix.diagonal (fun i => (p i : ℂ)) - Matrix.diagonal (fun i => (q i : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  unfold spectrumMatrix
  rw [h, Matrix.mul_sub, Matrix.sub_mul]

theorem spectrum_plus (V : Matrix X X ℂ) (p q : X → ℝ) (c : ℝ) :
    spectrumMatrix V p + (c : ℂ) • spectrumMatrix V q =
    spectrumMatrix V (fun i => p i + c*q i) := by
  have h : Matrix.diagonal (fun i => ((p i + c * q i : ℝ) : ℂ)) =
      Matrix.diagonal (fun i => (p i : ℂ)) + (c : ℂ) • Matrix.diagonal (fun i => (q i : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  unfold spectrumMatrix
  rw [h, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem spectrum_complement (ha : A.PosSemidef) (n : ℕ) :
    (1-A)^n = spectrumMatrix (basis ha) (fun i => (1-levels ha i)^n) := by
  induction n with
  | zero => simp only [pow_zero,diagonalize_one]
  | succ n ih =>
    have e : 1-A = spectrumMatrix (basis ha) (fun i => 1-levels ha i) := by
      rw [← spectrum_diff,diagonalize_one,diagonalize]
    rw [pow_succ,ih,e,spectrum_mul_same ha]
    simp only [pow_succ]

theorem matrixApprox_spectral (ha : A.PosSemidef) (a : ℝ) (m : ℕ) :
    matrixApprox a m A = spectrumMatrix (basis ha) (fun i => powerApprox a m (levels ha i)) := by
  induction m with
  | zero => simp [matrixApprox,powerApprox,spectrumMatrix]
  | succ m ih =>
    have he : 1-(1-A)^(m+1) =
        spectrumMatrix (basis ha) (fun i => 1-(1-levels ha i)^(m+1)) := by
      rw [← spectrum_diff,diagonalize_one,← spectrum_complement ha]
    rw [matrixApprox,sum_range_succ,← matrixApprox,ih,he,spectrum_plus]
    simp only [powerApprox,sum_range_succ]

theorem spectrum_total (ha : A.PosSemidef) (p : X → ℝ) :
    (spectrumMatrix (basis ha) p).trace.re = ∑ i, p i := by
  rw [spectrumMatrix,Matrix.trace_mul_cycle,basis_left,Matrix.one_mul,Matrix.trace_diagonal,
    Complex.re_sum]
  exact sum_congr rfl fun _ _ => Complex.ofReal_re _

theorem complement_move (P Q : Matrix X X ℂ) (j : ℕ) :
    (1-P*Q)^j * P = P * (1-Q*P)^j := by
  induction j with
  | zero => rw [pow_zero,pow_zero,Matrix.one_mul,Matrix.mul_one]
  | succ j ih =>
    rw [pow_succ',Matrix.mul_assoc,ih,← Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_assoc,show P-P*(Q*P) = P*(1-Q*P) by rw [Matrix.mul_sub,Matrix.mul_one],
      Matrix.mul_assoc,← pow_succ']

theorem complement_trace (P Q : Matrix X X ℂ) (j : ℕ) :
    ((1-P*Q)^j).trace = ((1-Q*P)^j).trace := by
  induction j with
  | zero => rw [pow_zero,pow_zero]
  | succ j ih =>
    rw [pow_succ,pow_succ,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_one,
      Matrix.trace_sub,Matrix.trace_sub,ih,← Matrix.mul_assoc,complement_move,
      Matrix.trace_mul_comm _ Q,← Matrix.mul_assoc Q,Matrix.trace_mul_comm (Q*P)]

theorem approx_cyclic (P Q : Matrix X X ℂ) (a : ℝ) (m : ℕ) :
    (matrixApprox a m (P*Q)).trace = (matrixApprox a m (Q*P)).trace := by
  rw [matrixApprox,matrixApprox,Matrix.trace_sum,Matrix.trace_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_sub,complement_trace]

theorem level_bound (ha : A.PosSemidef) (ht : A.trace.re ≤ 1) (i : X) :
    levels ha i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨level_nonneg ha i,(single_le_sum (f := levels ha) (fun j _ => level_nonneg ha j)
    (mem_univ i)).trans ((trace_levels ha).le.trans ht)⟩

theorem unit_remainder (ha : A.PosSemidef) (ht : A.trace.re ≤ 1) : (1-A).PosSemidef := by
  have e := spectrum_pos (basis ha) (fun i => 1-levels ha i)
    (fun i => sub_nonneg.mpr (level_bound ha ht i).2)
  rwa [← spectrum_diff,diagonalize_one,diagonalize] at e

theorem product_trace_le (ha : A.PosSemidef) (hb : B.PosSemidef)
    (ht : A.trace.re ≤ 1) (hs : B.trace.re ≤ 1) : (A*B).trace.re ≤ 1 := by
  have e := trace_positive_pair (unit_remainder ha ht) hb
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,Complex.sub_re] at e
  exact (sub_nonneg.mp e).trans hs

end QuantumImmanantPetz
