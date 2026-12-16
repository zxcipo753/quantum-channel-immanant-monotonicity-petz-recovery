module

public import QuantumImmanantPetz.Recovery
public import QuantumImmanantPetz.PrivateAtoms
public import QuantumImmanantPetz.ClassicalSharpness

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder


variable {I X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def diagonalState (p : X → ℝ) : Matrix X X ℂ := Matrix.diagonal fun x => (p x : ℂ)

theorem diagonal_psd {p : X → ℝ} (hp : Law p) : (diagonalState p).PosSemidef :=
  Matrix.posSemidef_diagonal_iff.mpr fun i => Complex.zero_le_real.mpr (hp.1 i)

theorem diagonal_trace {p : X → ℝ} (hp : Law p) : (diagonalState p).trace = 1 := by
  rw [diagonalState, Matrix.trace_diagonal, ← Complex.ofReal_sum, hp.2, Complex.ofReal_one]

theorem diagonal_power {p : X → ℝ} (hp : Law p) (a : ℝ) :
    cfc (fun u : ℝ => u ^ a) (diagonalState p) = diagonalState (fun i => p i ^ a) := by
  let h := diagonal_psd hp
  have e : diagonalState (fun i => p i ^ a) * basis h =
      basis h * Matrix.diagonal (fun j => ((levels h j ^ a : ℝ) : ℂ)) := by
    ext i j
    have t := congrFun (congrFun (levels_right h) i) j
    change (Matrix.diagonal (fun x => (p x : ℂ)) * basis h) i j = _ at t
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (basis h i j)] at t
    rw [diagonalState, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hz : basis h i j = 0
    · rw [hz, zero_mul, mul_zero]
    have he := Complex.ofReal_injective (mul_right_cancel₀ hz t)
    rw [he, mul_comm]
  rw [← spectral_power h, spectrumMatrix, ← e, Matrix.mul_assoc, basis_right, Matrix.mul_one]

theorem diagonal_overlap {p q : X → ℝ} (hp : Law p) (hq : Law q) (a : ℝ) :
    qOverlap a (diagonalState p) (diagonalState q) = overlap a p q := by
  rw [qOverlap, diagonal_power hp, diagonal_power hq, diagonalState, diagonalState,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
  exact sum_congr rfl fun i _ => by rw [← Complex.ofReal_mul, Complex.ofReal_re]; rfl

def stochasticKraus (T : Matrix X Y ℝ) (e : X × Y) : Matrix Y X ℂ :=
  Matrix.single e.2 e.1 (Real.sqrt (T e.1 e.2) : ℂ)

omit [Fintype X] in
theorem single_sum {J : Type} [Fintype J] (i : X) (f : J → ℂ) :
    (∑ j, Matrix.single i i (f j)) = Matrix.single i i (∑ j, f j) :=
  (map_sum (Matrix.singleAddMonoidHom i i) f univ).symm

theorem stochastic_tp {T : Matrix X Y ℝ} (ht : Stoch T) : TP (stochasticKraus T) := by
  have h (x : X) (y : Y) :
      (stochasticKraus T (x,y))ᴴ * stochasticKraus T (x,y) =
        Matrix.single x x (T x y : ℂ) := by
    simp only [stochasticKraus, Matrix.conjTranspose_single, Complex.star_def, Complex.conj_ofReal,
      Matrix.single_mul_single_same, ← Complex.ofReal_mul, Real.mul_self_sqrt ((ht x).1 y)]
  rw [TP, Fintype.sum_prod_type, ← Matrix.sum_single_one]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [h, single_sum, ← Complex.ofReal_sum, (ht x).2, Complex.ofReal_one]

theorem stochastic_push {T : Matrix X Y ℝ} (ht : Stoch T) (P : Matrix I X ℝ) (i : I) :
    push (stochasticKraus T) (diagonalState (P i)) = diagonalState ((P*T) i) := by
  have h (x : X) (y : Y) : stochasticKraus T (x,y) * diagonalState (P i) *
      (stochasticKraus T (x,y))ᴴ = Matrix.single y y ((P i x * T x y : ℝ) : ℂ) := by
    simp only [stochasticKraus, Matrix.conjTranspose_single, Complex.star_def, Complex.conj_ofReal,
      Matrix.single_mul_mul_single, diagonalState, Matrix.diagonal_apply_eq]
    rw [mul_comm _ (P i x : ℂ), mul_assoc, ← Complex.ofReal_mul (Real.sqrt _),
      Real.mul_self_sqrt ((ht x).1 y), Complex.ofReal_mul]
  rw [push, Fintype.sum_prod_type, sum_comm]
  change _ = Matrix.diagonal (fun y => ((P*T) i y : ℂ))
  rw [← Matrix.sum_single_eq_diagonal]
  refine sum_congr rfl fun y _ => ?_
  simp_rw [h, single_sum, ← Complex.ofReal_sum, Matrix.mul_apply]

theorem diagonal_array {P : Matrix I X ℝ} (hp : Stoch P) (a : ℝ) :
    quantumArray a (fun i => diagonalState (P i)) = overlaps a P :=
  Matrix.ext fun i j => diagonal_overlap (hp i) (hp j) a

theorem diagonal_output {P : Matrix I X ℝ} {T : Matrix X Y ℝ} (hp : Stoch P) (ht : Stoch T) (a : ℝ) :
    quantumArray a (outputs (stochasticKraus T) (fun i => diagonalState (P i))) =
      overlaps a (P*T) := by
  have e : outputs (stochasticKraus T) (fun i => diagonalState (P i)) =
      (fun i => diagonalState ((P*T) i)) := funext (stochastic_push ht P)
  rw [e, diagonal_array (stoch_mul hp ht)]

end QuantumImmanantPetz
