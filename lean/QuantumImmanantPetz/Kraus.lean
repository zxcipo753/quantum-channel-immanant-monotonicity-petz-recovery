module

public import Mathlib

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Trace-preserving Kraus families with arbitrary finite input, output
and environment. The compression defect is a sum of adjoint squares. -/


variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]

def push (V : E → Matrix Y X ℂ) (A : Matrix X X ℂ) : Matrix Y Y ℂ :=
  ∑ h, V h * A * (V h)ᴴ

def pull (V : E → Matrix Y X ℂ) (B : Matrix Y Y ℂ) : Matrix X X ℂ :=
  ∑ h, (V h)ᴴ * B * V h

def TP [DecidableEq X] (V : E → Matrix Y X ℂ) : Prop := ∑ h, (V h)ᴴ * V h = 1

variable {V : E → Matrix Y X ℂ} {A : Matrix X X ℂ}

theorem push_psd (V : E → Matrix Y X ℂ) (ha : A.PosSemidef) : (push V A).PosSemidef :=
  Matrix.posSemidef_sum _ fun h _ => ha.mul_mul_conjTranspose_same (V h)

omit [Fintype X] in
theorem pull_adjoint (V : E → Matrix Y X ℂ) (B : Matrix Y Y ℂ) :
    pull V Bᴴ = (pull V B)ᴴ := by
  simp only [pull, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

omit [Fintype X] in
theorem pull_sub (V : E → Matrix Y X ℂ) (B C : Matrix Y Y ℂ) :
    pull V (B - C) = pull V B - pull V C := by
  simp only [pull, Matrix.mul_sub, Matrix.sub_mul, sum_sub_distrib]

theorem pull_trace (V : E → Matrix Y X ℂ) (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) :
    (A * pull V B).trace = (push V A * B).trace := by
  rw [pull, push, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem push_trace [DecidableEq X] (hv : TP V) (A : Matrix X X ℂ) :
    (push V A).trace = A.trace := by
  unfold TP at hv
  rw [push, Matrix.trace_sum]
  calc
    _ = ∑ h, ((V h)ᴴ * V h * A).trace := sum_congr rfl fun h _ => Matrix.trace_mul_cycle _ _ _
    _ = _ := by rw [← Matrix.trace_sum, ← Matrix.sum_mul, hv, Matrix.one_mul]

omit [Fintype X] in
theorem pull_one [DecidableEq X] [DecidableEq Y] (hv : TP V) : pull V 1 = 1 := by
  simp only [pull, Matrix.mul_one]
  exact hv

theorem compression_defect [DecidableEq X] (hv : TP V) (B : Matrix Y Y ℂ) :
    pull V (Bᴴ * B) - (pull V B)ᴴ * pull V B =
      ∑ h, (B * V h - V h * pull V B)ᴴ * (B * V h - V h * pull V B) := by
  let F := pull V B
  have e (h : E) : (B * V h - V h * F)ᴴ * (B * V h - V h * F) =
      (V h)ᴴ * (Bᴴ * B) * V h - (V h)ᴴ * Bᴴ * V h * F -
      (Fᴴ * ((V h)ᴴ * B * V h) - Fᴴ * ((V h)ᴴ * V h) * F) := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  change _ = ∑ h, (B * V h - V h * F)ᴴ * (B * V h - V h * F)
  simp_rw [e, sum_sub_distrib]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, show
    ∑ h, (V h)ᴴ * V h = 1 from hv, Matrix.mul_one]
  change _ = pull V (Bᴴ * B) - pull V Bᴴ * F - (Fᴴ * pull V B - Fᴴ * F)
  rw [pull_adjoint, show pull V B = F from rfl, sub_self, sub_zero]

def charge (A : Matrix X X ℂ) (B : Matrix Y X ℂ) : ℝ := (A * (Bᴴ * B)).trace.re

theorem charge_nonneg (ha : A.PosSemidef) (B : Matrix Y X ℂ) : 0 ≤ charge A B := by
  have h := (ha.mul_mul_conjTranspose_same B).trace_nonneg
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm] at h
  exact (Complex.nonneg_iff.mp h).1

theorem charge_pull [DecidableEq X] (hv : TP V) (ha : A.PosSemidef) (B : Matrix Y Y ℂ) :
    charge A (pull V B) ≤ charge (push V A) B := by
  have h : 0 ≤ (A * (pull V (Bᴴ * B) - (pull V B)ᴴ * pull V B)).trace := by
    rw [compression_defect hv, Matrix.mul_sum, Matrix.trace_sum]
    refine sum_nonneg fun h _ => ?_
    let J := B * V h - V h * pull V B
    change 0 ≤ (A * (Jᴴ * J)).trace
    rw [Matrix.trace_mul_comm, ← Matrix.trace_mul_cycle]
    exact (ha.mul_mul_conjTranspose_same J).trace_nonneg
  rw [Matrix.mul_sub, Matrix.trace_sub, pull_trace] at h
  exact sub_nonneg.mp (Complex.nonneg_iff.mp h).1

def quad [DecidableEq X] (A B : Matrix X X ℂ) (t : ℝ) (Z : Matrix X X ℂ) : ℝ :=
  charge A (1-Z)ᴴ + t * charge B Z

theorem quad_pull [DecidableEq X] [DecidableEq Y] (hv : TP V) (ha : A.PosSemidef)
    {B : Matrix X X ℂ} (hb : B.PosSemidef) {t : ℝ} (ht : 0 ≤ t) (Z : Matrix Y Y ℂ) :
    quad A B t (pull V Z) ≤ quad (push V A) (push V B) t Z := by
  have h := charge_pull hv ha (1-Z)ᴴ
  rw [pull_adjoint, pull_sub, pull_one hv] at h
  exact add_le_add h (mul_le_mul_of_nonneg_left (charge_pull hv hb Z) ht)

end QuantumImmanantPetz
