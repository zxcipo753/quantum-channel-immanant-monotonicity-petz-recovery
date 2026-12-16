module

public import QuantumImmanantPetz.BinaryRecovery

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Rectangular trace duality. The norm is the trace of the positive
factor, including when the two spaces have different dimensions. -/

variable {X Y J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype J] [DecidableEq J]

def nuclear (M : Matrix X Y ℂ) := (modulus M).trace.re

omit [DecidableEq X] in
theorem nuclear_nonneg (M : Matrix X Y ℂ) : 0 ≤ nuclear M :=
  (Complex.nonneg_iff.mp (modulus_psd M).trace_nonneg).1

theorem nuclear_test (M : Matrix X Y ℂ) {T : Matrix Y X ℂ} (ht : shortMap T) :
    |(M*T).trace.re| ≤ nuclear M := by
  obtain ⟨D,hd,he,_,_⟩ := rect_polar M
  have h := traceSize_test (modulus M) (show contractive (T*D) from ht.comp hd)
  rw [traceSize_positive (modulus_psd M), ← Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,he] at h
  exact h

theorem nuclear_attain (M : Matrix X Y ℂ) :
    ∃ T : Matrix Y X ℂ, shortMap T ∧ T*M = modulus M ∧ (M*T).trace.re = nuclear M := by
  obtain ⟨D,hd,_,he,_⟩ := rect_polar M
  exact ⟨Dᴴ,hd.adjoint,he,by rw [Matrix.trace_mul_comm,he]; rfl⟩

theorem nuclear_le {M : Matrix X Y ℂ} {c : ℝ}
    (h : ∀ T : Matrix Y X ℂ, shortMap T → (M*T).trace.re ≤ c) :
    nuclear M ≤ c := by
  obtain ⟨T,ht,_,he⟩ := nuclear_attain M
  exact he.symm.trans_le (h T ht)

theorem nuclear_star_le (M : Matrix X Y ℂ) : nuclear Mᴴ ≤ nuclear M := by
  apply nuclear_le
  intro T ht
  rw [real_trace_swap, Matrix.trace_mul_comm]
  exact (le_abs_self _).trans (nuclear_test M ht.adjoint)

theorem nuclear_star (M : Matrix X Y ℂ) : nuclear Mᴴ = nuclear M :=
  le_antisymm (nuclear_star_le M)
    (by simpa only [Matrix.conjTranspose_conjTranspose] using nuclear_star_le Mᴴ)

theorem nuclear_square (M : Matrix X X ℂ) : nuclear M = traceSize M :=
  (trace_formula M).symm

theorem nuclear_left {S : Matrix J X ℂ} (hs : shortMap S) (M : Matrix X Y ℂ) :
    nuclear (S*M) ≤ nuclear M := by
  apply nuclear_le
  intro T ht
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm S, Matrix.mul_assoc]
  exact (le_abs_self _).trans (nuclear_test M (ht.comp hs))

theorem nuclear_right (M : Matrix X Y ℂ) {S : Matrix Y J ℂ} (hs : shortMap S) :
    nuclear (M*S) ≤ nuclear M := by
  apply nuclear_le
  intro T ht
  rw [Matrix.mul_assoc]
  exact (le_abs_self _).trans (nuclear_test M (hs.comp ht))

theorem nuclear_add (M N : Matrix X Y ℂ) :
    nuclear (M+N) ≤ nuclear M + nuclear N := by
  apply nuclear_le
  intro T ht
  rw [Matrix.add_mul,Matrix.trace_add,Complex.add_re]
  exact add_le_add ((le_abs_self _).trans (nuclear_test M ht))
    ((le_abs_self _).trans (nuclear_test N ht))

theorem nuclear_sub (M N : Matrix X Y ℂ) :
    nuclear (M-N) ≤ nuclear M + nuclear N := by
  apply nuclear_le
  intro T ht
  rw [Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re,sub_eq_add_neg]
  exact add_le_add ((le_abs_self _).trans (nuclear_test M ht))
    ((neg_le_abs _).trans (nuclear_test N ht))

theorem short_majorant {A : Matrix X X ℂ} (ha : A.PosSemidef)
    {T : Matrix X Y ℂ} (ht : shortMap T) :
    (A - modulus (A*T)ᴴ).PosSemidef := by
  apply square_order (modulus_psd _) ha
  rw [modulus_sq,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_mul]
  have h := ht.2.mul_mul_conjTranspose_same A
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,ha.isHermitian.eq] at h
  rw [ha.isHermitian.eq]
  simpa only [Matrix.mul_assoc] using h

end QuantumImmanantPetz
