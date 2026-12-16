module

public import QuantumImmanantPetz.Saddle

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {Y J : Type} [Fintype Y] [DecidableEq Y] [Fintype J] [DecidableEq J]

theorem left_attained {M : Matrix J Y ℂ} {T : Matrix Y J ℂ}
    (ht : shortMap T) (he : (M*T).trace.re = nuclear M) :
    T*M = modulus M := by
  obtain ⟨D,hd,hm,_,_⟩ := rect_polar M
  let R := modulus M
  have hr : R.PosSemidef := modulus_psd _
  have h₁ : hs (root R) = nuclear M := by rw [hs,root_star hr,root_sq hr]; rfl
  have h₂ : ((root R)ᴴ*(T*D*root R)).trace.re = nuclear M := by
    rw [root_star hr,← Matrix.mul_assoc,Matrix.trace_mul_cycle,root_sq hr,
      Matrix.trace_mul_comm R,Matrix.mul_assoc]
    change (T*(D*modulus M)).trace.re = _
    rw [hm,Matrix.trace_mul_comm T,he]
  have h₃ : root R - T*D*root R = 0 := by
    apply hs_zero
    apply le_antisymm _ (hs_nonneg _)
    rw [hs_difference,h₂]
    linarith only [h₁,(ht.comp hd).hs_le (root R)]
  have e := congrArg (fun B => B*root R) (sub_eq_zero.mp h₃)
  rw [root_sq hr,Matrix.mul_assoc (T*D),root_sq hr,Matrix.mul_assoc T] at e
  change modulus M = T*(D*modulus M) at e
  rwa [hm,eq_comm] at e

theorem right_attained {M : Matrix J Y ℂ} {T : Matrix Y J ℂ}
    (ht : shortMap T) (he : (M*T).trace.re = nuclear M) :
    (M*T).PosSemidef := by
  have e : (Mᴴ*Tᴴ).trace.re = nuclear Mᴴ := by
    rw [← Matrix.conjTranspose_mul,Matrix.trace_conjTranspose,Complex.star_def,
      Complex.conj_re,Matrix.trace_mul_comm,nuclear_star,he]
  have h : (M*T)ᴴ = modulus Mᴴ := by
    rw [Matrix.conjTranspose_mul]
    exact left_attained ht.adjoint e
  have k := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_conjTranspose,(modulus_psd _).isHermitian.eq] at k
  rw [k]
  exact modulus_psd _

variable (A : Fin 3 → Matrix Y Y ℂ) (D : Fin 3 → Matrix J Y ℂ)

omit [DecidableEq Y] [DecidableEq J] in
theorem payout_trace (U : Matrix J Y ℂ) (T : Fin 3 → Matrix Y J ℂ) :
    payout A D U T = (∑ i, D i*T i).trace.re - (totalColumn A T*U).trace.re := by
  rw [Matrix.trace_mul_comm (totalColumn A T)]
  simp only [payout,totalColumn,Matrix.sub_mul,Matrix.mul_sum, Matrix.trace_sum,
    Matrix.trace_sub,Complex.re_sum,Complex.sub_re,Matrix.mul_assoc,sum_sub_distrib]

theorem optimal_tests :
    ∃ (U : Matrix J Y ℂ) (T : Fin 3 → Matrix Y J ℂ) (L : Matrix J J ℂ),
      shortMap U ∧ (∀ i, shortMap (T i)) ∧ L.PosSemidef ∧
      L.trace.re = ∑ i, nuclear (D i-U*A i) ∧
      (∑ i, D i*T i) = modulus (totalColumn A T) + L := by
  obtain ⟨U,T,hu,ht,h⟩ := saddle_contraction A D
  let F := fun i => D i-U*A i
  let L := ∑ i, F i*T i
  have h₁ (i : Fin 3) : (F i*T i).trace.re ≤ nuclear (F i) :=
    (le_abs_self _).trans (nuclear_test _ (ht i))
  choose S hs _hm he using fun i => nuclear_attain (F i)
  have h₂ : ∑ i, nuclear (F i) ≤ ∑ i, (F i*T i).trace.re := by
    simp_rw [← he]
    exact h U hu S hs
  have h₃ (i : Fin 3) : (F i*T i).trace.re = nuclear (F i) :=
    (sum_eq_sum_iff_of_le (fun i _ => h₁ i)).mp
      (le_antisymm (sum_le_sum fun i _ => h₁ i) h₂) i (mem_univ _)
  have h₄ : L.PosSemidef := Matrix.posSemidef_sum _ fun i _ => right_attained (ht i) (h₃ i)
  have h₅ : U*totalColumn A T = modulus (totalColumn A T) := by
    obtain ⟨W,hw,_,he'⟩ := nuclear_attain (totalColumn A T)
    have e := h W hw T ht
    rw [payout_trace,payout_trace,he'] at e
    exact left_attained hu (le_antisymm ((le_abs_self _).trans (nuclear_test _ hu))
      (by linarith only [e]))
  refine ⟨U,T,L,hu,ht,h₄,?_,?_⟩
  · unfold L
    rw [Matrix.trace_sum,Complex.re_sum]
    exact sum_congr rfl fun i _ => h₃ i
  · rw [← h₅]
    simp only [totalColumn,L,F,Matrix.mul_sum,Matrix.sub_mul,Matrix.mul_assoc,sum_sub_distrib]
    abel

end QuantumImmanantPetz
