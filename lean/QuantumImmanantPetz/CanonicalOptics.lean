module

public import QuantumImmanantPetz.Phases

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The Gram entries used here are the complex scalar products of the
vectorized positive square roots. A repeated label indexes a new input
port, so the number of photons is the cardinality of the enlarged set. -/

variable {I J X Y E : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]

def opticalGram (ρ : I → Matrix X X ℂ) (s : J → I) : Matrix J J ℂ :=
  Matrix.of fun i j => ∑ k : X × X, star (root (ρ (s i)) k.1 k.2) * root (ρ (s j)) k.1 k.2

theorem optical_entry {ρ : I → Matrix X X ℂ} (hr : ∀ i, (ρ i).PosSemidef) (s : J → I)
    (i j : J) : opticalGram ρ s i j = (qOverlap (1/2) (ρ (s i)) (ρ (s j)) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
    exact canonical_gram (hr (s i))
  · let A := root (ρ (s i))
    let B := root (ρ (s j))
    have e : opticalGram ρ s i j = (Aᴴ*B).trace := by
      rw [opticalGram,Matrix.of_apply,Fintype.sum_prod_type,sum_comm]
      rfl
    have ha : Aᴴ = A := root_star (hr _)
    have hb : Bᴴ = B := root_star (hr _)
    have h := Matrix.trace_conjTranspose (A*B)
    rw [Matrix.conjTranspose_mul,ha,hb,Matrix.trace_mul_comm,Complex.star_def] at h
    have k := congrArg Complex.im h
    rw [Complex.conj_im] at k
    rw [e,ha,Complex.ofReal_im]
    linarith only [k]

variable [Fintype J] [DecidableEq J]

theorem canonical_port {ρ : I → Matrix X X ℂ} (hr : ∀ i, (ρ i).PosSemidef) (s : J → I)
    {u : J → ℂ} (hu : ∀ j, Complex.normSq (u j) = 1 / Fintype.card J) :
    (port u (opticalGram ρ s)).re =
      ((quantumArray (1/2) ρ).submatrix s s).permanent / (Fintype.card J : ℝ)^Fintype.card J := by
  have he : (opticalGram ρ s).permanent =
      (((quantumArray (1/2) ρ).submatrix s s).permanent : ℂ) := by
    rw [permanent_sum, permanent_sum,Complex.ofReal_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [term,term,Complex.ofReal_prod]
    exact prod_congr rfl fun k _ => optical_entry hr s k (g k)
  rw [balanced_bunching u hu,he,← Complex.ofReal_natCast,← Complex.ofReal_pow,
    ← Complex.ofReal_div,Complex.ofReal_re]

theorem canonical_recovery [Fintype I] [Nonempty J]
    (x : X) (s : J → I) (hs : Function.Surjective s)
    {ρ : I → Matrix X X ℂ} {V : E → Matrix Y X ℂ}
    (hr : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1) (hv : TP V)
    {u : J → ℂ} (hu : ∀ j, Complex.normSq (u j) = 1 / Fintype.card J) :
    (port u (opticalGram ρ s)).re ≤ (port u (opticalGram (outputs V ρ) s)).re ∧
    ((port u (opticalGram ρ s)).re = (port u (opticalGram (outputs V ρ) s)).re ↔
      ∃ R : E ⊕ Y → Matrix X Y ℂ, TP R ∧ ∀ i, push R (push V (ρ i)) = ρ i) := by
  have ho (i : I) : (outputs V ρ i).PosSemidef := push_psd V (hr i)
  have hn : 0 < (Fintype.card J : ℝ)^Fintype.card J := by positivity
  rw [canonical_port hr s hu,canonical_port ho s hu,div_left_inj' hn.ne']
  refine ⟨div_le_div_of_nonneg_right ?_ hn.le, quantum_exact s hs x hr ht hv (by norm_num)⟩
  exact quantum_permanent (ρ := fun j => ρ (s j)) (fun j => hr (s j)) hv (by norm_num)

end QuantumImmanantPetz
