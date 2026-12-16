module

public import QuantumImmanantPetz.WeightedBlocks

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {I X Y J E : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [Fintype J] [DecidableEq J] [Fintype E]

theorem unweight_test {R : E → Matrix X J ℂ} (hr : TP R) (P Q : Matrix J Y ℂ)
    {A B : Matrix X X ℂ} (ha : A.trace = 1) (hb : B.trace = 1)
    {w : ℝ} (hw : 0 < w) (hp : push R (P*Pᴴ) = (w:ℂ) • A)
    (hq : push R (Q*Qᴴ) = (w:ℂ) • B) :
    w * traceSize (A-B)^2 ≤ 4 * hs (P-Q) := by
  have h (Z : Matrix J Y ℂ) (C : Matrix X X ℂ) (hc : C.trace = 1)
      (e : push R (Z*Zᴴ) = (w:ℂ) • C) : hs Z = w := by
    rw [hs, Matrix.trace_mul_comm, ← push_trace hr, e, Matrix.trace_smul, smul_eq_mul,
      hc, mul_one, Complex.ofReal_re]
  have hn := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (hs_nonneg (P-Q))) hw.le
  rw [mul_comm, ← le_div_iff₀ hw, ← Real.le_sqrt (traceSize_nonneg _) hn]
  apply traceSize_le
  intro U hu
  rw [Real.le_sqrt (abs_nonneg _) hn, sq_abs, le_div_iff₀ hw]
  apply le_of_mul_le_mul_left _ hw
  have hh := purification_test (pull_contractive hr hu) P Q (h P A ha hp) (h Q B hb hq)
  rw [pull_trace, push_difference, hp, hq, ← smul_sub, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at hh
  linarith only [hh]

abbrev DecoderSpace (I Y E : Type) := (Unit ⊕ Y) × (E ⊕ (I × Y))

variable [Fintype I] [DecidableEq I] [DecidableEq Y]
    {V : E → Matrix Y X ℂ} {ρ : I → Matrix X X ℂ} {p : I → ℝ}

theorem common_channel (x : X) (j : I × Y) (hr : ∀ i, (ρ i).PosSemidef)
    (ht : ∀ i, (ρ i).trace = 1) (hv : TP V) (hp : ∀ i, 0 < p i) :
    let W := weigh p (blockW V ρ)
    let L := weigh p (blockL V ρ)
    ∃ R : DecoderSpace I Y E → Matrix X Y ℂ, TP R ∧
      ∑ i, p i * traceSize (push R (push V (ρ i)) - ρ i)^2 ≤
        4 * hs (root (Wᴴ*W) - root (Lᴴ*L)) := by
  intro W L
  let P := root (Wᴴ*W)
  let Q := root (Lᴴ*L)
  obtain ⟨S, hS, he⟩ := align_to_root j W
  have hl := Matrix.posSemidef_conjTranspose_mul_self L
  have eq : Lᴴ*L = Qᴴ*Q := by unfold Q; rw [root_star hl, root_sq hl]
  obtain ⟨D, hD, hf⟩ := align_cols x Q L eq
  let R := composeChannel D S
  have hR : TP R := compose_tp hD hS
  refine ⟨R, hR, ?_⟩
  rw [← hs_cols, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hq : push D (cols Q i * (cols Q i)ᴴ) = (p i : ℂ) • ρ i :=
    (hf i).trans (weighted_input hr hv (fun k => (hp k).le) i)
  have hpt : push D (cols P i * (cols P i)ᴴ) = (p i : ℂ) • push R (push V (ρ i)) := by
    have e : push S (cols W i * (cols W i)ᴴ) = cols P i * (cols P i)ᴴ := he i
    unfold R
    rw [← e, show cols W i * (cols W i)ᴴ = (p i : ℂ) • push V (ρ i) from
      weighted_output V hr (fun k => (hp k).le) i, push_smul, push_smul, push_compose]
  exact unweight_test hD (cols P i) (cols Q i) (A := push R (push V (ρ i))) (by rw [push_trace hR, push_trace hv, ht])
    (ht i) (hp i) hpt hq

end QuantumImmanantPetz
