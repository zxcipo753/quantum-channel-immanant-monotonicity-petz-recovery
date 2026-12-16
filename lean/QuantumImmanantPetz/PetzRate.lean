module

public import QuantumImmanantPetz.MixtureDistance

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! A fixed-mixture bound for the unrotated map. The estimates below use
an error weighted by the prior probability of the requested label. -/

variable {I X Y E : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] {V : E → Matrix Y X ℂ}
    {ρ : I → Matrix X X ℂ} {p : I → ℝ} {a : ℝ}

omit [DecidableEq I] in
theorem prior_le_one (hp : ∀ i, 0 < p i) (hw : ∑ i, p i = 1) (i : I) : p i ≤ 1 :=
  (single_le_sum (f := p) (fun k _ => (hp k).le) (mem_univ i)).trans_eq hw

theorem prior_gram_bound (hr : ∀ i, (ρ i).PosSemidef)
    (ht : ∀ i, (ρ i).trace = 1) (hv : TP V) (h : a ∈ Set.Ioo (0:ℝ) 1)
    (hp : ∀ i, 0 < p i) (hw : ∑ i, p i = 1) :
    let W := weigh p (blockW V ρ)
    let L := weigh p (blockL V ρ)
    2 * Real.sqrt (hs (root (Wᴴ*W)-root (Lᴴ*L))) ≤
      2 * Real.sqrt (2 * transferConst a) * ((Fintype.card I).choose 2 : ℝ) ^ (3/8:ℝ) *
        ((quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent) ^ (1/8:ℝ) := by
  intro W L
  let d := hs (root (Wᴴ*W)-root (Lᴴ*L))
  let A := quantumArray a ρ
  let B := quantumArray a (outputs V ρ)
  have ha (i j : I) : 0 ≤ A i j := qOverlap_nonneg (hr i) (hr j) a
  have hab (i j : I) : A i j ≤ B i j := quantum_dpi (hr i) (hr j) hv h
  have da (i : I) : A i i = 1 := by
    change qOverlap a (ρ i) (ρ i) = 1
    rw [qOverlap_self (hr i),ht,Complex.one_re]
  have db (i : I) : B i i = 1 := by
    change qOverlap a (push V (ρ i)) (push V (ρ i)) = 1
    rw [qOverlap_self (push_psd V (hr i)),push_trace hv,ht,Complex.one_re]
  have hd : 0 ≤ d := hs_nonneg _
  obtain ⟨S,hS,he⟩ := powers_stormer (Matrix.posSemidef_conjTranspose_mul_self W)
    (Matrix.posSemidef_conjTranspose_mul_self L)
  have z := he.trans (weighted_gram_test hr ht hv h hp hS)
  apply eighth_estimate (by positivity) (transferConst_nonneg a) (by positivity)
    (sub_nonneg.mpr (permanent_mono ha hab)) _ (gap_fourth ha hab da db)
  change (2 * Real.sqrt d)^2 ≤ _
  rw [mul_pow,Real.sq_sqrt hd,show (2:ℝ)^2 = 4 by norm_num,mul_assoc 4]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
  apply z.trans
  apply mul_le_mul_of_nonneg_left _ (transferConst_nonneg a)
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have e : p i * p j ≤ 1 :=
    (mul_le_of_le_one_right (hp i).le (prior_le_one hp hw j)).trans (prior_le_one hp hw i)
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) ((Real.sqrt_le_sqrt e).trans_eq Real.sqrt_one)

theorem prior_comparison (x : X) (j : I × Y) (hr : ∀ i, (ρ i).PosSemidef)
    (ht : ∀ i, (ρ i).trace = 1) (hv : TP V) (h : a ∈ Set.Ioo (0:ℝ) 1)
    (hp : ∀ i, 0 < p i) (hw : ∑ i, p i = 1) (i : I) :
    let D := (quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent
    ∃ R : DecoderSpace I Y E → Matrix X Y ℂ, TP R ∧
      2 * Real.sqrt (hs (root (push R (push V (mix p ρ))) - root (mix p ρ))) +
        2 * (p i * traceSize (push R (push V (ρ i)) - ρ i)) ≤
      (Real.sqrt (6 * Real.sqrt (2 * transferConst a) *
        ((Fintype.card I).choose 2 : ℝ) ^ (3/8:ℝ)) * D ^ (1/16:ℝ))^2 := by
  intro D
  let W := weigh p (blockW V ρ)
  let L := weigh p (blockL V ρ)
  let d := hs (root (Wᴴ*W)-root (Lᴴ*L))
  let S := mix p ρ
  have hd : 0 ≤ d := hs_nonneg _
  have hD : 0 ≤ D := sub_nonneg.mpr (quantum_permanent hr hv h)
  obtain ⟨R,hR,hm,he⟩ := mixture_channel x j hr ht hv hp
  let e := fun k => traceSize (push R (push V (ρ k)) - ρ k)
  have hi := (single_le_sum (f := fun k => p k * e k ^ 2)
    (fun k _ => mul_nonneg (hp k).le (sq_nonneg _)) (mem_univ i)).trans he
  have h₁ : p i * e i ≤ 2 * Real.sqrt d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hd,show (2:ℝ)^2 = 4 by norm_num]
    exact (mul_le_mul_of_nonneg_right (pow_le_of_le_one (hp i).le (prior_le_one hp hw i)
      (by decide : (2:ℕ) ≠ 0)) (sq_nonneg _)).trans hi
  have h₂ : Real.sqrt (hs (root (push R (push V S))-root S)) ≤ Real.sqrt d :=
    Real.sqrt_le_sqrt hm
  have k := prior_gram_bound hr ht hv h hp hw
  refine ⟨R,hR,?_⟩
  have hd' : (D ^ (1/16:ℝ))^2 = D ^ (1/8:ℝ) := by
    rw [← Real.rpow_mul_natCast hD]
    norm_num
  rw [mul_pow,Real.sq_sqrt (by positivity),hd']
  have hh : 2 * Real.sqrt (hs (root (push R (push V S)) - root S)) +
      2 * (p i * e i) ≤ 3 * (2 * Real.sqrt d) := by linarith only [h₁,h₂]
  exact hh.trans ((mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by
    unfold D
    ring))

theorem petz_sixteenth (x : X) (j : I × Y) (hr : ∀ i, (ρ i).PosSemidef)
    (ht : ∀ i, (ρ i).trace = 1) (hv : TP V) (h : a ∈ Set.Ioo (0:ℝ) 1)
    (hp : ∀ i, 0 < p i) (hw : ∑ i, p i = 1) (i : I) :
    let D := (quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent
    p i * traceSize (petz V (mix p ρ) (push V (ρ i)) - ρ i) ≤
      Real.sqrt (6 * Real.sqrt (2 * transferConst a) *
        ((Fintype.card I).choose 2 : ℝ) ^ (3/8:ℝ)) * D ^ (1/16:ℝ) := by
  intro D
  have hD : 0 ≤ D := sub_nonneg.mpr (quantum_permanent hr hv h)
  obtain ⟨R,hR,hk⟩ := prior_comparison x j hr ht hv h hp hw i
  apply le_of_sq_le_sq _ (by positivity)
  exact (petz_comparison hp hw hr ht hv hR i).trans hk

theorem petz_rate (x : X) (j : I × Y) (hr : ∀ i, (ρ i).PosSemidef)
    (ht : ∀ i, (ρ i).trace = 1) (hv : TP V) (h : a ∈ Set.Ioo (0:ℝ) 1)
    (hp : ∀ i, 0 < p i) (hw : ∑ i, p i = 1) :
    let D := (quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent
    let K := Real.sqrt (6 * Real.sqrt (2 * transferConst a) *
      ((Fintype.card I).choose 2 : ℝ) ^ (3/8:ℝ))
    let R := complete x (petzStack V (mix p ρ))
    TP R ∧ ∀ i, push R (push V (ρ i)) = petz V (mix p ρ) (push V (ρ i)) ∧
      p i * traceSize (push R (push V (ρ i)) - ρ i) ≤ K * D ^ (1/16:ℝ) ∧
      p i * traceSize (push R (push V (ρ i)) - ρ i) ≤ max 2 K * D ^ (1/24:ℝ) := by
  intro D K R
  obtain ⟨hR,he⟩ := petz_complete x V hp hr
  have hD : 0 ≤ D := sub_nonneg.mpr (quantum_permanent hr hv h)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  refine ⟨hR,fun i => ⟨he i,?_⟩⟩
  have z : p i * traceSize (push R (push V (ρ i)) - ρ i) ≤ K * D ^ (1/16:ℝ) := by
    rw [he i]
    exact petz_sixteenth x j hr ht hv h hp hw i
  refine ⟨z,?_⟩
  rcases le_total D 1 with hle|hge
  · exact z.trans (mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow_of_exponent_ge' hD hle (by norm_num) (by norm_num))
      (by positivity) (hK.trans (le_max_right _ _)))
  · have hcap : traceSize (push R (push V (ρ i)) - ρ i) ≤ 2 :=
      state_cap (push_psd R (push_psd V (hr i))) (by rw [push_trace hR,push_trace hv,ht])
        (hr i) (ht i)
    calc
      _ ≤ 1*2 := mul_le_mul (prior_le_one hp hw i) hcap (traceSize_nonneg _) zero_le_one
      _ ≤ _ := by
        rw [mul_comm (1:ℝ)]
        exact mul_le_mul (le_max_left _ _) (Real.one_le_rpow hge (by norm_num))
          zero_le_one (hK.trans (le_max_right _ _))

end QuantumImmanantPetz
