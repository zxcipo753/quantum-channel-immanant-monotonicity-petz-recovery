module

public import QuantumImmanantPetz.BinaryBound

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Uniform estimates in terms of directed entries and the permanent,
including the trace-distance cap and the logarithmic normalization. -/

variable {X : Type} [Fintype X] [DecidableEq X] {A B U : Matrix X X ℂ}

theorem state_test (ha : A.PosSemidef) (ht : A.trace = 1) (hu : contractive U) :
    |(A*U).trace.re| ≤ 1 := by
  have e := dual_pair ha Uᴴ (1 : Matrix X X ℂ)
  have h := charge_le_trace ha hu.adjoint.1
  have h₁ : charge A (1 : Matrix X X ℂ) = 1 := by
    rw [charge, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, ht, Complex.one_re]
  rw [ht, Complex.one_re] at h
  rw [Matrix.one_mul, Matrix.conjTranspose_conjTranspose, h₁, mul_one] at e
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs, one_pow]
  exact e.trans h

theorem state_cap (ha : A.PosSemidef) (ht : A.trace = 1) (hb : B.PosSemidef) (hs : B.trace = 1) :
    traceSize (A-B) ≤ 2 := by
  apply traceSize_le
  intro W hw
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  exact (abs_sub _ _).trans ((add_le_add (state_test ha ht hw) (state_test hb hs hw)).trans_eq
    (by norm_num))

theorem quarter_estimate {e c n b : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n) (hb : 0 ≤ b)
    (h : e^2 ≤ 4*c*(2*n*Real.sqrt b)) :
    e ≤ 2 * Real.sqrt (2*c) * Real.sqrt n * b ^ (1/4:ℝ) := by
  have hq : (b ^ (1/4:ℝ))^2 = Real.sqrt b := by
    rw [← Real.rpow_mul_natCast hb, Real.sqrt_eq_rpow]
    norm_num
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,hq,Real.sq_sqrt hn,Real.sq_sqrt (by positivity)]
  exact h.trans_eq (by ring)

variable {I : Type} [Fintype I] [DecidableEq I]

theorem sum_directed (f : I → I → ℝ) {b : ℝ} (hb : ∀ i j, i ≠ j → f i j ≤ b) :
    ∑ i, ∑ j ∈ univ.erase i, Real.sqrt (min (f i j) (f j i)) ≤
      2 * ((Fintype.card I).choose 2 : ℝ) * Real.sqrt b := by
  let u := fun p : I × I => Real.sqrt (min (f p.1 p.2) (f p.2 p.1))
  have h : ∑ p ∈ arrows I, u p ≤ ∑ _p ∈ arrows I, Real.sqrt b := by
    refine sum_le_sum fun p hp => Real.sqrt_le_sqrt ((min_le_right _ _).trans ?_)
    exact hb p.2 p.1 (mem_filter.mp hp).2
  rw [arrows_sum u,sum_const,nsmul_eq_mul,arrows_card,Nat.cast_mul,Nat.cast_ofNat] at h
  exact h

theorem log_deficit {M N : Matrix I I ℝ} (hm : ∀ i j, 0 ≤ M i j)
    (hd : ∀ i, M i i = 1) (hle : ∀ i j, M i j ≤ N i j) (hn : ∀ i j, N i j ≤ 1) :
    let l := Real.log (N.permanent / M.permanent)
    1 ≤ M.permanent ∧ M.permanent ≤ N.permanent ∧
      N.permanent ≤ (Fintype.card I).factorial ∧
      N.permanent - M.permanent ≤ (Fintype.card I).factorial * (1 - Real.exp (-l)) := by
  intro l
  have h₁ : 1 ≤ M.permanent := by
    rw [permanent_sum, ← term_id hd]
    exact single_le_sum (fun g _ => term_nonneg hm g) (mem_univ _)
  have h₂ := permanent_mono hm hle
  have h₃ : N.permanent ≤ (Fintype.card I).factorial := by
    rw [permanent_sum]
    calc
      _ ≤ ∑ _g : Perm I, (1:ℝ) := sum_le_sum fun g _ => prod_le_one₀
        (fun i _ => (hm i (g i)).trans (hle _ _)) (fun i _ => hn _ _)
      _ = _ := by rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul,mul_one]
  have hp := zero_lt_one.trans_le h₁
  have hq := hp.trans_le h₂
  refine ⟨h₁,h₂,h₃,?_⟩
  unfold l
  rw [Real.exp_neg,Real.exp_log (div_pos hq hp),inv_div]
  have h := mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr ((div_le_one hq).mpr h₂))
  rw [mul_sub,mul_one,mul_div_cancel₀ _ hq.ne'] at h
  exact h

variable {Y E : Type} [Fintype Y] [DecidableEq Y] [Fintype E]
    {ρ : I → Matrix X X ℂ} {V : E → Matrix Y X ℂ}

theorem directed_quarter (x : X) (j : I × Y) (hr : ∀ i, (ρ i).PosSemidef)
    (ht : ∀ i, (ρ i).trace = 1) (hv : TP V) {a b : ℝ} (h : a ∈ Set.Ioo (0:ℝ) 1)
    (hb : 0 ≤ b) (hg : ∀ i k, i ≠ k → gain a V (ρ i) (ρ k) ≤ b) :
    ∃ R : DecoderSpace I Y E → Matrix X Y ℂ, TP R ∧ ∀ i,
      traceSize (push R (push V (ρ i)) - ρ i) ≤ 2 * Real.sqrt (2 * transferConst a) *
        Real.sqrt ((Fintype.card I).choose 2 : ℝ) * b ^ (1/4:ℝ) := by
  obtain ⟨R,hR,he⟩ := weighted_recovery x j hr ht hv h (p := fun _ => 1) (fun _ => zero_lt_one)
  simp only [one_mul,Real.sqrt_one] at he
  refine ⟨R,hR,fun i => quarter_estimate (transferConst_nonneg _) (by positivity) hb ?_⟩
  have hi := single_le_sum (f := fun k => traceSize (push R (push V (ρ k)) - ρ k)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  exact (hi.trans he).trans (mul_le_mul_of_nonneg_left
    (sum_directed (fun m k => gain a V (ρ m) (ρ k)) hg)
    (mul_nonneg (by norm_num) (transferConst_nonneg a)))

theorem simultaneous_both (x : X) (j : I × Y) (hr : ∀ i, (ρ i).PosSemidef)
    (ht : ∀ i, (ρ i).trace = 1) (hv : TP V) {a b : ℝ} (h : a ∈ Set.Ioo (0:ℝ) 1)
    (hb : 0 ≤ b) (hg : ∀ i k, i ≠ k → gain a V (ρ i) (ρ k) ≤ b) :
    let n := ((Fintype.card I).choose 2 : ℝ)
    let d := (quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent
    let c := 2 * Real.sqrt (2 * transferConst a)
    ∃ R : DecoderSpace I Y E → Matrix X Y ℂ, TP R ∧ ∀ i,
      traceSize (push R (push V (ρ i)) - ρ i) ≤
        min 2 (min (c * Real.sqrt n * b ^ (1/4:ℝ)) (c * n ^ (3/8:ℝ) * d ^ (1/8:ℝ))) := by
  intro n d c
  have hs {R : DecoderSpace I Y E → Matrix X Y ℂ} (hR : TP R) (i : I) :
      traceSize (push R (push V (ρ i)) - ρ i) ≤ 2 :=
    state_cap (push_psd R (push_psd V (hr i))) (by rw [push_trace hR,push_trace hv,ht]) (hr i) (ht i)
  rcases le_total (c * Real.sqrt n * b ^ (1/4:ℝ)) (c * n ^ (3/8:ℝ) * d ^ (1/8:ℝ)) with u|u
  · obtain ⟨R,hR,e⟩ := directed_quarter x j hr ht hv h hb hg
    exact ⟨R,hR,fun i => le_min (hs hR i) (le_min (e i) ((e i).trans u))⟩
  · obtain ⟨R,hR,e⟩ := uniform_quantum x j hr ht hv h
    exact ⟨R,hR,fun i => le_min (hs hR i) (le_min ((e i).trans u) (e i))⟩

end QuantumImmanantPetz
