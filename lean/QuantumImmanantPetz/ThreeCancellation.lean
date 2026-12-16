module

public import QuantumImmanantPetz.CutLoss

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Cancellation of three columns. Use the positive spectral subspace
of s√A − √B − √C, with s chosen to balance a first-order loss
against two fourth-root losses. -/

variable {X : Type} [Fintype X] [DecidableEq X]
    {A B C : Matrix X X ℂ}

theorem split_scale (ha : A.PosSemidef) (hb : B.PosSemidef) (hc : C.PosSemidef)
    {s : ℝ} (hs : 0 ≤ s) :
    ∃ P : Matrix X X ℂ, OrthoCut P ∧
      let R := root B + root C
      s^2*((1-P)*A).trace.re + (P*(R*R)).trace.re ≤
        s * ((root A * root B).trace.re + (root A * root C).trace.re) := by
  obtain ⟨P,hp,h⟩ := split_roots ((root_psd ha).smul (Complex.zero_le_real.mpr hs))
    ((root_psd hb).add (root_psd hc))
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,smul_smul,root_sq ha,
    ← Complex.ofReal_mul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul,
    Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul,
    Matrix.mul_add (root A),Matrix.trace_add,Complex.add_re] at h
  exact ⟨P,hp,by simpa only [sq] using h⟩

theorem balance_cut_losses {v w t : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (ht : 0 ≤ t)
    (he : (if t = 0 then 1 else t^3)^2*v + w ≤ (if t = 0 then 1 else t^3)*(t^5+t^5)) :
    v ≤ 2*t^2 ∧ w ≤ 2*t^8 := by
  rcases ht.eq_or_lt with e|p
  · subst t
    norm_num at he
    constructor <;> norm_num <;> linarith
  rw [ite_eq_right p.ne'] at he
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < (t^3)^2 by positivity)
    linarith only [he,hw]
  · linarith only [he,mul_nonneg (sq_nonneg (t^3)) hv]

theorem fourth_root_loss {t v : ℝ} (h : v^4 ≤ 2*t^8) : v ≤ 2*t^2 := by
  by_contra! hv
  have e := pow_lt_pow_left₀ hv (by positivity) (by decide : (4:ℕ) ≠ 0)
  linarith only [h,e,show 0 ≤ t^8 by positivity]

theorem three_cut (ha : A.PosSemidef) (hb : B.PosSemidef) (hc : C.PosSemidef)
    (hB : B.trace.re = 1) (hC : C.trace.re = 1)
    {t : ℝ} (ht : 0 ≤ t) (hk : (root A * root B).trace.re ≤ t^5)
    (hl : (root A * root C).trace.re ≤ t^5) :
    ∃ P : Matrix X X ℂ, OrthoCut P ∧ ((1-P)*A).trace.re ≤ 2*t^2 ∧
      nuclear (P*B) ≤ 2*t^2 ∧ nuclear (P*C) ≤ 2*t^2 := by
  let s := if t = 0 then (1:ℝ) else t^3
  have hs : 0 ≤ s := by unfold s; split <;> positivity
  obtain ⟨P,hp,h⟩ := split_scale ha hb hc hs
  let R := root B + root C
  have hr : R.PosSemidef := (root_psd hb).add (root_psd hc)
  have hr' : (R*R).PosSemidef := by
    simpa only [hr.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self R
  have e := h.trans (mul_le_mul_of_nonneg_left (add_le_add hk hl) hs)
  obtain ⟨h₁,h₂⟩ := balance_cut_losses (trace_positive_pair hp.compl.psd ha)
    (trace_positive_pair hp.psd hr') ht e
  refine ⟨P,hp,h₁,fourth_root_loss ((nuclear_cut_four hp hb hB hr ?_).trans h₂),
    fourth_root_loss ((nuclear_cut_four hp hc hC hr ?_).trans h₂)⟩
  · rw [show R-root B = root C by unfold R; abel]
    exact root_psd hc
  · rw [show R-root C = root B by unfold R; abel]
    exact root_psd hb

variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem cancel_three (ha : A.PosSemidef) (hb : B.PosSemidef) (hc : C.PosSemidef)
    (hB : B.trace.re = 1) (hC : C.trace.re = 1)
    {t : ℝ} (ht : 0 ≤ t) (hk : (root A * root B).trace.re ≤ t^5)
    (hl : (root A * root C).trace.re ≤ t^5)
    {T U V : Matrix X Y ℂ} (ht' : shortMap T) (hu : shortMap U) (hv : shortMap V) :
    nuclear (A*T) ≤ nuclear (A*T+B*U+C*V) + 6*t^2 := by
  obtain ⟨P,hp,h₁,h₂,h₃⟩ := three_cut ha hb hc hB hC ht hk hl
  let Z := A*T+B*U+C*V
  have h₄ := nuclear_sub (P*Z) (P*B*U)
  have h₅ := nuclear_sub (P*Z-P*B*U) (P*C*V)
  have e : P*Z-P*B*U-P*C*V = P*(A*T) := by
    unfold Z
    rw [Matrix.mul_add,Matrix.mul_add,← Matrix.mul_assoc P B,← Matrix.mul_assoc P C]
    abel
  rw [e] at h₅
  change _ ≤ nuclear Z + _
  linarith only [marked_column hp ha ht',h₁,h₂,h₃,h₄,h₅,nuclear_left hp.short Z,
    nuclear_right (P*B) hu,nuclear_right (P*C) hv]

end QuantumImmanantPetz
