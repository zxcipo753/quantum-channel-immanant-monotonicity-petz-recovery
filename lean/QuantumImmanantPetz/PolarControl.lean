module

public import QuantumImmanantPetz.RectangularPolar

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The trace cost of polar alignment and an auxiliary square root
above both marginal factors. The upper trace estimate for this auxiliary
root uses a rectangular polar factor, so no invertibility is needed. -/

variable {X Y J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype J] [DecidableEq J]

theorem polar_trace_lower (W : Matrix Y J ℂ) (L : Matrix X J ℂ) :
    (modulus W * modulus L).trace.re ≤ (modulus (L*Wᴴ)).trace.re := by
  obtain ⟨F,hF,_,ef,_⟩ := rect_polar W
  obtain ⟨G,hG,_,eg,_⟩ := rect_polar L
  obtain ⟨D,hD,hd,_,_⟩ := rect_polar (L*Wᴴ)
  have h := traceSize_test (modulus (L*Wᴴ))
    (show contractive (F*Gᴴ*D) from (hF.comp hG.adjoint).comp hD)
  rw [traceSize_positive (modulus_psd _),Matrix.trace_mul_comm,
    Matrix.mul_assoc (F*Gᴴ),hd,← Matrix.mul_assoc,Matrix.trace_mul_cycle] at h
  have hf : Wᴴ*F = modulus W := by
    have t := congrArg Matrix.conjTranspose ef
    rwa [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      (modulus_psd W).isHermitian.eq] at t
  rw [← Matrix.mul_assoc,hf,Matrix.mul_assoc,eg] at h
  exact (le_abs_self _).trans h

theorem polar_cost (W : Matrix Y J ℂ) (L : Matrix X J ℂ) {d : ℝ}
    (h : traceSize (Wᴴ*W - Lᴴ*L) ≤ d) :
    hs W + hs L - 2*(modulus (L*Wᴴ)).trace.re ≤ d := by
  obtain ⟨S,hS,he⟩ := powers_stormer (Matrix.posSemidef_conjTranspose_mul_self W)
    (Matrix.posSemidef_conjTranspose_mul_self L)
  have hu := he.trans ((le_abs_self _).trans ((traceSize_test _ hS).trans h))
  change hs (modulus W - modulus L) ≤ d at hu
  rw [hs_difference,hs,hs,(modulus_psd W).isHermitian.eq,(modulus_psd L).isHermitian.eq,
    modulus_sq,modulus_sq] at hu
  unfold hs
  linarith only [hu,polar_trace_lower W L]

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem square_order {A B : Matrix Y Y ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : (B*B-A*A).PosSemidef) : (B-A).PosSemidef := by
  have hA : 0 ≤ A*A := by
    have e := Matrix.posSemidef_conjTranspose_mul_self A
    rw [ha.isHermitian.eq] at e
    exact e.nonneg
  have hB : 0 ≤ B*B := by
    have e := Matrix.posSemidef_conjTranspose_mul_self B
    rw [hb.isHermitian.eq] at e
    exact e.nonneg
  have e := CFC.sqrt_le_sqrt (A*A) (B*B) (Matrix.le_iff.mpr h)
  rwa [(CFC.sqrt_eq_iff _ _ hA ha.nonneg).mpr rfl,
    (CFC.sqrt_eq_iff _ _ hB hb.nonneg).mpr rfl, Matrix.le_iff] at e

theorem gram_majorant {A B : Matrix J J ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (ht : A.trace.re = B.trace.re) :
    ∃ H : Matrix J J ℂ, H.PosSemidef ∧ (H-A).PosSemidef ∧ (H-B).PosSemidef ∧
      H.trace.re ≤ A.trace.re + traceSize (A-B) := by
  let T := A-B
  have hT : T.IsHermitian := ha.isHermitian.sub hb.isHermitian
  obtain ⟨S,hS,eS,hm,hp⟩ := spectral_sign hT
  have e : S*T = T*S := by
    have u := hm.isHermitian.eq
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,hT.eq,hS] at u
    exact sub_left_inj.mp u
  rw [e] at hp
  have hn : (T*S).PosSemidef := by
    have h := (hm.add hp).smul (show (0:ℂ) ≤ ((1/2:ℝ):ℂ) from Complex.zero_le_real.mpr (by norm_num))
    have he : ((1/2:ℝ):ℂ) • (T*S - T + (T*S + T)) = T*S := by
      rw [show T*S - T + (T*S + T) = T*S + T*S by abel,← two_smul ℂ,smul_smul]
      norm_num
    rwa [he] at h
  have hc : contractive S := by
    rw [contractive,hS,eS,sub_self]
    exact ⟨Matrix.PosSemidef.zero,Matrix.PosSemidef.zero⟩
  refine ⟨B+T*S,hb.add hn,?_,?_,?_⟩
  · rw [show B+T*S-A = T*S-T by unfold T; abel]
    exact hm
  · rw [add_sub_cancel_left]
    exact hn
  · rw [Matrix.trace_add,Complex.add_re,ht]
    exact add_le_add le_rfl ((le_abs_self _).trans (traceSize_test _ hc))

omit [DecidableEq Y] [DecidableEq J] in
theorem sandwich_compare (W : Matrix Y J ℂ) {A B : Matrix J J ℂ}
    (h : (B-A).PosSemidef) : (W*B*Wᴴ-W*A*Wᴴ).PosSemidef := by
  simpa only [Matrix.mul_sub,Matrix.sub_mul] using h.mul_mul_conjTranspose_same W

omit [DecidableEq X] in
theorem common_majorant (W : Matrix Y J ℂ) (L : Matrix X J ℂ) {d : ℝ}
    (ht : hs W = hs L) (hd : traceSize (Wᴴ*W-Lᴴ*L) ≤ d) :
    ∃ Z : Matrix Y Y ℂ,
      (Z-W*Wᴴ).PosSemidef ∧ (Z-modulus (L*Wᴴ)).PosSemidef ∧
        2*Z.trace.re ≤ 2*hs W + d := by
  obtain ⟨H,hH,h₁,h₂,h₃⟩ := gram_majorant (Matrix.posSemidef_conjTranspose_mul_self W)
    (Matrix.posSemidef_conjTranspose_mul_self L) ht
  let Z := modulus (root H * Wᴴ)
  have he (M : Matrix X J ℂ) :
      modulus (M*Wᴴ) * modulus (M*Wᴴ) = W*(Mᴴ*M)*Wᴴ := by
    rw [modulus_sq,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have hz : Z*Z = W*H*Wᴴ := by
    unfold Z
    rw [modulus_sq,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,root_star hH,
      ← Matrix.mul_assoc,Matrix.mul_assoc W,root_sq hH]
  refine ⟨Z,?_,?_,?_⟩
  · apply square_order (Matrix.posSemidef_self_mul_conjTranspose W) (modulus_psd _)
    rw [hz,← Matrix.mul_assoc (W*Wᴴ),Matrix.mul_assoc W Wᴴ W]
    exact sandwich_compare W h₁
  · apply square_order (modulus_psd _) (modulus_psd _)
    rw [hz,he]
    exact sandwich_compare W h₂
  · have e := modulus_trace_upper (root H) W
    have e' : hs (root H) = H.trace.re := by rw [hs,root_star hH,root_sq hH]
    rw [e'] at e
    have h₄ : H.trace.re ≤ hs W + d := h₃.trans (add_le_add le_rfl hd)
    unfold Z
    linarith only [e,h₄]

theorem polar_contraction (W : Matrix Y J ℂ) (L : Matrix X J ℂ) {d : ℝ}
    (ht : hs W = hs L) (hd : traceSize (Wᴴ*W-Lᴴ*L) ≤ d) :
    traceSize (W*Wᴴ - modulus (L*Wᴴ)) ≤ 2*d := by
  obtain ⟨Z,h₁,h₂,h₃⟩ := common_majorant W L ht hd
  have h₄ := polar_cost W L hd
  have hd₀ := (traceSize_nonneg _).trans hd
  apply traceSize_le
  intro U hu
  have e : W*Wᴴ - modulus (L*Wᴴ) = (Z-modulus (L*Wᴴ)) - (Z-W*Wᴴ) := by abel
  rw [e,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re]
  have h := (abs_sub _ _).trans (add_le_add (traceSize_test (Z-modulus (L*Wᴴ)) hu)
    (traceSize_test (Z-W*Wᴴ) hu))
  rw [traceSize_positive h₁,traceSize_positive h₂,Matrix.trace_sub,Matrix.trace_sub,
    Complex.sub_re,Complex.sub_re,Matrix.trace_mul_comm W] at h
  apply h.trans
  change _ + (Z.trace.re - hs W) ≤ _
  linarith only [h₃,h₄,ht,hd₀]

end QuantumImmanantPetz
