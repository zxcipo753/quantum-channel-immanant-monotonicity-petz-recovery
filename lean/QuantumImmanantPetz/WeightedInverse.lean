module

public import QuantumImmanantPetz.ChargedTransfer
public import QuantumImmanantPetz.MixtureSupport

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! A weighted inverse on a possibly singular support. -/

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A B Z : Matrix X X ℂ}

omit [DecidableEq X] in
theorem psd_trace_re (ha : A.PosSemidef) : 0 ≤ A.trace.re :=
  (Complex.nonneg_iff.mp ha.trace_nonneg).1

omit [DecidableEq X] in
theorem trace_re_mono (h : (B-A).PosSemidef) : A.trace.re ≤ B.trace.re := by
  have he := psd_trace_re h
  rwa [Matrix.trace_sub,Complex.sub_re,sub_nonneg] at he

omit [Fintype X] [DecidableEq X] in
theorem psd_trans {C : Matrix X X ℂ} (h : (B-A).PosSemidef) (k : (C-B).PosSemidef) :
    (C-A).PosSemidef := by
  have e := k.add h
  rwa [sub_add_sub_cancel] at e

theorem invRoot_comm (hz : Z.PosSemidef) : invRoot Z * root Z = root Z * invRoot Z := by
  have h : invRoot Z = spectrumMatrix (basis hz) (fun i => (Real.sqrt (levels hz i))⁻¹) :=
    hz.isHermitian.cfc_eq _
  rw [h,spectral_root hz,spectrum_mul_same hz,spectrum_mul_same hz]
  exact congrArg (spectrumMatrix (basis hz)) (funext fun _ => mul_comm _ _)

theorem inverse_score (hz : Z.PosSemidef) :
    invRoot Z * invRoot Z * Z = scoreMatrix Z Z := by
  calc
    _ = invRoot Z * invRoot Z * (root Z * root Z) := by rw [root_sq hz]
    _ = _ := by
      rw [← Matrix.mul_assoc,Matrix.mul_assoc (invRoot Z),invRoot_comm hz,
        Matrix.mul_assoc (invRoot Z),inverse_root_law hz,invRoot_comm hz,score_self hz]

theorem score_compl (hz : Z.PosSemidef) : OrthoCut (1-scoreMatrix Z Z) :=
  (show OrthoCut (scoreMatrix Z Z) from
    ⟨(score_psd hz hz).isHermitian.eq,score_projection hz⟩).compl

theorem score_zero (hz : Z.PosSemidef) : (1-scoreMatrix Z Z)*Z = 0 := by
  have h : (1-scoreMatrix Z Z)*root Z = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,score_self hz,inverse_root_law hz,sub_self]
  calc
    (1 - scoreMatrix Z Z) * Z = (1 - scoreMatrix Z Z) * (root Z * root Z) := by rw [root_sq hz]
    _ = 0 := by rw [← Matrix.mul_assoc, h, Matrix.zero_mul]

theorem weighted_trace (hz : Z.PosSemidef) (ha : A.PosSemidef)
    {s : ℝ} (hs : 0 < s) (h : (Z-(s:ℂ) • A).PosSemidef) :
    (invRoot Z*invRoot Z*Z*A).trace.re = A.trace.re := by
  have he := trace_positive_pair (score_compl hz).psd h
  rw [Matrix.mul_sub,score_zero hz,zero_sub,Matrix.mul_smul,Matrix.trace_neg,
    Matrix.trace_smul,smul_eq_mul,Complex.neg_re,Complex.re_ofReal_mul] at he
  have k := trace_positive_pair (score_compl hz).psd ha
  have hh : ((1-scoreMatrix Z Z)*A).trace.re = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (neg_nonneg.mp he) hs) k
  rwa [Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,Complex.sub_re,sub_eq_zero,eq_comm,
    ← inverse_score hz] at hh

theorem score_bound (hz : Z.PosSemidef) {s : ℝ} (h : (Z-(s:ℂ) • A).PosSemidef) :
    (1 - (s:ℂ) • (invRoot Z * A * invRoot Z)).PosSemidef := by
  have e := h.mul_mul_conjTranspose_same (invRoot Z)
  rw [invRoot_star hz,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] at e
  exact psd_trans e (score_compl hz).psd

theorem defect_flip (M : Matrix Y X ℂ) {s : ℝ} (hs : 0 ≤ s)
    (h : (1 - (s:ℂ) • (Mᴴ*M)).PosSemidef) :
    (1 - (s:ℂ) • (M*Mᴴ)).PosSemidef := by
  let Q := 1 - (s:ℂ) • (M*Mᴴ)
  have hq : Qᴴ = Q := by
    unfold Q
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Complex.star_def,Complex.conj_ofReal]
  have he := (Matrix.posSemidef_conjTranspose_mul_self Q).add
    ((h.mul_mul_conjTranspose_same M).smul (Complex.zero_le_real.mpr hs))
  rw [hq] at he
  have e : Q * Q + (s:ℂ) • (M * (1 - (s:ℂ) • (Mᴴ*M)) * Mᴴ) = Q := by
    unfold Q
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,
      Matrix.mul_smul,smul_sub,Matrix.mul_assoc]
    abel
  rwa [e] at he

theorem weighted_square (hz : Z.PosSemidef) (ha : A.PosSemidef)
    {s : ℝ} (hs : 0 ≤ s) (h : (Z-(s:ℂ) • A).PosSemidef) :
    s * (invRoot Z*invRoot Z*(A*A)).trace.re ≤ A.trace.re := by
  let W := invRoot Z
  have hw : Wᴴ = W := invRoot_star hz
  have e : ((root A*W)ᴴ*(root A*W)) = W*A*W := by
    rw [Matrix.conjTranspose_mul,hw,root_star ha,← Matrix.mul_assoc,
      Matrix.mul_assoc W,root_sq ha]
  have h₁ := defect_flip (root A*W) hs (by rw [e]; exact score_bound hz h)
  have h₂ := trace_positive_pair ha h₁
  have hh : (A*(root A*W*(root A*W)ᴴ)).trace = (W*W*(A*A)).trace := by
    have hc : root A*A = A*root A := by
      conv => lhs; rhs; rw [← root_sq ha]
      rw [← Matrix.mul_assoc,root_sq ha]
    have he : A*(root A*W*(root A*W)ᴴ) = A*root A*(W*W)*root A := by
      rw [Matrix.conjTranspose_mul,hw,root_star ha]
      simp only [Matrix.mul_assoc]
    rw [he,Matrix.trace_mul_cycle,← hc,← Matrix.mul_assoc (root A) (root A) A,root_sq ha,
      Matrix.trace_mul_comm]
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,
    smul_eq_mul,hh,Complex.sub_re,Complex.re_ofReal_mul] at h₂
  exact sub_nonneg.mp h₂

end QuantumImmanantPetz
