module

public import QuantumImmanantPetz.Nuclear

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X]
    {P A B : Matrix X X ℂ}

structure OrthoCut (P : Matrix X X ℂ) : Prop where
  herm : Pᴴ = P
  idem : P*P = P

omit [DecidableEq X] in
theorem OrthoCut.psd (hp : OrthoCut P) : P.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self P
  rwa [hp.herm,hp.idem] at h

theorem OrthoCut.compl (hp : OrthoCut P) : OrthoCut (1-P) := by
  constructor
  · rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hp.herm]
  · rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hp.idem,sub_self,sub_zero]

theorem OrthoCut.short (hp : OrthoCut P) : shortMap P :=
  partial_short (by rw [hp.herm,hp.idem,hp.idem])

theorem positive_cut (ha : A.IsHermitian) :
    ∃ P : Matrix X X ℂ, OrthoCut P ∧ (P*A).PosSemidef ∧ (-(A*(1-P))).PosSemidef ∧
      A*P = P*A := by
  obtain ⟨S,hS,hs₂,h₁,h₂⟩ := spectral_sign ha
  let Q := ((1/2:ℝ):ℂ) • (1+S)
  have hq : Q+Q = 1+S := by
    unfold Q
    rw [← add_smul,← Complex.ofReal_add,show (1:ℝ)/2+1/2=1 by norm_num,Complex.ofReal_one,one_smul]
  have hq' : Qᴴ = Q := by
    unfold Q
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_add,Matrix.conjTranspose_one,hS,
      Complex.star_def,Complex.conj_ofReal]
  have hi : Q*Q = Q := by
    have he : (1+S)*(1+S) = (1+S)+(1+S) := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,Matrix.mul_one,hs₂,add_comm S]
    unfold Q
    rw [Matrix.smul_mul,Matrix.mul_smul,he,smul_add]
    change ((1/2:ℝ):ℂ) • (Q+Q) = _
    rw [hq]
  have hl : (Q*A).PosSemidef := by
    have e : Q*A = ((1/2:ℝ):ℂ) • (S*A+A) := by
      unfold Q
      rw [Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,add_comm A]
    rw [e]
    exact h₂.smul (Complex.zero_le_real.mpr (by norm_num))
  have hr : (-(A*(1-Q))).PosSemidef := by
    have e : -(A*(1-Q)) = ((1/2:ℝ):ℂ) • (A*S-A) := by
      have ht : -(1-Q) = ((1/2:ℝ):ℂ) • (S-1) := by
        have e : ((1/2:ℝ):ℂ) • (1 : Matrix X X ℂ) + ((1/2:ℝ):ℂ) • 1 = 1 := by
          rw [← add_smul,← Complex.ofReal_add,show (1:ℝ)/2+1/2=1 by norm_num,
            Complex.ofReal_one,one_smul]
        rw [neg_sub]
        conv => lhs; rhs; rw [← e]
        unfold Q
        rw [smul_add,smul_sub]
        abel
      rw [← Matrix.mul_neg,ht,Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one]
    rw [e]
    exact h₁.smul (Complex.zero_le_real.mpr (by norm_num))
  have hc := hl.isHermitian.eq
  rw [Matrix.conjTranspose_mul,ha.eq,hq'] at hc
  exact ⟨Q,⟨hq',hi⟩,hl,hr,hc⟩

theorem split_roots (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ∃ P : Matrix X X ℂ, OrthoCut P ∧
      ((1-P)*(A*A)).trace.re + (P*(B*B)).trace.re ≤ (A*B).trace.re := by
  obtain ⟨P,hp,hl,hr,_⟩ := positive_cut (ha.isHermitian.sub hb.isHermitian)
  have h := trace_positive_pair hb hl
  have k := trace_positive_pair ha hr
  rw [← Matrix.mul_assoc, Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_mul_cycle,
    Matrix.trace_mul_cycle B P B,Matrix.trace_mul_comm (B*B),Complex.sub_re] at h
  have hk : (A * -((A - B) * (1 - P))).trace =
      ((1 - P) * (A * B)).trace - ((1 - P) * (A * A)).trace := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.trace_neg,
      Matrix.trace_mul_comm (A * (A - B)) (1 - P), Matrix.mul_sub A, Matrix.mul_sub (1 - P),
      Matrix.trace_sub, neg_sub]
  rw [hk, Complex.sub_re, Matrix.sub_mul (1 : Matrix X X ℂ) P (A * B), Matrix.one_mul,
    Matrix.trace_sub, Complex.sub_re] at k
  rw [Matrix.trace_mul_comm (A * B) P] at h
  exact ⟨P,hp,by linarith only [h,k]⟩

end QuantumImmanantPetz
