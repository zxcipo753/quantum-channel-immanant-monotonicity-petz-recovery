module

public import QuantumImmanantPetz.SpectralCut

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! If a test sees little of the square of a sum of positive
operators, it sees little of the square of each summand. Squaring
the Loewner inequality directly would require commutativity. -/

variable {X : Type} [Fintype X] [DecidableEq X]
    {P A B : Matrix X X ℂ}

omit [DecidableEq X] in
theorem pos_square_mono (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hd : (B-A).PosSemidef) : (A*A).trace.re ≤ (B*B).trace.re := by
  have h := trace_positive_pair ha hd
  have k := trace_positive_pair hb hd
  rw [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re] at h k
  rw [Matrix.trace_mul_comm B A] at k
  linarith only [h,k]

theorem cut_loss (hp : OrthoCut P) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hd : (B-A).PosSemidef) (ht : (A*A).trace.re = 1) :
    (P*(A*A)).trace.re ^ 2 ≤ (P*(B*B)).trace.re := by
  let R := root A
  have hr : Rᴴ = R := root_star ha
  have hh : R*R = A := root_sq ha
  have h := hs_pair (R*P*R) A
  have he : (R*P*R)ᴴ = R*P*R := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hr,hp.herm,Matrix.mul_assoc]
  have hu : ((R*P*R)*A).trace = (P*(A*A)).trace := by
    rw [← hh,Matrix.mul_assoc R P, Matrix.mul_assoc R,
      Matrix.trace_mul_comm R]
    simp only [Matrix.mul_assoc]
  have hv : (R*P*R*(R*P*R)).trace = ((P*A*P)*(P*A*P)).trace := by
    rw [Matrix.mul_assoc R P, Matrix.mul_assoc R, Matrix.trace_mul_comm R]
    rw [← Matrix.mul_assoc (P*A*P) (P*A) P,Matrix.trace_mul_cycle (P*A*P) (P*A) P]
    simp only [Matrix.mul_assoc]
    rw [hh,← Matrix.mul_assoc R R,hh,← Matrix.mul_assoc P P,hp.idem,← Matrix.mul_assoc P P,hp.idem]
  rw [hs,hs,he,ha.isHermitian.eq,hu,hv,ht,mul_one] at h
  have h₁ := ha.mul_mul_conjTranspose_same P
  have h₂ := hb.mul_mul_conjTranspose_same P
  have h₃ := hd.mul_mul_conjTranspose_same P
  rw [hp.herm] at h₁ h₂ h₃
  rw [Matrix.mul_sub,Matrix.sub_mul] at h₃
  apply h.trans
  apply (pos_square_mono h₁ h₂ h₃).trans
  have h₄ := hp.short.hs_le (B*P)
  rw [← Matrix.mul_assoc,hs,hs,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul,hp.herm,hb.isHermitian.eq,← Matrix.mul_assoc P B P] at h₄
  have e : (P*B*(B*P)).trace = (P*(B*B)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle,← Matrix.mul_assoc P P,hp.idem,
      Matrix.mul_assoc]
  rwa [e] at h₄

theorem nuclear_cut_sq (hp : OrthoCut P) (ha : A.PosSemidef) (ht : A.trace.re = 1) :
    nuclear (P*A) ^ 2 ≤ (P*A).trace.re := by
  obtain ⟨T,hT,_,he⟩ := nuclear_attain (P*A)
  have h := dual_pair ha Tᴴ P
  have h₁ : charge A Tᴴ ≤ A.trace.re := charge_le_trace ha hT.adjoint.1
  have h₂ : charge A P = (P*A).trace.re := by
    rw [charge,hp.herm,hp.idem,Matrix.trace_mul_comm]
  rw [Matrix.conjTranspose_conjTranspose,he] at h
  have k := mul_le_mul_of_nonneg_right h₁ (charge_nonneg ha P)
  rw [ht,one_mul,h₂] at k
  rw [h₂] at h
  exact h.trans k

theorem nuclear_cut_four (hp : OrthoCut P) (ha : A.PosSemidef) (ht : A.trace.re = 1)
    (hb : B.PosSemidef) (hd : (B - root A).PosSemidef) :
    nuclear (P*A) ^ 4 ≤ (P*(B*B)).trace.re := by
  have h := cut_loss hp (root_psd ha) hb hd (by rw [root_sq ha,ht])
  rw [root_sq ha] at h
  rw [show 4 = 2*2 from rfl,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (nuclear_cut_sq hp ha ht) 2).trans h

variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem marked_column (hp : OrthoCut P) (ha : A.PosSemidef)
    {T : Matrix X Y ℂ} (ht : shortMap T) :
    nuclear (A*T) ≤ nuclear (P*(A*T)) + ((1-P)*A).trace.re := by
  obtain ⟨D,hD,he,_⟩ := nuclear_attain (A*T)ᴴ
  let R := modulus (A*T)ᴴ
  have hd : A*T*Dᴴ = R := by
    have h := congrArg Matrix.conjTranspose he
    rwa [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      (modulus_psd _).isHermitian.eq] at h
  have h := nuclear_test (P*(A*T)) hD.adjoint
  rw [Matrix.mul_assoc,hd] at h
  have k := trace_positive_pair hp.compl.psd (short_majorant ha ht)
  change 0 ≤ ((1-P)*(A-R)).trace.re at k
  rw [Matrix.mul_sub, Matrix.trace_sub,Complex.sub_re,Matrix.sub_mul (1 : Matrix X X ℂ) P R,
    Matrix.one_mul,Matrix.trace_sub,Complex.sub_re] at k
  rw [← nuclear_star (A*T)]
  change R.trace.re ≤ _
  linarith only [k,(le_abs_self _).trans h]

end QuantumImmanantPetz
