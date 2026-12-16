module

public import QuantumImmanantPetz.LocalTrace

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {J : Type} [Fintype J] [DecidableEq J]
  {P L H : Matrix J J ℂ} {η : ℝ}

def compressBy (P A : Matrix J J ℂ) := P*A*P

def quadExcess (L H : Matrix J J ℂ) := L*L + L*H + H*L

structure Window (P L H : Matrix J J ℂ) (η : ℝ) : Prop extends OrthoCut P where
  left : (P*(L-(η:ℂ) • H)).PosSemidef
  right : (-((L-(η:ℂ) • H)*(1-P))).PosSemidef
  commute : (L-(η:ℂ) • H)*P = P*(L-(η:ℂ) • H)

theorem window_exists (hl : L.PosSemidef) (hh : H.PosSemidef) (η : ℝ) :
    ∃ P : Matrix J J ℂ, Window P L H η := by
  have h : (L-(η:ℂ) • H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,hl.isHermitian.eq,
      hh.isHermitian.eq,Complex.star_def,Complex.conj_ofReal]
  obtain ⟨Q,hq,ha,hb,hc⟩ := positive_cut h
  exact ⟨Q,hq,ha,hb,hc⟩

omit [DecidableEq J] in
theorem OrthoCut.compress (hp : OrthoCut P) (hl : L.PosSemidef) :
    (compressBy P L).PosSemidef := by
  simpa only [compressBy,hp.herm] using hl.mul_mul_conjTranspose_same P

theorem OrthoCut.cost (hp : OrthoCut P) (hl : L.PosSemidef) :
    (compressBy P L).trace.re ≤ L.trace.re := by
  have e := trace_positive_pair hp.compl.psd hl
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,Complex.sub_re] at e
  rw [compressBy,Matrix.trace_mul_cycle,hp.idem]
  exact sub_nonneg.mp e

theorem Window.dominates (hp : Window P L H η) :
    (compressBy P L - (η:ℂ) • compressBy P H).PosSemidef := by
  have h : P*(L-(η:ℂ) • H)*P = P*(L-(η:ℂ) • H) := by
    rw [Matrix.mul_assoc,hp.commute,← Matrix.mul_assoc,hp.idem]
  have e : (P*(L-(η:ℂ) • H)*P).PosSemidef := by rw [h]; exact hp.left
  rwa [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] at e

theorem Window.cross (hp : Window P L H η) :
    (1-P)*L*P = (η:ℂ) • ((1-P)*H*P) := by
  have e : (1-P)*(L-(η:ℂ) • H)*P = 0 := by
    rw [Matrix.mul_assoc,hp.commute,← Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,
      hp.idem,sub_self,Matrix.zero_mul]
  rwa [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,sub_eq_zero] at e

theorem Window.column (hp : Window P L H η) (hl : L.PosSemidef) (hh : H.PosSemidef)
    (hη : 0 ≤ η) :
    η*nuclear (H*P) ≤ 2*L.trace.re := by
  have ht := trace_re_mono hp.dominates
  rw [Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul] at ht
  have e : (η:ℂ) • (H*P) = (η:ℂ) • compressBy P H + (1-P)*L*P := by
    rw [hp.cross,← smul_add,compressBy,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul]
    abel
  have h₁ := nuclear_add ((η:ℂ) • compressBy P H) ((1-P)*L*P)
  rw [← e,nuclear_square,nuclear_square,traceSize_scale _ hη,traceSize_scale _ hη,
    traceSize_positive (hp.toOrthoCut.compress hh),← nuclear_square] at h₁
  have h₂ := (nuclear_right ((1-P)*L) hp.toOrthoCut.short).trans
    (nuclear_left hp.toOrthoCut.compl.short L)
  rw [nuclear_square L,traceSize_positive hl] at h₂
  linarith only [h₁,h₂,ht,hp.toOrthoCut.cost hl]

theorem split_compression (hp : OrthoCut P) (hl : L.PosSemidef) (B : Matrix J J ℂ) :
    compressBy P (L*B) =
      compressBy P L * compressBy P B + ((1-P)*L*P)ᴴ*((1-P)*B*P) := by
  have he : ((1-P)*L*P)ᴴ*((1-P)*B*P) = P*L*((1-P)*(1-P))*B*P := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hp.herm,hp.compl.herm,hl.isHermitian.eq]
    simp only [Matrix.mul_assoc]
  rw [he,hp.compl.idem,compressBy,compressBy,compressBy, Matrix.mul_sub (P*L),Matrix.mul_one,
    Matrix.sub_mul,Matrix.sub_mul]
  have e : P*L*P*(P*B*P) = P*L*P*B*P := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (P*L),hp.idem]
  rw [e,Matrix.mul_assoc P L B]
  abel

theorem Window.excess (hp : Window P L H η) (hl : L.PosSemidef) (hh : H.PosSemidef)
    (hη : 0 ≤ η) :
    (compressBy P (quadExcess L H) -
      quadExcess (compressBy P L) (compressBy P H)).PosSemidef := by
  let N := (1-P)*H*P
  have e : compressBy P (quadExcess L H) =
      compressBy P (L*L) + compressBy P (L*H) + compressBy P (H*L) := by
    simp only [compressBy,quadExcess,Matrix.mul_add,Matrix.add_mul]
  rw [e,split_compression hp.toOrthoCut hl,split_compression hp.toOrthoCut hl,
    split_compression hp.toOrthoCut hh,hp.cross]
  have h₁ : ((η:ℂ) • N)ᴴ*((η:ℂ) • N) = ((η:ℂ)*(η:ℂ)) • (Nᴴ*N) := by
    rw [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul]
  have h₂ : ((η:ℂ) • N)ᴴ*N = (η:ℂ) • (Nᴴ*N) := by
    rw [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul]
  rw [h₁,h₂,Matrix.mul_smul]
  have hn := Matrix.posSemidef_conjTranspose_mul_self N
  have hs := Complex.zero_le_real.mpr hη
  convert ((hn.smul (mul_nonneg hs hs)).add (hn.smul hs)).add (hn.smul hs) using 1
  unfold quadExcess N
  abel

end QuantumImmanantPetz
