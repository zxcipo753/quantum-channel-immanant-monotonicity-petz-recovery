module

public import QuantumImmanantPetz.FidelityCriterion

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The initial and final defect matrices of a rectangular contraction.
The extra summand in the polar isometry absorbs the unused initial space. -/

variable {X Y J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype J] [DecidableEq J]

def shortMap (U : Matrix X Y ℂ) : Prop :=
  (1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef

theorem shortMap.adjoint {U : Matrix X Y ℂ} (hu : shortMap U) : shortMap Uᴴ := by
  rw [shortMap,Matrix.conjTranspose_conjTranspose]
  exact hu.symm

theorem shortMap.comp {U : Matrix X Y ℂ} {V : Matrix Y J ℂ}
    (hu : shortMap U) (hv : shortMap V) : shortMap (U*V) := by
  have h := (hu.1.conjTranspose_mul_mul_same V)
  have k := hv.2.mul_mul_conjTranspose_same U
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul] at h k
  have h₁ := hv.1.add h
  have h₂ := hu.2.add k
  rw [sub_add_sub_cancel] at h₁ h₂
  rw [shortMap,Matrix.conjTranspose_mul]
  simpa only [Matrix.mul_assoc] using And.intro h₁ h₂

omit [DecidableEq J] in
theorem shortMap.hs_le {U : Matrix X Y ℂ} (hu : shortMap U) (P : Matrix Y J ℂ) :
    hs (U*P) ≤ hs P := by
  have h := (hu.1.conjTranspose_mul_mul_same P).trace_nonneg
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.trace_sub,
    ← Matrix.mul_assoc Pᴴ, Matrix.mul_assoc (Pᴴ*Uᴴ)] at h
  rw [hs,Matrix.conjTranspose_mul]
  exact sub_nonneg.mp (Complex.nonneg_iff.mp h).1

theorem partial_short {D : Matrix X Y ℂ} (h : Dᴴ*D*(Dᴴ*D) = Dᴴ*D) : shortMap D := by
  have e : D*(Dᴴ*D) = D := by
    have z : Dᴴ * D * (Dᴴ*D - 1) = 0 := by
      rw [Matrix.mul_sub,h, Matrix.mul_one, sub_self]
    have z' := (Matrix.conjTranspose_mul_self_mul_eq_zero D _).mp z
    rwa [Matrix.mul_sub, Matrix.mul_one,sub_eq_zero] at z'
  have e' : D*Dᴴ*(D*Dᴴ) = D*Dᴴ := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc D Dᴴ D,e]
  constructor
  · exact projection_defect (by rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]) h
  · exact projection_defect (by rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]) e'

theorem iso_short {D : Matrix X Y ℂ} (h : Dᴴ*D = 1) : shortMap D :=
  partial_short (by rw [h,Matrix.one_mul])

def modulus (W : Matrix X Y ℂ) := root (Wᴴ*W)

omit [DecidableEq X] in
theorem modulus_psd (W : Matrix X Y ℂ) : (modulus W).PosSemidef :=
  root_psd (Matrix.posSemidef_conjTranspose_mul_self W)

omit [DecidableEq X] in
theorem modulus_sq (W : Matrix X Y ℂ) : modulus W * modulus W = Wᴴ * W :=
  root_sq (Matrix.posSemidef_conjTranspose_mul_self W)

theorem rect_polar (W : Matrix X Y ℂ) :
    ∃ D : Matrix X Y ℂ, shortMap D ∧ D*modulus W = W ∧ Dᴴ*W = modulus W ∧
      Dᴴ*D*(Dᴴ*D) = Dᴴ*D := by
  have e : Wᴴ * W = (modulus W)ᴴ * modulus W := by
    rw [(modulus_psd W).isHermitian.eq,modulus_sq]
  obtain ⟨D,h₁,h₂,h₃⟩ := align_gram (modulus W) W e
  rw [Matrix.mul_assoc,h₁] at h₂
  exact ⟨D,partial_short h₃,h₁,h₂,h₃⟩

omit [Fintype J] [DecidableEq X] [DecidableEq J] in
theorem pad_gram (A : Matrix X J ℂ) (Y : Type) [Fintype Y] :
    let B := Matrix.fromRows A (0 : Matrix Y J ℂ)
    Bᴴ * B = Aᴴ * A := by
  intro B
  unfold B
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,Matrix.fromCols_mul_fromRows,
    Matrix.mul_zero, add_zero]

theorem polar_isometry (W : Matrix X Y ℂ) :
    ∃ U : Matrix (X ⊕ Y) Y ℂ, Uᴴ * U = 1 ∧ U * modulus W = Matrix.fromRows W (0 : Matrix Y Y ℂ) := by
  obtain ⟨D,_,hd,he,hp⟩ := rect_polar W
  let Q := 1-Dᴴ*D
  have hq : Qᴴ * Q = Q := by
    unfold Q
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,hp,sub_self,sub_zero]
  refine ⟨Matrix.fromRows D Q,?_,?_⟩
  · rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,Matrix.fromCols_mul_fromRows,hq]
    unfold Q
    abel
  · rw [Matrix.fromRows_mul,hd]
    unfold Q
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hd,he,sub_self]

omit [DecidableEq X] [DecidableEq Y] in
theorem hs_difference (M N : Matrix X Y ℂ) :
    hs (M-N) = hs M + hs N - 2*(Mᴴ*N).trace.re := by
  have e : (Nᴴ*M).trace.re = (Mᴴ*N).trace.re := by
    rw [← Complex.conj_re (Mᴴ*N).trace,← Complex.star_def,← Matrix.trace_conjTranspose,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simp only [hs,Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,
    Complex.sub_re,e]
  ring

omit [DecidableEq J] in
theorem modulus_trace_upper (A : Matrix X J ℂ) (B : Matrix Y J ℂ) :
    2*(modulus (A*Bᴴ)).trace.re ≤ hs A + hs B := by
  obtain ⟨D,hD,_,e,_⟩ := rect_polar (A*Bᴴ)
  have h := hs_nonneg (D*B-A)
  rw [hs_difference,Matrix.conjTranspose_mul,Matrix.mul_assoc Bᴴ,
    Matrix.trace_mul_comm Bᴴ,Matrix.mul_assoc Dᴴ,e] at h
  have k := hD.hs_le B
  linarith only [h,k]

end QuantumImmanantPetz
