module

public import QuantumImmanantPetz.IntegralBounds
public import QuantumImmanantPetz.Recovery

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! A finite-dimensional proof of the Powers–Størmer estimate.
The sign is chosen to be positive on the kernel. -/

variable {J : Type} [Fintype J] [DecidableEq J] {A B : Matrix J J ℂ}

theorem spectrum_pos (U : Matrix J J ℂ) (p : J → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (spectrumMatrix U p).PosSemidef :=
  (Matrix.posSemidef_diagonal_iff.mpr
    (show 0 ≤ fun i => (p i : ℂ) from fun i => Complex.zero_le_real.mpr (hp i))).mul_mul_conjTranspose_same U

theorem root_psd (ha : A.PosSemidef) : (root A).PosSemidef := by
  rw [spectral_root ha]
  exact spectrum_pos _ _ fun _ => Real.sqrt_nonneg _

theorem trace_positive_pair (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (A*B).trace.re := by
  have h := (hb.mul_mul_conjTranspose_same (root A)).trace_nonneg
  rw [Matrix.trace_mul_cycle, root_star ha, root_sq ha] at h
  exact (Complex.nonneg_iff.mp h).1

theorem spectral_sign {T : Matrix J J ℂ} (ht : T.IsHermitian) :
    ∃ S : Matrix J J ℂ, Sᴴ = S ∧ S*S = 1 ∧
      (T*S - T).PosSemidef ∧ (S*T + T).PosSemidef := by
  let U := ht.eigenvectorUnitary.val
  let d := ht.eigenvalues
  let s := fun i => if 0 ≤ d i then (1:ℝ) else -1
  have hl : Uᴴ * U = 1 := Unitary.coe_star_mul_self ht.eigenvectorUnitary
  have hr : U * Uᴴ = 1 := Unitary.coe_mul_star_self ht.eigenvectorUnitary
  have hd : spectrumMatrix U d = T := ht.spectral_theorem.symm
  have hm (p q : J → ℝ) : spectrumMatrix U p * spectrumMatrix U q =
      spectrumMatrix U (fun i => p i * q i) := by
    unfold spectrumMatrix
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hl, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
      Matrix.diagonal_mul_diagonal]
    simp only [Complex.ofReal_mul]
  have ss (i : J) : s i * s i = 1 := by unfold s; split <;> norm_num
  refine ⟨spectrumMatrix U s, spectrum_star _ _, ?_, ?_, ?_⟩
  · rw [hm]
    simp only [ss, spectrumMatrix, Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one, hr]
  · rw [← hd, hm]
    have h : spectrumMatrix U (fun i => d i * s i) - spectrumMatrix U d =
        spectrumMatrix U (fun i => d i * s i - d i) := by
      unfold spectrumMatrix
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
      simp only [Complex.ofReal_sub]
    rw [h]
    apply spectrum_pos
    intro i
    unfold s
    split <;> linarith
  · rw [← hd, hm]
    have h : spectrumMatrix U (fun i => s i * d i) + spectrumMatrix U d =
        spectrumMatrix U (fun i => s i * d i + d i) := by
      unfold spectrumMatrix
      rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
      simp only [Complex.ofReal_add]
    rw [h]
    apply spectrum_pos
    intro i
    unfold s
    split <;> linarith

theorem powers_stormer (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ∃ S : Matrix J J ℂ, contractive S ∧ hs (root A - root B) ≤ ((A-B)*S).trace.re := by
  let T := root A - root B
  have hT : Tᴴ = T := by
    unfold T
    rw [Matrix.conjTranspose_sub, root_star ha, root_star hb]
  obtain ⟨S, hS, hsS, h₁, h₂⟩ := spectral_sign (show T.IsHermitian from hT)
  refine ⟨S, ?_, ?_⟩
  · rw [contractive, hS, hsS, sub_self]
    exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩
  have hl := trace_positive_pair (root_psd ha) h₁
  have hr := trace_positive_pair (root_psd hb) h₂
  have he : A-B = root A*T + T*root B := by
    unfold T
    rw [Matrix.mul_sub, Matrix.sub_mul, root_sq ha, root_sq hb]
    abel
  change hs T ≤ _
  rw [hs, hT, he, Matrix.add_mul, Matrix.trace_add, Complex.add_re,
    Matrix.trace_mul_cycle T, Matrix.trace_mul_cycle S, Matrix.mul_assoc (root A),
    Matrix.mul_assoc (root B)]
  have e : T * T = root A*T - root B*T := Matrix.sub_mul _ _ _
  rw [e, Matrix.trace_sub, Complex.sub_re]
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hl
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re] at hr
  linarith only [hl,hr]

end QuantumImmanantPetz
