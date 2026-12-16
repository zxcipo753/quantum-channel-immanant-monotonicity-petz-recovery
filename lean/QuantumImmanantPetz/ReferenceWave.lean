module

public import QuantumImmanantPetz.PriorAffinity

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The twisted Mellin integral acts on the right support. All complex
phases have modulus one, including the chosen extension at zero. -/

open MeasureTheory

variable {X : Type} [Fintype X] [DecidableEq X] {A S : Matrix X X ℂ}

def referenceFrame (A S : Matrix X X ℂ) (t : ℝ) :=
  modular A t * root A * modular S (-t)

theorem reference_product (ha : A.PosSemidef) (S : Matrix X X ℂ) (t : ℝ) :
    (referenceFrame A S t)ᴴ * referenceFrame A S t = rotateState S t A := by
  have h : (modular S (-t))ᴴ = modular S t := by
    by_cases hs : S.PosSemidef
    · rw [modular_star hs,neg_neg]
    · rw [modular,modular,dite_eq_right hs,dite_eq_right hs,Matrix.conjTranspose_one]
  rw [referenceFrame,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,root_star ha]
  have h' := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_conjTranspose] at h'
  rw [h,rotateState,← h']
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (modular A t)ᴴ,modular_left ha,Matrix.one_mul,
    ← Matrix.mul_assoc (root A),root_sq ha]

theorem support_switch (h : S.PosSemidef) :
    root S * invRoot S = invRoot S * root S := by
  have e : invRoot S = spectrumMatrix (basis h) (fun i => (Real.sqrt (levels h i))⁻¹) :=
    h.isHermitian.cfc_eq _
  rw [spectral_root h,e,spectrum_mul_same h,spectrum_mul_same h]
  exact congrArg (spectrumMatrix _) (funext fun _ => mul_comm _ _)

theorem support_modular (h : S.PosSemidef) (t : ℝ) :
    modular S t * (root S * invRoot S) = (root S * invRoot S) * modular S t := by
  let p := fun i => (↑(Real.sqrt (levels h i)) : ℂ)
  let q := fun i => (↑((Real.sqrt (levels h i))⁻¹) : ℂ)
  have h₁ : root S = spectralComplex h p := spectral_root h
  have h₂ : invRoot S = spectralComplex h q := h.isHermitian.cfc_eq _
  rw [h₁,h₂,modular_psd h,spectralComplex_mul h p q,
    spectralComplex_mul,spectralComplex_mul]
  exact congrArg (spectralComplex h) (funext fun _ => mul_comm _ _)

theorem reference_support (ha : A.PosSemidef) (hs : S.PosSemidef)
    (he : root S * invRoot S * root A = root A) (t : ℝ) :
    referenceFrame A S t * root S * invRoot S = referenceFrame A S t := by
  have h := congrArg Matrix.conjTranspose he
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,invRoot_star hs,root_star hs,
    root_star ha,← support_switch hs] at h
  rw [referenceFrame,Matrix.mul_assoc,Matrix.mul_assoc _ (modular S (-t)),
    support_modular hs,← Matrix.mul_assoc,Matrix.mul_assoc _ (root A),h]

def referenceWave (ha : A.PosSemidef) (hs : S.PosSemidef) (t v : ℝ) :=
  (phaseFactor t v • wave ha hs v) * invRoot S

theorem twisted_wave_integral (ha : A.PosSemidef) (hs : S.PosSemidef) (t : ℝ) :
    integrates (fun v => phaseFactor t v • wave ha hs v)
      ((rotationCoeff t : ℂ) • (referenceFrame A S t * root S)) := by
  let W := (basis ha)ᴴ * basis hs
  let p := fun i => twistedRoot t (levels ha i)
  let q := fun j => twistedRoot (-t) (levels hs j)
  let F := fun v => Matrix.of fun i j => phaseFactor t v *
    (layer (1/2) (levels ha i) (levels hs j) v : ℂ) * W i j
  let K := Matrix.of fun i j => (rotationCoeff t : ℂ) * (p i * q j) * W i j
  have hi : integrates F K := by
    intro i j
    simp only [F,K,Matrix.of_apply]
    exact ⟨(phaseFactor_int t (layer_integrable (by norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1)
      (level_nonneg ha i) (level_nonneg hs j))).mul_const _,
      by rw [integral_mul_const,layer_rotation t (level_nonneg ha i) (level_nonneg hs j)]⟩
  have e (v : ℝ) : phaseFactor t v • wave ha hs v = basis ha * F v * (basis hs)ᴴ := by
    rw [wave,← Matrix.smul_mul,← Matrix.mul_smul]
    congr 2
    ext i j
    exact (mul_assoc _ _ _).symm
  have h₁ : modular A t * root A = spectralComplex ha p := by
    rw [modular_psd ha,spectral_root ha]
    exact spectralComplex_mul ha _ (fun i => (↑(Real.sqrt (levels ha i)) : ℂ))
  have h₂ : modular S (-t) * root S = spectralComplex hs q := by
    rw [modular_psd hs,spectral_root hs]
    exact spectralComplex_mul hs _ (fun j => (↑(Real.sqrt (levels hs j)) : ℂ))
  have he : basis ha * K * (basis hs)ᴴ =
      (rotationCoeff t : ℂ) • (referenceFrame A S t * root S) := by
    rw [referenceFrame,h₁,Matrix.mul_assoc (spectralComplex ha p),h₂]
    apply coordinates_injective ha hs
    rw [frame_entry,Matrix.mul_smul,Matrix.smul_mul,spectralComplex,spectralComplex]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (basis ha)ᴴ (basis ha),basis_left,Matrix.one_mul,basis_left,
      Matrix.mul_one,← Matrix.mul_assoc (basis ha)ᴴ (basis hs)]
    ext i j
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_mul,Matrix.mul_diagonal]
    change (rotationCoeff t : ℂ) * (p i * q j) * W i j = _ * (p i * (W i j * q j))
    ring
  simp_rw [e]
  rw [← he]
  exact (hi.left (basis ha)).right (basis hs)ᴴ

theorem reference_integral (ha : A.PosSemidef) (hs : S.PosSemidef)
    (he : root S * invRoot S * root A = root A) (t : ℝ) :
    integrates (referenceWave ha hs t) ((rotationCoeff t : ℂ) • referenceFrame A S t) := by
  have h := (twisted_wave_integral ha hs t).right (invRoot S)
  rw [Matrix.smul_mul,reference_support ha hs he] at h
  exact h

def waveScalar (t v : ℝ) := phaseFactor t v * ((v^(-(1/2):ℝ) : ℝ) : ℂ)

theorem reference_wave_eq (ha : A.PosSemidef) (hs : S.PosSemidef)
    (t : ℝ) {v : ℝ} (hv : 0 < v) :
    referenceWave ha hs t v = waveScalar t v • (solution ha hs v * root S) := by
  have he : S * invRoot S = root S := by
    calc
      _ = root S * (root S * invRoot S) := by rw [← Matrix.mul_assoc,root_sq hs]
      _ = _ := by rw [support_switch hs,← Matrix.mul_assoc,inverse_root_law hs]
  rw [referenceWave,wave_eq ha hs hv,density,div_mul_cancel₀ _ hv.ne',
    show (1:ℝ)/2 - 1 = -(1/2) by norm_num,smul_smul,Matrix.smul_mul,Matrix.mul_assoc,he]
  rfl

end QuantumImmanantPetz
