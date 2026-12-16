module

public import QuantumImmanantPetz.Equality

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

open MeasureTheory

/-! The matrix integral is taken one entry at a time. Its closure under
constant left and right multiplication uses only finite sums. -/

variable {X Y E D : Type}

def integrates (F : ℝ → Matrix X Y ℂ) (M : Matrix X Y ℂ) : Prop :=
  ∀ i j, IntegrableOn (fun t => F t i j) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0:ℝ), F t i j) = M i j

variable {F G : ℝ → Matrix X Y ℂ} {M N : Matrix X Y ℂ}

theorem integrates.unique (hf : integrates F M) (hg : integrates G N)
    (h : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0:ℝ))), F t = G t) : M = N := by
  ext i j
  rw [← (hf i j).2, ← (hg i j).2]
  exact integral_congr_ae (h.mono fun _ e => congrFun (congrFun e i) j)

theorem integrates.left [Fintype X] (hf : integrates F M) (L : Matrix D X ℂ) :
    integrates (fun t => L * F t) (L*M) := by
  intro i j
  simp only [Matrix.mul_apply]
  have h (k : X) : IntegrableOn (fun t => L i k * F t k j) (Set.Ioi 0) :=
    (hf k j).1.const_mul _
  constructor
  · exact integrable_finsetSum _ fun k _ => h k
  · rw [integral_finsetSum univ (f := fun k t => L i k * F t k j) (fun k _ => h k)]
    exact sum_congr rfl fun k _ => by rw [integral_const_mul, (hf k j).2]

theorem integrates.right [Fintype Y] (hf : integrates F M) (L : Matrix Y D ℂ) :
    integrates (fun t => F t * L) (M*L) := by
  intro i j
  simp only [Matrix.mul_apply]
  have h (k : Y) : IntegrableOn (fun t => F t i k * L k j) (Set.Ioi 0) :=
    (hf i k).1.mul_const _
  constructor
  · exact integrable_finsetSum _ fun k _ => h k
  · rw [integral_finsetSum univ (f := fun k t => F t i k * L k j) (fun k _ => h k)]
    exact sum_congr rfl fun k _ => by rw [integral_mul_const, (hf i k).2]

theorem integrates.push [Fintype X] [Fintype E] {F : ℝ → Matrix X X ℂ} {M : Matrix X X ℂ}
    (hf : integrates F M) (V : E → Matrix Y X ℂ) :
    integrates (fun t => QuantumImmanantPetz.push V (F t)) (QuantumImmanantPetz.push V M) := by
  intro i j
  simp only [QuantumImmanantPetz.push, Matrix.sum_apply]
  have h (e : E) := ((hf.left (V e)).right (V e)ᴴ) i j
  constructor
  · exact integrable_finsetSum _ fun e _ => (h e).1
  · rw [integral_finsetSum univ (f := fun e t => (V e * F t * (V e)ᴴ) i j)
      (fun e _ => (h e).1)]
    exact sum_congr rfl fun e _ => (h e).2

variable [Fintype X] [DecidableEq X] {A B : Matrix X X ℂ}

def wave (ha : A.PosSemidef) (hb : B.PosSemidef) (t : ℝ) : Matrix X X ℂ :=
  basis ha * Matrix.of (fun i j =>
    (layer (1/2) (levels ha i) (levels hb j) t : ℂ) *
      ((basis ha)ᴴ * basis hb) i j) * (basis hb)ᴴ

theorem coordinates_injective (ha : A.PosSemidef) (hb : B.PosSemidef)
    {L R : Matrix X X ℂ} (h : (basis ha)ᴴ * L * basis hb = (basis ha)ᴴ * R * basis hb) :
    L = R := by
  have e (M : Matrix X X ℂ) :
      basis ha * ((basis ha)ᴴ * M * basis hb) * (basis hb)ᴴ = M := by
    rw [← Matrix.mul_assoc (basis ha) ((basis ha)ᴴ * M),
      ← Matrix.mul_assoc (basis ha) (basis ha)ᴴ, basis_right, Matrix.one_mul,
      Matrix.mul_assoc M, basis_right, Matrix.mul_one]
  exact ((e L).symm.trans (congrArg (fun W => basis ha * W * (basis hb)ᴴ) h)).trans (e R)

theorem frame_entry (ha : A.PosSemidef) (hb : B.PosSemidef) (L : Matrix X X ℂ) :
    (basis ha)ᴴ * (basis ha * L * (basis hb)ᴴ) * basis hb = L := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, basis_left, Matrix.one_mul,
    Matrix.mul_assoc, basis_left, Matrix.mul_one]

theorem levels_right (hb : B.PosSemidef) :
    B * basis hb = basis hb * Matrix.diagonal (fun j => (levels hb j : ℂ)) := by
  have h := congrArg (fun M : Matrix X X ℂ => M * basis hb) (diagonalize hb)
  change spectrumMatrix (basis hb) (levels hb) * basis hb = _ at h
  rw [spectrumMatrix, Matrix.mul_assoc, basis_left, Matrix.mul_one] at h
  exact h.symm

theorem wave_eq (ha : A.PosSemidef) (hb : B.PosSemidef) {t : ℝ} (ht : 0 < t) :
    wave ha hb t = ((density (1/2) t * t : ℝ) : ℂ) • (solution ha hb t * B) := by
  apply coordinates_injective ha hb
  rw [wave, frame_entry, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ B, levels_right, ← Matrix.mul_assoc, solution_coords]
  ext i j
  rw [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.of_apply,
    layer_eq (by norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1) (level_nonneg ha i) (level_nonneg hb j) ht,
    harmonic, solveEntry]
  push_cast
  ring

theorem wave_integral (ha : A.PosSemidef) (hb : B.PosSemidef) :
    integrates (wave ha hb) ((mellin (1/2) : ℂ) • (root A * root B)) := by
  let W := (basis ha)ᴴ * basis hb
  let K := Matrix.of fun i j => ((ker (1/2) (levels ha i) (levels hb j) * mellin (1/2) : ℝ) : ℂ) *
    W i j
  have hh : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  have hf : integrates (fun t => Matrix.of fun i j =>
      (layer (1/2) (levels ha i) (levels hb j) t : ℂ) * W i j) K := by
    intro i j
    simp only [K, Matrix.of_apply]
    constructor
    · exact (layer_integrable hh (level_nonneg ha i) (level_nonneg hb j)).ofReal.mul_const _
    · rw [integral_mul_const, integral_complex_ofReal, layer_integral hh
        (level_nonneg ha i) (level_nonneg hb j)]
  have he : basis ha * K * (basis hb)ᴴ = (mellin (1/2) : ℂ) • (root A * root B) := by
    apply coordinates_injective ha hb
    rw [frame_entry, Matrix.mul_smul, Matrix.smul_mul, spectral_root ha, spectral_root hb,
      spectrumMatrix, spectrumMatrix]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (basis ha)ᴴ (basis ha), basis_left, Matrix.one_mul, basis_left,
      Matrix.mul_one, ← Matrix.mul_assoc (basis ha)ᴴ (basis hb)]
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, Matrix.mul_diagonal]
    unfold K W
    rw [Matrix.of_apply, ker, show (1:ℝ)-1/2 = 1/2 by norm_num,
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    push_cast
    ring
  rw [← he]
  exact (hf.left (basis ha)).right (basis hb)ᴴ

omit [DecidableEq X] in
theorem push_smul [Fintype E] (V : E → Matrix Y X ℂ) (A : Matrix X X ℂ) (c : ℂ) :
    push V (c • A) = c • push V A := by
  simp only [push, Matrix.mul_smul, Matrix.smul_mul, smul_sum]

theorem root_transfer [Fintype Y] [DecidableEq Y] [Fintype E] {V : E → Matrix Y X ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hv : TP V) {a : ℝ}
    (h : a ∈ Set.Ioo (0 : ℝ) 1) (he : qOverlap a A B = qOverlap a (push V A) (push V B)) :
    root (push V A) * root (push V B) = push V (root A * root B) := by
  have e : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0:ℝ))),
      wave (push_psd V ha) (push_psd V hb) t = push V (wave ha hb t) := by
    filter_upwards [test_equality_ae ha hb hv h he, ae_restrict_mem (μ := volume)
      measurableSet_Ioi] with t ht hpos
    change 0 < t at hpos
    rw [wave_eq _ _ hpos, wave_eq _ _ hpos, test_transfer ha hb hv hpos ht, push_smul]
  have hh := (wave_integral (push_psd V ha) (push_psd V hb)).unique
    ((wave_integral ha hb).push V) e
  rw [push_smul] at hh
  have hn : (mellin (1/2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mellin_pos (by norm_num : (1/2 : ℝ) ∈ Set.Ioo (0:ℝ) 1)).ne'
  exact smul_right_injective _ hn hh

end QuantumImmanantPetz
