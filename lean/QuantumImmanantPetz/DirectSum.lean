module

public import QuantumImmanantPetz.ClassicalCriterion

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Block sums and spectral powers. Matrix indices on the two summands
are independent types. The change of eigenbasis below permits repeated
eigenvalues, including zero. -/

variable {X Y J K L M : Type}

def direct (A : Matrix X J ℂ) (B : Matrix Y K ℂ) : Matrix (X ⊕ Y) (J ⊕ K) ℂ :=
  Matrix.fromBlocks A 0 0 B

theorem direct_star (A : Matrix X J ℂ) (B : Matrix Y K ℂ) :
    (direct A B)ᴴ = direct Aᴴ Bᴴ := by
  rw [direct,Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_zero,
    Matrix.conjTranspose_zero,direct]

theorem direct_mul [Fintype J] [Fintype K] (A : Matrix X J ℂ) (B : Matrix Y K ℂ)
    (C : Matrix J L ℂ) (D : Matrix K M ℂ) :
    direct A B * direct C D = direct (A*C) (B*D) := by
  simp only [direct,Matrix.fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]

theorem direct_add (A C : Matrix X J ℂ) (B D : Matrix Y K ℂ) :
    direct A B + direct C D = direct (A+C) (B+D) := by
  rw [direct,direct,Matrix.fromBlocks_add,zero_add,zero_add,direct]

theorem direct_sum {E : Type} [Fintype E] (f : E → Matrix X J ℂ) (g : E → Matrix Y K ℂ) :
    (∑ e, direct (f e) (g e)) = direct (∑ e, f e) (∑ e, g e) := by
  ext i j
  cases i <;> cases j <;> simp [direct,Matrix.sum_apply]

theorem direct_trace [Fintype X] [Fintype Y] (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) :
    (direct A B).trace = A.trace + B.trace := by
  rw [Matrix.trace, Fintype.sum_sum_type]
  rfl

variable [Fintype X] [DecidableEq X] {A : Matrix X X ℂ}

theorem power_other_basis (ha : A.PosSemidef) (U : Matrix X X ℂ) (p : X → ℝ)
    (hU : Uᴴ*U = 1) (hu : U*Uᴴ = 1) (h : spectrumMatrix U p = A) (a : ℝ) :
    cfc (fun x : ℝ => x^a) A = spectrumMatrix U (fun i => p i^a) := by
  let W := Uᴴ * basis ha
  have e : Matrix.diagonal (fun i => (p i : ℂ)) * W =
      W * Matrix.diagonal (fun i => (levels ha i : ℂ)) := by
    have k := congrArg (fun S => Uᴴ * S * basis ha) h
    dsimp only [spectrumMatrix] at k
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,hU,Matrix.one_mul,
      Matrix.mul_assoc,Matrix.mul_assoc Uᴴ A,levels_right ha, ← Matrix.mul_assoc Uᴴ] at k
    exact k
  have f : Matrix.diagonal (fun i => ((p i ^ a : ℝ) : ℂ)) * W =
      W * Matrix.diagonal (fun i => ((levels ha i ^ a : ℝ) : ℂ)) := by
    ext i j
    have eq := congrFun (congrFun e i) j
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (W i j)] at eq
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases hz : W i j = 0
    · rw [hz,mul_zero,zero_mul]
    rw [Complex.ofReal_injective (mul_right_cancel₀ hz eq),mul_comm]
  have k : U*W = basis ha := by unfold W; rw [← Matrix.mul_assoc,hu,Matrix.one_mul]
  have hl : W*(basis ha)ᴴ = Uᴴ := by unfold W; rw [Matrix.mul_assoc,basis_right,Matrix.mul_one]
  have eq := congrArg (fun S => U*S*(basis ha)ᴴ) f
  rw [← Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc U W,k] at eq
  rw [← spectral_power ha,spectrumMatrix,spectrumMatrix,← hl]
  exact eq.symm

theorem power_scalar (ha : A.PosSemidef) {s : ℝ} (hs : 0 ≤ s) (a : ℝ) :
    cfc (fun x : ℝ => x^a) ((s:ℂ) • A) = ((s^a:ℝ):ℂ) • cfc (fun x : ℝ => x^a) A := by
  have h (d : ℝ) (q : X → ℝ) :
      spectrumMatrix (basis ha) (fun i => d*q i) = (d:ℂ) • spectrumMatrix (basis ha) q := by
    have e : (fun i => (↑(d*q i) : ℂ)) = (d:ℂ) • (fun i => (q i : ℂ)) :=
      funext fun _ => Complex.ofReal_mul _ _
    rw [spectrumMatrix,e,Matrix.diagonal_smul,Matrix.mul_smul,Matrix.smul_mul,spectrumMatrix]
  have he := (h s (levels ha)).trans (congrArg ((s:ℂ) • ·) (diagonalize ha))
  rw [power_other_basis (ha.smul (Complex.zero_le_real.mpr hs)) _ _
    (basis_left ha) (basis_right ha) he,← spectral_power ha]
  have hr : (fun i => (s * levels ha i) ^ a) = fun i => s ^ a * levels ha i ^ a :=
    funext fun i => Real.mul_rpow hs (level_nonneg ha i)
  rw [hr]
  exact h _ _

variable [Fintype Y] [DecidableEq Y] {B : Matrix Y Y ℂ}

theorem direct_psd (ha : A.PosSemidef) (hb : B.PosSemidef) : (direct A B).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (direct (root A) (root B))
  rwa [direct_star,root_star ha,root_star hb,direct_mul,root_sq ha,root_sq hb] at h

theorem direct_spectrum (U : Matrix X X ℂ) (V : Matrix Y Y ℂ) (p : X → ℝ) (q : Y → ℝ) :
    spectrumMatrix (direct U V) (Sum.elim p q) =
      direct (spectrumMatrix U p) (spectrumMatrix V q) := by
  have e : (fun i => ((Sum.elim p q i : ℝ) : ℂ)) =
      Sum.elim (fun i => (p i : ℂ)) (fun j => (q j : ℂ)) := by
    funext i
    cases i <;> rfl
  rw [spectrumMatrix,e,← Matrix.fromBlocks_diagonal,direct_star]
  change direct U V * direct _ _ * direct Uᴴ Vᴴ = _
  rw [direct_mul,direct_mul]
  rfl

theorem direct_power (ha : A.PosSemidef) (hb : B.PosSemidef) (a : ℝ) :
    cfc (fun x : ℝ => x^a) (direct A B) =
      direct (cfc (fun x : ℝ => x^a) A) (cfc (fun x : ℝ => x^a) B) := by
  let U := direct (basis ha) (basis hb)
  let p := Sum.elim (levels ha) (levels hb)
  have hl : Uᴴ*U = 1 := by
    unfold U
    rw [direct_star,direct_mul,basis_left,basis_left,direct,Matrix.fromBlocks_one]
  have hr : U*Uᴴ = 1 := by
    unfold U
    rw [direct_star,direct_mul,basis_right,basis_right,direct,Matrix.fromBlocks_one]
  have h : spectrumMatrix U p = direct A B := by
    unfold U p
    rw [direct_spectrum,diagonalize ha,diagonalize hb]
  have e : (fun i => (p i)^a) =
      Sum.elim (fun i => levels ha i ^ a) (fun j => levels hb j ^ a) := by
    funext i
    cases i <;> rfl
  rw [power_other_basis (direct_psd ha hb) U p hl hr h,e,← spectral_power ha,← spectral_power hb]
  exact direct_spectrum _ _ _ _

end QuantumImmanantPetz
