module

public import QuantumImmanantPetz.Transfer

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Coordinate-free error estimates at a fixed resolvent parameter. -/

variable {X Y E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
variable {A B : Matrix X X ℂ} {V : E → Matrix Y X ℂ}

theorem left_coordinates (ha : A.PosSemidef) (hb : B.PosSemidef) (Z : Matrix X X ℂ) :
    charge A Zᴴ = ∑ i, ∑ j, levels ha i * Complex.normSq (((basis ha)ᴴ * Z * basis hb) i j) := by
  have h := trace_two_bases (basis ha) (basis hb) Z (levels ha) (fun _ => 1)
  rw [diagonalize, diagonalize_one, Matrix.mul_one, Matrix.mul_assoc] at h
  rw [charge, Matrix.conjTranspose_conjTranspose]
  simpa only [mul_one] using h

theorem test_controls_left (ha : A.PosSemidef) (hb : B.PosSemidef) {t : ℝ} (ht : 0 < t)
    (Z : Matrix X X ℂ) :
    minimumTest ha hb t + charge A (Z - solution ha hb t)ᴴ ≤ quad A B t Z := by
  rw [left_coordinates ha hb, quad_spectral ha hb, minimumTest, Matrix.mul_sub,
    Matrix.sub_mul, solution_coords]
  simp only [← sum_add_distrib, Matrix.sub_apply, Matrix.of_apply]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [test_excess (level_nonneg ha i) (level_nonneg hb j) ht]
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg ht.le (level_nonneg hb j))) (Complex.normSq_nonneg _)) _

theorem normal_entry {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) (u : ℂ) :
    (x:ℂ) * (u - solveEntry x y t u) = (t:ℂ) * (solveEntry x y t u * (y:ℂ)) := by
  have h : (x+t*y) * (x/(x+t*y)) = x := by
    by_cases e : x+t*y = 0
    · have ex : x = 0 := by linarith only [hx, e, mul_nonneg ht.le hy]
      rw [e, zero_mul, ex]
    · exact mul_div_cancel₀ _ e
  have k := congrArg (fun r : ℝ => (r:ℂ) * u) h
  rw [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_mul] at k
  unfold solveEntry
  linear_combination -k

theorem normal_equation (ha : A.PosSemidef) (hb : B.PosSemidef) {t : ℝ} (ht : 0 < t) :
    A * (1 - solution ha hb t) = (t:ℂ) • (solution ha hb t * B) := by
  have he : (basis ha)ᴴ * A = Matrix.diagonal (fun i => (levels ha i : ℂ)) * (basis ha)ᴴ := by
    have h := congrArg Matrix.conjTranspose (levels_right ha)
    rw [Matrix.conjTranspose_mul, ha.isHermitian.eq, Matrix.conjTranspose_mul,
      Matrix.diagonal_conjTranspose] at h
    have hd : star (fun i => (levels ha i : ℂ)) = fun i => (levels ha i : ℂ) := by
      funext i
      simp
    rw [hd] at h
    exact h
  apply coordinates_injective ha hb
  rw [← Matrix.mul_assoc, he, Matrix.mul_assoc (Matrix.diagonal _),
    Matrix.mul_assoc (Matrix.diagonal _), Matrix.mul_sub, Matrix.mul_one,
    Matrix.sub_mul, solution_coords]
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc (basis ha)ᴴ _ B,
    Matrix.mul_assoc _ B, levels_right, ← Matrix.mul_assoc _ (basis hb), solution_coords]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_diagonal, Matrix.of_apply]
  exact normal_entry (level_nonneg ha i) (level_nonneg hb j) ht _

def penalty (A : Matrix X X ℂ) (V : E → Matrix Y X ℂ) (Z : Matrix Y Y ℂ)
    (U : Matrix X X ℂ) : ℝ := ∑ e, charge A (Z * V e - V e * U)

omit [DecidableEq Y] in
theorem penalty_split (hv : TP V) (A : Matrix X X ℂ) (Z : Matrix Y Y ℂ) (U : Matrix X X ℂ) :
    penalty A V Z U =
    charge (push V A) Z - charge A (pull V Z) + charge A (pull V Z - U) := by
  have e (h : E) : (Z * V h - V h * U)ᴴ * (Z * V h - V h * U) =
      (V h)ᴴ * (Zᴴ * Z) * V h - (V h)ᴴ * Zᴴ * V h * U -
      (Uᴴ * ((V h)ᴴ * Z * V h) - Uᴴ * ((V h)ᴴ * V h) * U) := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have d : (∑ h, (Z * V h - V h * U)ᴴ * (Z * V h - V h * U)) =
      pull V (Zᴴ * Z) - (pull V Z)ᴴ * pull V Z + (pull V Z - U)ᴴ * (pull V Z - U) := by
    simp_rw [e, sum_sub_distrib]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum,
      show ∑ h, (V h)ᴴ * V h = 1 from hv, Matrix.mul_one]
    change pull V (Zᴴ * Z) - pull V Zᴴ * U - (Uᴴ * pull V Z - Uᴴ * U) = _
    rw [pull_adjoint, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  unfold penalty charge
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, d, Matrix.mul_add, Matrix.mul_sub,
    Matrix.trace_add, Matrix.trace_sub, pull_trace, Complex.add_re, Complex.sub_re]

theorem penalty_bounds (hv : TP V) (ha : A.PosSemidef) (hb : B.PosSemidef)
    {t : ℝ} (ht : 0 < t) :
    let Z := solution (push_psd V ha) (push_psd V hb) t
    let U := solution ha hb t
    let g := minimumTest (push_psd V ha) (push_psd V hb) t - minimumTest ha hb t
    penalty A V Zᴴ Uᴴ ≤ g ∧ t * penalty B V Z U ≤ g := by
  intro Z U g
  have hr := charge_pull hv hb Z
  have hl := charge_pull hv ha (1-Z)ᴴ
  rw [pull_adjoint, pull_sub, pull_one hv] at hl
  have e := test_attains (push_psd V ha) (push_psd V hb) ht
  have r := test_controls_right ha hb ht (pull V Z)
  have l := test_controls_left ha hb ht (pull V Z)
  have he : charge (push V A) Zᴴ - charge A (pull V Zᴴ) =
      charge (push V A) (1-Z)ᴴ - charge A (1-pull V Z)ᴴ := by
    have v := charge_difference hv A (1-Z)ᴴ
    rw [pull_adjoint, pull_sub, pull_one hv] at v
    rw [charge_difference hv, v]
    refine sum_congr rfl fun k _ => ?_
    have he' : (1-Z)ᴴ * V k - V k * (1-pull V Z)ᴴ =
        -(Zᴴ * V k - V k * pull V Zᴴ) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        pull_adjoint]
      abel
    unfold charge
    have hneg (M : Matrix Y X ℂ) : (-M)ᴴ * (-M) = Mᴴ * M := by
      rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [he', hneg]
  change quad (push V A) (push V B) t Z = _ at e
  unfold quad at e l r
  unfold g U
  rw [penalty_split hv, penalty_split hv, he, pull_adjoint, ← Matrix.conjTranspose_sub]
  exact ⟨by linarith only [e, l, mul_le_mul_of_nonneg_left hr ht.le],
    by linarith only [e, r, hl]⟩

end QuantumImmanantPetz
