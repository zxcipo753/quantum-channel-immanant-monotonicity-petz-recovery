module

public import QuantumImmanantPetz.ReferenceWave
public import QuantumImmanantPetz.WeightedInverse

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The high-frequency estimate follows from the Sylvester equation.
Its right-hand side is tested against the solution itself. -/

variable {I X Y E : Type} [Fintype I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] {V : E → Matrix Y X ℂ}
    {ρ : I → Matrix X X ℂ} {p : I → ℝ}
    {A S : Matrix X X ℂ}

theorem prior_defect (hp : ∀ i, 0 < p i) (hr : ∀ i, (ρ i).PosSemidef) (i : I) :
    (1 - (p i : ℂ) • scoreMatrix (mix p ρ) (ρ i)).PosSemidef := by
  let S := mix p ρ
  let F := fun k => (p k : ℂ) • scoreMatrix S (ρ k)
  have h : S.PosSemidef := mix_psd hp hr
  have hn (k : I) : (F k).PosSemidef :=
    (score_psd h (hr k)).smul (Complex.zero_le_real.mpr (hp k).le)
  have he : ∑ k, F k = scoreMatrix S S := by
    change _ = invRoot S * (∑ k, (p k : ℂ) • ρ k) * invRoot S
    simp only [F,scoreMatrix,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  have hd := projection_defect (score_psd h h).isHermitian.eq (score_projection h)
  rw [← he,← add_sum_erase _ F (mem_univ i)] at hd
  have hu := hd.add (Matrix.posSemidef_sum (x := F) (univ.erase i) (fun k _ => hn k))
  rw [← sub_sub,sub_add_cancel] at hu
  exact hu

theorem prior_energy (ha : A.PosSemidef) (hS : S.PosSemidef) (ht : A.trace = 1)
    {r : ℝ} (hr : 0 < r) (hd : (1 - (r:ℂ) • scoreMatrix S A).PosSemidef) :
    r * hs (A * invRoot S) ≤ 1 := by
  let M := root A * invRoot S
  have e : Mᴴ*M = scoreMatrix S A := by
    unfold M
    rw [Matrix.conjTranspose_mul,invRoot_star hS,root_star ha,
      ← Matrix.mul_assoc,Matrix.mul_assoc (invRoot S),root_sq ha]
    rfl
  rw [← e] at hd
  have h := ((defect_flip M hr.le hd).mul_mul_conjTranspose_same (root A)).trace_nonneg
  have he : root A * (M*Mᴴ) * (root A)ᴴ = (A * invRoot S) * (A * invRoot S)ᴴ := by
    have e' : root A*M = A*invRoot S := by unfold M; rw [← Matrix.mul_assoc,root_sq ha]
    rw [← Matrix.mul_assoc,e',Matrix.mul_assoc (A*invRoot S),← Matrix.conjTranspose_mul,e']
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.mul_smul,Matrix.smul_mul,he,
    root_star ha,root_sq ha,Matrix.trace_sub,ht,Matrix.trace_smul,smul_eq_mul,
    Matrix.trace_mul_comm] at h
  have h' := (Complex.nonneg_iff.mp h).1
  rw [Complex.sub_re,Complex.one_re,Complex.re_ofReal_mul] at h'
  exact sub_nonneg.mp h'

omit [DecidableEq Y] in
theorem hs_charge (h : S.PosSemidef) (U : Matrix Y X ℂ) :
    hs (U*root S) = charge S U := by
  rw [hs,Matrix.conjTranspose_mul,root_star h,← Matrix.mul_assoc,Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc,root_sq h,Matrix.mul_assoc]
  rfl

theorem solution_linear (ha : A.PosSemidef) (hS : S.PosSemidef) {v : ℝ} (hv : 0 < v) :
    let U := solution ha hS v
    v * charge S U ≤ (A * Uᴴ).trace.re := by
  intro U
  have he := congrArg (fun M : Matrix X X ℂ => (M * Uᴴ).trace.re) (normal_equation ha hS hv)
  change (A*(1-U)*Uᴴ).trace.re = ((v:ℂ) • (U*S) * Uᴴ).trace.re at he
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re,
    Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul,
    Matrix.mul_assoc A U Uᴴ,Matrix.trace_mul_cycle U S Uᴴ,
    Matrix.trace_mul_comm (Uᴴ*U)] at he
  have hn := charge_nonneg ha Uᴴ
  rw [charge,Matrix.conjTranspose_conjTranspose] at hn
  rw [charge]
  linarith only [he,hn]

theorem solution_tail (ha : A.PosSemidef) (hS : S.PosSemidef) (ht : A.trace = 1)
    (he : root S * invRoot S * root A = root A) {r : ℝ} (hr : 0 < r)
    (hd : (1 - (r:ℂ) • scoreMatrix S A).PosSemidef) {v : ℝ} (hv : 0 < v) :
    r * v^2 * charge S (solution ha hS v) ≤ 1 := by
  let U := solution ha hS v
  have e : A * invRoot S * root S = A := by
    have h := congrArg Matrix.conjTranspose he
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,root_star ha,root_star hS,
      invRoot_star hS] at h
    calc
      _ = (root A * root A) * (invRoot S * root S) := by rw [root_sq ha,Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_assoc,h,root_sq ha]
  have h := hs_pair (U * root S) (A * invRoot S)
  rw [Matrix.trace_mul_comm,Matrix.conjTranspose_mul,root_star hS,← Matrix.mul_assoc,e,
    hs_charge hS] at h
  have hn := charge_nonneg hS U
  have k := (pow_le_pow_left₀ (mul_nonneg hv.le hn) (solution_linear ha hS hv) 2).trans h
  have he' := prior_energy ha hS ht hr hd
  rcases hn.eq_or_lt with hz|hp
  · change r * v^2 * charge S U ≤ _
    rw [← hz,mul_zero]
    exact zero_le_one
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = r * (v * charge S U)^2 := by unfold U; ring
    _ ≤ r * (charge S U * hs (A * invRoot S)) := mul_le_mul_of_nonneg_left k hr.le
    _ = (r * hs (A * invRoot S)) * charge S U := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he' hp.le

end QuantumImmanantPetz
