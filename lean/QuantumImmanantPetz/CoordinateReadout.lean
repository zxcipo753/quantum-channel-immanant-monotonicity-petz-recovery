module

public import QuantumImmanantPetz.TraceFormula
public import QuantumImmanantPetz.Petz

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder


/-! Measuring in the coordinate basis preserves all root fidelities of
pure states with nonnegative real amplitudes. -/

variable {X : Type} [Fintype X] [DecidableEq X] {u v : X → ℝ}

def readout (x : X) : Matrix X X ℂ := Matrix.single x x 1

omit [Fintype X] in
theorem readout_star (x : X) : (readout x)ᴴ = readout x := by
  rw [readout,Matrix.conjTranspose_single,star_one]

theorem readout_square (x : X) : readout x * readout x = readout x := by
  rw [readout,Matrix.single_mul_single_same,one_mul]

theorem readout_state (x : X) : (readout x).PosSemidef ∧ (readout x).trace = 1 := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (readout x)
  rw [readout_star,readout_square] at h
  exact ⟨h,Matrix.trace_single_eq_same _ _⟩

theorem readout_tp : TP (readout (X := X)) := by
  simp only [TP,readout_star,readout_square]
  exact Matrix.sum_single_one

theorem readout_ray (u : X → ℝ) :
    push readout (ray u) = diagonalState (fun i => u i ^ 2) := by
  rw [push,diagonalState,← Matrix.sum_single_eq_diagonal]
  refine sum_congr rfl fun i _ => ?_
  rw [readout_star,readout,Matrix.single_mul_mul_single,one_mul,mul_one,ray,
    Matrix.of_apply,sq]

theorem diagonal_readout (p : X → ℝ) :
    diagonalState p = mix p readout := by
  rw [diagonalState,← Matrix.sum_single_eq_diagonal,mix]
  refine sum_congr rfl fun i _ => ?_
  rw [readout,Matrix.smul_single,smul_eq_mul,mul_one]

theorem ray_root (hu : ∑ i, u i ^ 2 = 1) : root (ray u) = ray u := by
  rw [root,show Real.sqrt = fun x : ℝ => x ^ (1/2:ℝ) from funext Real.sqrt_eq_rpow]
  exact projection_power (ray_psd u) (ray_idem hu) (by norm_num)

omit [DecidableEq X] in
theorem ray_sandwich (u v : X → ℝ) :
    ray v * ray u * ray v = (↑((∑ i, u i*v i)^2 : ℝ) : ℂ) • ray v := by
  ext i j
  have e : ∑ k, v k * u k = ∑ k, u k*v k := sum_congr rfl fun k _ => mul_comm _ _
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
  simp_rw [ray_pair v u,e]
  simp only [ray,Matrix.of_apply,← Complex.ofReal_mul,← Complex.ofReal_sum]
  apply congrArg Complex.ofReal
  let r := ∑ k, u k*v k
  calc
    _ = ∑ k, (v i * r) * (u k*v k) * v j := sum_congr rfl fun _ _ => by unfold r; ring
    _ = _ := by rw [← sum_mul,← mul_sum]; unfold r; ring

theorem ray_fidelity (hu : ∑ i, u i ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1) :
    fidelity (ray u) (ray v) = |∑ i, u i*v i| := by
  rw [fidelity,ray_root hu,ray_root hv,trace_formula,Matrix.conjTranspose_mul,
    (ray_psd u).isHermitian.eq,(ray_psd v).isHermitian.eq,← Matrix.mul_assoc,
    Matrix.mul_assoc (ray v) (ray u) (ray u),ray_idem hu,ray_sandwich,
    root_scalar (ray_psd v) (sq_nonneg _),Real.sqrt_sq_eq_abs,ray_root hv,
    Matrix.trace_smul,ray_trace hv,smul_eq_mul,mul_one,Complex.ofReal_re]

theorem readout_preserves (hu : ∑ i, u i ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1)
    (h : ∀ i, 0 ≤ u i) (k : ∀ i, 0 ≤ v i) :
    fidelity (ray u) (ray v) = fidelity (push readout (ray u)) (push readout (ray v)) := by
  have hp : Law (fun i => u i ^ 2) := ⟨fun _ => sq_nonneg _,hu⟩
  have hq : Law (fun i => v i ^ 2) := ⟨fun _ => sq_nonneg _,hv⟩
  rw [ray_fidelity hu hv,abs_of_nonneg (sum_nonneg fun i _ => mul_nonneg (h i) (k i)),
    readout_ray,readout_ray,diagonal_fidelity hp hq,overlap]
  refine sum_congr rfl fun i _ => ?_
  rw [ker,show (1:ℝ)-1/2 = 1/2 by norm_num,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,
    Real.sqrt_sq (h i),Real.sqrt_sq (k i)]

theorem density_purity {A : Matrix X X ℂ} (ha : A.PosSemidef) (ht : A.trace = 1) :
    hs A ≤ 1 := by
  have h : (∑ i, levels ha i) = 1 := by rw [trace_levels,ht,Complex.one_re]
  have hm := spectrum_mul_same ha (levels ha) (levels ha)
  rw [diagonalize] at hm
  rw [hs,ha.isHermitian.eq,hm,spectrumMatrix,Matrix.trace_mul_cycle,basis_left,
    Matrix.one_mul,Matrix.trace_diagonal,Complex.re_sum]
  refine le_trans (b := ∑ i, levels ha i) (sum_le_sum fun i _ => ?_) h.le
  rw [Complex.ofReal_re]
  exact mul_le_of_le_one_right (level_nonneg ha i) ((single_le_sum
    (fun j _ => level_nonneg ha j) (mem_univ i)).trans_eq h)

theorem pure_readout_test {A B : Matrix X X ℂ} (ha : A.PosSemidef)
    (he : A*A = A) (ht : A.trace = 1) (hb : B.trace = 1) :
    2*(1-(B*A).trace.re) ≤ traceSize (B-A) := by
  let U := 1-A-A
  have hu : Uᴴ = U := by simp only [U,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
    ha.isHermitian.eq]
  have he' : U*U = 1 := by
    simp only [U,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,he]
    abel
  have hc : contractive U := by
    rw [contractive,hu,he',sub_self]
    exact ⟨Matrix.PosSemidef.zero,Matrix.PosSemidef.zero⟩
  have h := (le_abs_self _).trans (traceSize_test (B-A) hc)
  simp only [U,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,he,Matrix.trace_sub,
    Complex.sub_re,ht,hb,Complex.one_re] at h
  linarith only [h]

end QuantumImmanantPetz
