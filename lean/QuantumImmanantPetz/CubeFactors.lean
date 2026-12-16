module

public import QuantumImmanantPetz.GramRows
public import QuantumImmanantPetz.RowAllowance

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The two real coordinates of each complex entry are scaled by
1/(2d). Geometric normalization is a polynomial in the entries. -/

variable {I X : Type} [Fintype X] [DecidableEq X]

def cubeScale (X : Type) [Fintype X] := (2 * (Fintype.card X : ℝ))⁻¹

def cubeFactor (x : I × X × X × Bool → ℝ) (i : I) : Matrix X X ℂ :=
  Matrix.of fun j k => (cubeScale X : ℂ) *
    ((x (i,j,k,false) : ℂ) + (x (i,j,k,true) : ℂ) * Complex.I)

def geoBlock (l : ℕ) (W : Matrix X X ℂ) :=
  (↑(∑ j ∈ range l, (1-hs W)^j : ℝ) : ℂ) • (W * Wᴴ)

omit [DecidableEq X] in
theorem geo_continuous (l : ℕ) : Continuous (geoBlock (X := X) l) := by
  have h : Continuous (fun W : Matrix X X ℂ => W) := continuous_id
  exact (Complex.continuous_ofReal.comp (continuous_finsetSum (range l)
    (fun j _ => (continuous_const.sub hs_continuous).pow j))).smul
    (h.matrix_mul h.matrix_conjTranspose)

omit [DecidableEq X] in
theorem cubeFactor_continuous (i : I) : Continuous (fun x : I × X × X × Bool → ℝ =>
    cubeFactor x i) := by
  apply continuous_matrix
  intro j k
  simp only [cubeFactor,Matrix.of_apply]
  fun_prop

omit [DecidableEq X] in
theorem geo_mass (l : ℕ) (W : Matrix X X ℂ) :
    (geoBlock l W).trace.re = 1 - (1-hs W)^l := by
  have e := geom_sum_mul_neg (1-hs W) l
  rw [sub_sub_cancel] at e
  rw [geoBlock,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul,Matrix.trace_mul_comm]
  exact e

omit [DecidableEq X] in
theorem geo_substate (l : ℕ) {W : Matrix X X ℂ} (h : hs W ≤ 1) :
    (geoBlock l W).PosSemidef ∧ (geoBlock l W).trace.re ≤ 1 := by
  have ht := sub_nonneg.mpr h
  refine ⟨(Matrix.posSemidef_self_mul_conjTranspose W).smul
    (Complex.zero_le_real.mpr (sum_nonneg fun _ _ => pow_nonneg ht _)),?_⟩
  rw [geo_mass]
  exact sub_le_self _ (pow_nonneg ht _)

omit [DecidableEq X] in
theorem scale_range [Nonempty X] : cubeScale X ^ 2 ∈ Set.Ioc (0:ℝ) 1 := by
  have hd : 1 ≤ (Fintype.card X : ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card X from Fintype.card_pos)
  unfold cubeScale
  exact ⟨by positivity,pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))⟩

omit [DecidableEq X] in
theorem cubeFactor_mass [Nonempty X] {x : I × X × X × Bool → ℝ}
    (hx : x ∈ rowCube _) (i : I) : hs (cubeFactor x i) ≤ 1/2 := by
  have hb (p : I × X × X × Bool) : x p ^ 2 ≤ 1 := by
    have h₁ : -1 ≤ x p := hx.1 p
    have h₂ : x p ≤ 1 := hx.2 p
    nlinarith
  have h (j k : X) : Complex.normSq (cubeFactor x i j k) ≤ cubeScale X ^ 2 * 2 := by
    rw [cubeFactor,Matrix.of_apply,Complex.normSq_mul,Complex.normSq_ofReal,← sq,
      Complex.normSq_apply]
    simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,
      mul_one,sub_zero,zero_add,add_zero]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hb (i,j,k,false),hb (i,j,k,true)])
      (sq_nonneg _)
  rw [hs_sum]
  refine le_trans (sum_le_sum fun k _ => sum_le_sum fun j _ => h j k) ?_
  simp only [sum_const,card_univ,nsmul_eq_mul,cubeScale]
  have hd : (0:ℝ) < Fintype.card X := by positivity
  field_simp
  norm_num

omit [DecidableEq X] in
theorem entry_of_unit_mass {W : Matrix X X ℂ} (hw : hs W = 1) (j k : X) :
    (W j k).re ∈ Set.Icc (-1:ℝ) 1 ∧ (W j k).im ∈ Set.Icc (-1:ℝ) 1 := by
  rw [hs_sum] at hw
  have h : Complex.normSq (W j k) ≤ 1 :=
    (single_le_sum (f := fun i => Complex.normSq (W i k))
      (fun _ _ => Complex.normSq_nonneg _) (mem_univ j)).trans
        ((single_le_sum (f := fun t => ∑ i, Complex.normSq (W i t))
          (fun t _ => sum_nonneg fun i _ => Complex.normSq_nonneg _) (mem_univ k)).trans_eq hw)
  rw [Complex.normSq_apply] at h
  exact ⟨⟨by nlinarith [sq_nonneg (W j k).im],by nlinarith [sq_nonneg (W j k).im]⟩,
    ⟨by nlinarith [sq_nonneg (W j k).re],by nlinarith [sq_nonneg (W j k).re]⟩⟩

omit [DecidableEq X] in
theorem encode_cube {W : I → Matrix X X ℂ} (hw : ∀ i, hs (W i) = 1) :
    ∃ x ∈ rowCube (I × X × X × Bool), ∀ i, cubeFactor x i = (cubeScale X : ℂ) • W i := by
  let x := fun p : I × X × X × Bool =>
    if p.2.2.2 then (W p.1 p.2.1 p.2.2.1).im else (W p.1 p.2.1 p.2.2.1).re
  have h (p : I × X × X × Bool) : x p ∈ Set.Icc (-1:ℝ) 1 := by
    obtain ⟨i,j,k,b⟩ := p
    have e := entry_of_unit_mass (hw i) j k
    cases b
    · exact e.1
    · exact e.2
  refine ⟨x,⟨fun p => (h p).1,fun p => (h p).2⟩,fun i => ?_⟩
  apply Matrix.ext
  intro j k
  simp [cubeFactor,x,Complex.re_add_im]

theorem geo_root {A : Matrix X X ℂ} (ha : A.PosSemidef) (ht : A.trace = 1) (l : ℕ) :
    geoBlock l ((cubeScale X : ℂ) • root A) =
    (↑(1 - (1 - cubeScale X ^ 2)^l : ℝ) : ℂ) • A := by
  let W := (cubeScale X : ℂ) • root A
  have he : W * Wᴴ = (↑(cubeScale X ^ 2 : ℝ) : ℂ) • A := by
    unfold W
    rw [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,root_star ha,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,root_sq ha,Complex.ofReal_pow,pow_two]
  have hh : hs W = cubeScale X^2 := by
    rw [hs,Matrix.trace_mul_comm,he,Matrix.trace_smul,ht,smul_eq_mul,mul_one,Complex.ofReal_re]
  have hz := geom_sum_mul_neg (1-cubeScale X^2) l
  rw [sub_sub_cancel] at hz
  change geoBlock l W = _
  rw [geoBlock,he,hh,smul_smul,← Complex.ofReal_mul,hz]

end QuantumImmanantPetz
