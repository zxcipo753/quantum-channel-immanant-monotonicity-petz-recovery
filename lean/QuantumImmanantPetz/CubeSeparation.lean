module

public import QuantumImmanantPetz.CubeWeights

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The quadratic peak is a nonnegative combination of products
of the two permitted linear factors. Its powers therefore preserve
all the weighted tests. This avoids explicit beta moment estimates. -/

open MeasureTheory Filter Topology

variable {J : Type} [Fintype J] {z : J → ℝ} {f : (J → ℝ) → ℝ}

def peakPiece (u v : ℝ) :=
  (1+v)*(1-v) + (1+u)*(1+v) + (1-u)*(1-v)

def cubePeak (z x : J → ℝ) := 1 + ∑ j, peakPiece (z j) (x j)

theorem peakPiece_nonneg {u v : ℝ} (hu : u ∈ Set.Icc (-1:ℝ) 1)
    (hv : v ∈ Set.Icc (-1:ℝ) 1) : 0 ≤ peakPiece u v := by
  have h := neg_le_iff_add_nonneg'.mp hu.1
  have k := neg_le_iff_add_nonneg'.mp hv.1
  exact add_nonneg (add_nonneg (mul_nonneg k (sub_nonneg.mpr hv.2)) (mul_nonneg h k))
    (mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hv.2))

theorem cubePeak_positive (hz : z ∈ rowCube J) {x : J → ℝ} (hx : x ∈ rowCube J) :
    0 < cubePeak z x :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun j _ =>
    peakPiece_nonneg ⟨hz.1 j,hz.2 j⟩ ⟨hx.1 j,hx.2 j⟩)

theorem cubePeak_strict {x : J → ℝ} (h : x ≠ z) : cubePeak z x < cubePeak z z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  unfold cubePeak
  apply add_lt_add_right
  apply sum_lt_sum
  · intro j _
    unfold peakPiece
    nlinarith only [sq_nonneg (x j-z j)]
  exact ⟨i,mem_univ _,by unfold peakPiece; nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hi)]⟩

theorem weightTest.peak (hf : weightTest f) (hz : z ∈ rowCube J) :
    weightTest (fun x => cubePeak z x * f x) := by
  have h (j : J) : weightTest (fun x => peakPiece (z j) (x j) * f x) := by
    have hu : 0 ≤ 1 + z j := neg_le_iff_add_nonneg'.mp (hz.1 j)
    have hv : 0 ≤ 1 - z j := sub_nonneg.mpr (hz.2 j)
    simpa only [peakPiece,add_mul,mul_assoc] using
      ((((hf.right j).left j).add ((hf.left j).scale hu)).add ((hf.right j).scale hv))
  have h' := hf.add (weightTest.sum (F := fun j x => peakPiece (z j) (x j)*f x) h)
  simpa only [cubePeak,add_mul,one_mul,sum_mul] using h'

theorem weightTest.powers (hf : weightTest f) (hz : z ∈ rowCube J) (n : ℕ) :
    weightTest (fun x => cubePeak z x ^ n * f x) := by
  induction n with
  | zero => simpa only [pow_zero,one_mul] using hf
  | succ n ih => simpa only [pow_succ',mul_assoc] using ih.peak hz

theorem cube_neighborhood (J : Type) [Fintype J] : rowCube J ∈ 𝓝 (0 : J → ℝ) :=
  pi_Icc_mem_nhds (fun _ => neg_one_lt_zero) (fun _ => zero_lt_one)

theorem cube_density (J : Type) [Fintype J] : closure (interior (rowCube J)) = rowCube J := by
  have hc : Convex ℝ (rowCube J) := convex_Icc _ _
  exact (hc.closure_interior_eq_closure_of_nonempty_interior
    ⟨0,mem_interior_iff_mem_nhds.mpr (cube_neighborhood J)⟩).trans
    (cube_compact J).isClosed.closure_eq

theorem weightTest.eval (hf : weightTest f) (hz : z ∈ rowCube J) : f z ≤ 0 := by
  have hc : Continuous (cubePeak z) := by
    unfold cubePeak peakPiece
    fun_prop
  have h₀ : z ∈ closure (interior (rowCube J)) := by rwa [cube_density]
  have h := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
    (μ := volume) (cube_compact J) hc.continuousOn (fun _ _ h => cubePeak_strict h)
    (fun _ hx => (cubePeak_positive hz hx).le) (cubePeak_positive hz hz) h₀ hf.1.continuousOn
  apply le_of_tendsto h
  refine Eventually.of_forall fun n => ?_
  rw [smul_eq_mul]
  apply mul_nonpos_of_nonneg_of_nonpos
  · exact inv_nonneg.mpr (setIntegral_nonneg (cube_compact J).measurableSet fun _ hx =>
      pow_nonneg (cubePeak_positive hz hx).le _)
  · simpa only [cubeWeight,Pi.zero_apply,pow_zero,one_mul,prod_const_one,smul_eq_mul]
      using (hf.powers hz n).2 0 0

theorem cube_denominator (a b : J → ℕ) : 0 < ∫ x in rowCube J, cubeWeight a b x := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' (cube_compact J).measurableSet).mpr
      (ae_of_all _ (fun _ hx => cubeWeight_nonneg a b hx)))
    ((cubeWeight_continuous a b).continuousOn.integrableOn_compact (cube_compact J))).mpr
  have h : cubeWeight a b 0 ≠ 0 := by simp [cubeWeight]
  exact Measure.measure_pos_of_mem_nhds _ (inter_mem
    ((cubeWeight_continuous a b).continuousAt.preimage_mem_nhds (compl_singleton_mem_nhds h))
    (cube_neighborhood J))

def cubeRow (a b : J → ℕ) (f : (J → ℝ) → ℝ) :=
  (∫ x in rowCube J, cubeWeight a b x * f x) / (∫ x in rowCube J, cubeWeight a b x)

theorem cube_row_iff (hf : Continuous f) (r : ℝ) :
    (∀ a b : J → ℕ, cubeRow a b f ≤ r) ↔ ∀ x ∈ rowCube J, f x ≤ r := by
  have he (a b : J → ℕ) : cubeRow a b f ≤ r ↔
      (∫ x in rowCube J, cubeWeight a b x * (f x-r)) ≤ 0 := by
    rw [cubeRow,div_le_iff₀ (cube_denominator _ _)]
    have hw := (cubeWeight_continuous a b).continuousOn.integrableOn_compact
      (μ := volume) (cube_compact J)
    simp_rw [mul_sub]
    rw [integral_sub (cube_integrable hf a b) (hw.mul_const r),integral_mul_const,
      sub_nonpos,mul_comm r]
  constructor
  · intro h x hx
    have ht : weightTest (fun y => f y-r) :=
      ⟨hf.sub continuous_const,fun a b => (he a b).mp (h a b)⟩
    exact sub_nonpos.mp (ht.eval hx)
  · intro h a b
    exact (he a b).mpr (setIntegral_nonpos (cube_compact J).measurableSet fun x hx =>
      mul_nonpos_of_nonneg_of_nonpos (cubeWeight_nonneg a b hx) (sub_nonpos.mpr (h x hx)))

end QuantumImmanantPetz
