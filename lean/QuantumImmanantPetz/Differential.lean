module

public import QuantumImmanantPetz.FidelityActions

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Differentiate the actual finite sum of permutation products. A fixed
point drops out of every segment with fixed diagonal. No division by
an entry of the overlap array is needed at a support boundary. -/

open Filter Topology

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

def polynomial (c : H → ℝ) (M : Matrix I I ℝ) := ∑ g, c g * term M g.val

def arrowDerivative (c : H → ℝ) (M : Matrix I I ℝ) (i j : I) :=
  ∑ g : H, if g.val i = j then c g * ∏ k ∈ univ.erase i, M k (g.val k) else 0

def direction (c : H → ℝ) (M V : Matrix I I ℝ) :=
  ∑ i, ∑ j, arrowDerivative c M i j * V i j

def segmentArray (M N : Matrix I I ℝ) (t : ℝ) :=
  Matrix.of fun i j => (1-t)*M i j + t*N i j

omit [Fintype I] [DecidableEq I] in
theorem segment_start (M N : Matrix I I ℝ) : segmentArray M N 0 = M := by
  ext i j
  simp [segmentArray]

omit [Fintype I] [DecidableEq I] in
theorem segment_end (M N : Matrix I I ℝ) : segmentArray M N 1 = N := by
  ext i j
  simp [segmentArray]

omit [Fintype I] [DecidableEq I] in
theorem segment_derivative (M N : Matrix I I ℝ) (i j : I) (t : ℝ) :
    HasDerivAt (fun x => segmentArray M N x i j) (N i j - M i j) t := by
  have h := (((hasDerivAt_id' t).const_sub 1).mul_const (M i j)).add
    ((hasDerivAt_id' t).mul_const (N i j))
  convert h using 1
  · funext x
    simp [segmentArray]
  · ring

theorem direction_expand (c : H → ℝ) (M V : Matrix I I ℝ) :
    direction c M V =
    ∑ g : H, c g * ∑ i, (∏ k ∈ univ.erase i, M k (g.val k)) * V i (g.val i) := by
  unfold direction arrowDerivative
  simp_rw [sum_mul]
  calc
    _ = ∑ i, ∑ g : H, (c g * ∏ k ∈ univ.erase i, M k (g.val k)) * V i (g.val i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun g _ => ?_
      rw [sum_eq_single_of_mem (g.val i) (mem_univ _), ite_eq_left rfl]
      intro j _ hj
      rw [ite_eq_right hj.symm,zero_mul]
    _ = _ := by rw [sum_comm]; simp only [mul_sum,mul_assoc]

theorem polynomial_derivative (c : H → ℝ) (M N : Matrix I I ℝ) (t : ℝ) :
    HasDerivAt (fun x => polynomial c (segmentArray M N x))
      (direction c (segmentArray M N t) (N-M)) t := by
  rw [direction_expand]
  unfold polynomial term
  refine HasDerivAt.fun_sum (A := fun g : H => fun x =>
      c g * ∏ i, segmentArray M N x i (g.val i)) ?_
  intro g _
  apply HasDerivAt.const_mul
  have h := HasDerivAt.fun_finsetProd (u := univ)
    (f := fun i x => segmentArray M N x i (g.val i)) (f' := fun i => N i (g.val i) - M i (g.val i))
    (fun i _ => segment_derivative M N i (g.val i) t)
  simpa only [smul_eq_mul, Matrix.sub_apply] using h

theorem segment_antitone (c : H → ℝ) (M N : Matrix I I ℝ)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, direction c (segmentArray M N t) (N-M) ≤ 0) :
    polynomial c N ≤ polynomial c M := by
  have d := polynomial_derivative c M N
  have m := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0:ℝ) 1)
    (f := fun x => polynomial c (segmentArray M N x))
    (f' := fun x => direction c (segmentArray M N x) (N-M))
    (fun x _ => (d x).continuousAt.continuousWithinAt)
    (fun x _ => (d x).hasDerivWithinAt) (fun x hx => h x (interior_subset hx))
  have e := m (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  dsimp only at e
  rwa [segment_end, segment_start] at e

theorem derivative_compare (c : H → ℝ) (M A B : Matrix I I ℝ)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, polynomial c (segmentArray M B t) ≤
        polynomial c (segmentArray M A t)) :
    direction c M (B-A) ≤ 0 := by
  have d := (polynomial_derivative c M B 0).sub (polynomial_derivative c M A 0)
  rw [segment_start,segment_start] at d
  have hd : direction c M (B-A) = direction c M (B-M) - direction c M (A-M) := by
    simp only [direction, ← sum_sub_distrib, ← mul_sub, Matrix.sub_apply, sub_sub_sub_cancel_right]
  rw [hd]
  apply le_of_tendsto d.tendsto_slope_zero_right
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht
  simp only [Pi.sub_apply,zero_add,segment_start,sub_self,sub_zero,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le)
    (sub_nonpos.mpr (h t ⟨ht.1.le,ht.2.le⟩))

def localSigns (a : ℝ) (c : H → ℝ) (M : Matrix I I ℝ) : Prop :=
  ∀ i j, i ≠ j → if a = 1/2 then arrowDerivative c M i j + arrowDerivative c M j i ≤ 0
    else arrowDerivative c M i j ≤ 0

theorem direction_nonpos {a : ℝ} {c : H → ℝ} {M V : Matrix I I ℝ}
    (hd : ∀ i, V i i = 0) (hp : ∀ i j, 0 ≤ V i j)
    (hs : a = 1/2 → ∀ i j, V i j = V j i) (h : localSigns a c M) :
    direction c M V ≤ 0 := by
  by_cases ha : a = 1/2
  · have e : direction c M V + direction c M V =
        ∑ i, ∑ j, (arrowDerivative c M i j + arrowDerivative c M j i)*V i j := by
      have he : direction c M V = ∑ i, ∑ j, arrowDerivative c M j i * V i j := by
        unfold direction
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs ha j i]
      conv_lhs => rhs; rw [he]
      simp only [direction,← sum_add_distrib,add_mul]
    have hn : direction c M V + direction c M V ≤ 0 := by
      rw [e]
      refine sum_nonpos fun i _ => sum_nonpos fun j _ => ?_
      by_cases hi : i = j
      · rw [hi,hd,mul_zero]
      have s := h i j hi
      rw [ite_eq_left ha] at s
      exact mul_nonpos_of_nonpos_of_nonneg s (hp _ _)
    linarith
  · refine sum_nonpos fun i _ => sum_nonpos fun j _ => ?_
    by_cases hi : i = j
    · rw [hi,hd,mul_zero]
    have s := h i j hi
    rw [ite_eq_right ha] at s
    exact mul_nonpos_of_nonpos_of_nonneg s (hp _ _)

theorem scaled_sign {u v p q : ℝ} (hq : p < q)
    (h : ∀ t ∈ Set.Ioo (0:ℝ) 1, u*t^p + v*t^q ≤ 0) : u ≤ 0 := by
  let f := fun t : ℝ => u+v*t^(q-p)
  have hf : Continuous f := continuous_const.add
    (continuous_const.mul (Real.continuous_rpow_const (sub_nonneg.mpr hq.le)))
  have e : f 0 = u := by unfold f; rw [Real.zero_rpow (sub_pos.mpr hq).ne',mul_zero,add_zero]
  rw [← e]
  apply le_of_tendsto ((hf.tendsto 0).mono_left nhdsWithin_le_nhds :
    Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht
  apply nonpos_of_mul_nonpos_left _ (Real.rpow_pos_of_pos ht.1 p)
  unfold f
  rw [add_mul,mul_assoc,← Real.rpow_add ht.1,sub_add_cancel]
  exact h t ht

end QuantumImmanantPetz
