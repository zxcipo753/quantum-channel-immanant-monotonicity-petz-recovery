module

public import QuantumImmanantPetz.RationalRows

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {I X : Type} [Fintype X]

def rowMass (z : X → ℝ) := ∑ x, z x ^ 2

def rowLaw (z : X → ℝ) (x : X) := z x ^ 2 / max (1/2) (rowMass z)

def fromRowsReal (W : I → X → ℝ) := Matrix.of fun i => rowLaw (W i)

def realFactor (Z : I → X → ℚ) : I → X → ℝ := fun i x => (Z i x : ℝ)

omit [Fintype X] in
theorem real_factors_dense : DenseRange (realFactor (I := I) (X := X)) := by
  have h : DenseRange (fun z : X → ℚ => fun x => (z x : ℝ)) :=
    DenseRange.piMap (f := fun _ : X => fun z : ℚ => (z : ℝ)) (fun _ => Rat.denseRange_cast)
  exact DenseRange.piMap (f := fun _ : I => fun z : X → ℚ =>
    fun x => (z x : ℝ)) (fun _ => h)

theorem rowMass_continuous : Continuous (rowMass (X := X)) :=
  continuous_finsetSum _ fun x _ => (continuous_apply x).pow 2

theorem rowLaw_continuous (x : X) : Continuous (fun z => rowLaw z x) :=
  ((continuous_apply x).pow 2).div (continuous_const.max rowMass_continuous)
    fun _ => (lt_max_of_lt_left (by norm_num : (0:ℝ) < 1/2)).ne'

theorem rowLaw_normal {z : X → ℝ} (h : 1/2 < rowMass z) : Law (rowLaw z) := by
  have hp : 0 < rowMass z := lt_trans (by norm_num) h
  unfold rowLaw
  rw [max_eq_right h.le]
  exact ⟨fun x => div_nonneg (sq_nonneg _) hp.le,by rw [← sum_div]; exact div_self hp.ne'⟩

theorem rowLaw_sqrt {p : X → ℝ} (h : Law p) :
    1/2 < rowMass (fun x => Real.sqrt (p x)) ∧ rowLaw (fun x => Real.sqrt (p x)) = p := by
  have e : rowMass (fun x => Real.sqrt (p x)) = 1 :=
    (sum_congr rfl fun x _ => Real.sq_sqrt (h.1 x)).trans h.2
  refine ⟨by rw [e]; norm_num, funext fun x => ?_⟩
  rw [rowLaw,e,max_eq_right (by norm_num : (1/2:ℝ) ≤ 1),div_one,Real.sq_sqrt (h.1 x)]

theorem real_overlap_continuous {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    Continuous (fun W : I → X → ℝ => overlaps a (fromRowsReal W)) := by
  apply continuous_matrix
  intro i j
  have e (k : I) (x : X) : Continuous (fun W : I → X → ℝ => fromRowsReal W k x) :=
    (rowLaw_continuous x).comp (continuous_apply k)
  exact continuous_finsetSum _ fun x _ => ((Real.continuous_rpow_const ha.1.le).comp
    (e i x)).mul ((Real.continuous_rpow_const (sub_nonneg.mpr ha.2.le)).comp (e j x))

variable [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

theorem classical_rational_iff {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (c : H → ℝ) :
    classicalDecreasing a c ↔
    ∀ (X : Type) [Fintype X] (Z : I → X → ℚ), (∀ i, 1/2 < rowMass (realFactor Z i)) →
      localSigns a c (overlaps a (fromRowsReal (realFactor Z))) := by
  rw [classical_derivative_iff ha]
  constructor
  · exact fun h X _ Z hz => h X _ fun i => rowLaw_normal (hz i)
  · intro h Y _ P hp
    let U := ⋂ i : I, {W : I → Y → ℝ | 1/2 < rowMass (W i)}
    have ho : IsOpen U := isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (rowMass_continuous.comp (continuous_apply i))
    let W := fun i y => Real.sqrt (P i y)
    have hw : W ∈ U := Set.mem_iInter.mpr fun i => (rowLaw_sqrt (hp i)).1
    have e : fromRowsReal W = P := Matrix.ext fun i y => congrFun (rowLaw_sqrt (hp i)).2 y
    have s := dense_signs real_factors_dense ho (real_overlap_continuous ha) (a := a) (c := c)
      (fun z hz => h Y z (Set.mem_iInter.mp hz)) W hw
    rwa [e] at s

end QuantumImmanantPetz
