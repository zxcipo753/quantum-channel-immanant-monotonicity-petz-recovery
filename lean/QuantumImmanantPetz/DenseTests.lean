module

public import QuantumImmanantPetz.UniversalPhases

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Closed half-spaces can be checked on rational test parameters.
The parameterization will be continuous on the whole ambient space,
and normalization is exact on an open set containing every state root. -/

variable {I X D E : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

def edgeRow (a : ℝ) (c : H → ℝ) (i j : I) (A : Matrix I I ℝ) : ℝ :=
  if a = 1/2 then arrowDerivative c A i j + arrowDerivative c A j i
  else arrowDerivative c A i j

theorem sign_rows (a : ℝ) (c : H → ℝ) (A : Matrix I I ℝ) :
    localSigns a c A ↔ ∀ i j, i ≠ j → edgeRow a c i j A ≤ 0 := by
  by_cases h : a = 1/2
  · simp only [localSigns,edgeRow,ite_eq_left h]
  · simp only [localSigns,edgeRow,ite_eq_right h]

theorem derivative_continuous (c : H → ℝ) (i j : I) :
    Continuous (fun A => arrowDerivative c A i j) := by
  unfold arrowDerivative
  refine continuous_finsetSum _ fun g _ => ?_
  by_cases h : g.val i = j
  · simp only [ite_eq_left h]
    exact continuous_const.mul (continuous_finsetProd _ fun k _ => continuous_apply_apply k (g.val k))
  · simp only [ite_eq_right h]
    exact continuous_const

theorem row_continuous (a : ℝ) (c : H → ℝ) (i j : I) :
    Continuous (edgeRow a c i j) := by
  unfold edgeRow
  by_cases h : a = 1/2
  · simp only [ite_eq_left h]
    exact (derivative_continuous c i j).add (derivative_continuous c j i)
  · simp only [ite_eq_right h]
    exact derivative_continuous c i j

theorem dense_signs [TopologicalSpace D] {f : E → D} (hd : DenseRange f)
    {U : Set D} (ho : IsOpen U) {M : D → Matrix I I ℝ} (hm : Continuous M)
    {a : ℝ} {c : H → ℝ} (hr : ∀ x, f x ∈ U → localSigns a c (M (f x))) :
    ∀ x ∈ U, localSigns a c (M x) := by
  intro x hx
  apply (sign_rows _ _ _).mpr
  intro i j hij
  by_contra! he
  have h := isOpen_lt (continuous_const (y := (0:ℝ))) ((row_continuous a c i j).comp hm)
  obtain ⟨y,hy,ht⟩ := hd.exists_mem_open (ho.inter h) ⟨x,hx,he⟩
  exact (not_le.mpr ht) ((sign_rows _ _ _).mp (hr y hy) i j hij)

def rationalEntry (z : ℚ × ℚ) : ℂ :=
  Complex.equivRealProdCLM.symm ((z.1:ℝ),(z.2:ℝ))

theorem rational_dense : DenseRange rationalEntry := by
  have h : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
  exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp (h.prodMap h)
    Complex.equivRealProdCLM.symm.continuous

def rationalFactor (Z : I → X → X → ℚ × ℚ) : I → Matrix X X ℂ :=
  fun i => Matrix.of fun x y => rationalEntry (Z i x y)

omit [Fintype I] [DecidableEq I] in
theorem factors_dense : DenseRange (rationalFactor (I := I) (X := X)) := by
  have h : DenseRange (fun z : X → ℚ × ℚ => fun x => rationalEntry (z x)) :=
    DenseRange.piMap (f := fun _ : X => rationalEntry) (fun _ => rational_dense)
  have h' : DenseRange (fun z : X → X → ℚ × ℚ =>
      fun x y => rationalEntry (z x y)) :=
    DenseRange.piMap (f := fun _ : X => fun z : X → ℚ × ℚ =>
      fun y => rationalEntry (z y)) (fun _ => h)
  exact DenseRange.piMap (f := fun _ : I => fun z : X → X → ℚ × ℚ =>
    fun x y => rationalEntry (z x y)) (fun _ => h')

end QuantumImmanantPetz
