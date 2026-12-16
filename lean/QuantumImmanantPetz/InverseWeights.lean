module

public import QuantumImmanantPetz.InverseMoment

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Divide the negative test determinant by the product of its
diagonal entries. Each coefficient then differs from the unit-diagonal
probe coefficient by a factor in (0,1]. -/

variable {I : Type} [Fintype I] [DecidableEq I] {u : Matrix I I ℂ} {A : Matrix I I ℝ}
    {z : I → ℝ}

def attenuation (z : I → ℝ) (i : I) := Real.sqrt (z i) / Real.sqrt (1+z i)

def edgeAttenuation (z : I → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => if i = j then 1 else attenuation z i * attenuation z j

def inverseCoeff (u : Matrix I I ℂ) (z : I → ℝ) (g : (⊤ : Subgroup (Perm I))) :=
  probeWeights true 1 (-1) u g * term (edgeAttenuation z) g.val

def unitDet (u : Matrix I I ℂ) (A : Matrix I I ℝ) (z : I → ℝ) :=
  polynomial (inverseCoeff u z) A

omit [Fintype I] in
theorem attenuation_bounds (hz : z ∈ orthant I) (i j : I) :
    0 < edgeAttenuation z i j ∧ edgeAttenuation z i j ≤ 1 := by
  have he (k : I) : 0 < attenuation z k ∧ attenuation z k ≤ 1 := by
    have hk : 0 < z k := hz k
    exact ⟨div_pos (Real.sqrt_pos.mpr hk) (Real.sqrt_pos.mpr (by positivity)),
      (div_le_one (Real.sqrt_pos.mpr (by positivity : (0:ℝ) < 1+z k))).mpr
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one))⟩
  rw [edgeAttenuation,Matrix.of_apply]
  split
  · exact ⟨zero_lt_one,le_rfl⟩
  · exact ⟨mul_pos (he i).1 (he j).1,
      (mul_le_of_le_one_right (he i).1.le (he j).2).trans (he i).2⟩

theorem inverseCoeff_bound (hz : z ∈ orthant I) (u : Matrix I I ℂ)
    (g : (⊤ : Subgroup (Perm I))) :
    |inverseCoeff u z g| ≤ |probeWeights true 1 (-1) u g| := by
  rw [inverseCoeff,abs_mul,term,abs_of_pos (prod_pos fun _ _ => (attenuation_bounds hz _ _).1)]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (prod_le_one₀ (fun _ _ => (attenuation_bounds hz _ _).1.le)
      (fun _ _ => (attenuation_bounds hz _ _).2))

theorem inverseCoeff_inv (hu : u.IsHermitian) (z : I → ℝ) (g : (⊤ : Subgroup (Perm I))) :
    inverseCoeff u z g⁻¹ = inverseCoeff u z g := by
  rw [inverseCoeff,inverseCoeff,probe_inv true 1 (-1) hu,Subgroup.coe_inv]
  apply congrArg (probeWeights true 1 (-1) u g * ·)
  unfold term
  symm
  apply Fintype.prod_equiv g.val
  intro i
  rw [show g.val⁻¹ (g.val i) = i from g.val.symm_apply_apply i]
  by_cases he : i = g.val i
  · rw [← he]
  · rw [edgeAttenuation,Matrix.of_apply,Matrix.of_apply,ite_eq_right he,ite_eq_right (Ne.symm he),
      mul_comm]

theorem inverseCoeff_one (u : Matrix I I ℂ) (z : I → ℝ) :
    inverseCoeff u z 1 = 1 := by
  have he : ∀ i, edgeAttenuation z i i = 1 := fun _ => ite_eq_left rfl
  rw [inverseCoeff,Subgroup.coe_one,term_id he,mul_one]
  simp [probeWeights,cycleTerm,parityWeight,probeMatrix,phaseMatrix]

theorem inverseCoeff_pos (hz : z ∈ orthant I) {g : (⊤ : Subgroup (Perm I))}
    (hg : g.val.IsCycle) (hc : cycleCoefficient (-1) u g.val < 0) :
    0 < inverseCoeff u z g := by
  rw [inverseCoeff,probe_single_cycle _ _ _ _ _ hg,one_pow,one_mul]
  exact mul_pos (neg_pos.mpr hc) (prod_pos fun _ _ => (attenuation_bounds hz _ _).1)

theorem unitDet_probe (u : Matrix I I ℂ) (z : I → ℝ) (hA : ∀ i, A i i = 1) :
    let M := Matrix.of fun i j => edgeAttenuation z i j * A i j
    unitDet u A z = (probeMatrix true 1 (-1) u M).det.re := by
  intro M
  have hd (i : I) : M i i = 1 := by
    change edgeAttenuation z i i * A i i = 1
    rw [hA,mul_one]
    exact ite_eq_left rfl
  have e := probe_eval true 1 (-1) u hd
  rw [(principal_full _).2] at e
  change polynomial _ M = (1:ℝ) * _ at e
  rw [one_mul] at e
  rw [← e]
  simp only [unitDet,polynomial,inverseCoeff,term,M,Matrix.of_apply,prod_mul_distrib,mul_assoc]

theorem unitDet_scale (u : Matrix I I ℂ) (hz : z ∈ orthant I) (hA : ∀ i, A i i = 1) :
    (gaussianTest (-1) z u A).det.re = (∏ i, (1 + z i)) * unitDet u A z := by
  let M := Matrix.of fun i j => edgeAttenuation z i j * A i j
  let P := probeMatrix true 1 (-1) u M
  have hP : P = phaseMatrix (fun _ => 1) 1 u M := by simp [P,probeMatrix]
  let d := fun i => Real.sqrt (1+z i)
  let D := Matrix.diagonal fun i => (d i : ℂ)
  have hd (i : I) : 0 < d i := Real.sqrt_pos.mpr (add_pos zero_lt_one (hz i))
  have hm (i : I) : d i * d i = 1+z i := Real.mul_self_sqrt (add_pos zero_lt_one (hz i)).le
  have he : gaussianTest (-1) z u A = D * P * D := by
    rw [gaussian_form hz]
    ext i j
    rw [show (D * P * D) i j = (d i : ℂ) * P i j * (d j : ℂ) by
      rw [show D = _ from (rfl : D = Matrix.diagonal fun k => (d k : ℂ)),
        Matrix.mul_diagonal,Matrix.diagonal_mul]]
    by_cases h : i = j
    · subst j
      simp only [hP,phaseMatrix,Matrix.of_apply,↓reduceIte,
        mul_one,← Complex.ofReal_mul,hm,neg_one_mul,sub_neg_eq_add]
    · have hv : d i * d j * M i j = rescaleEdges z A i j := by
        change d i*d j*(edgeAttenuation z i j * A i j) = Real.sqrt (z i)*Real.sqrt (z j)*A i j
        rw [edgeAttenuation,Matrix.of_apply,ite_eq_right h]
        change d i*d j*((Real.sqrt (z i) / d i * (Real.sqrt (z j) / d j))*A i j) = _
        have hi := hd i
        have hj := hd j
        field_simp
      rw [hP,phaseMatrix,phaseMatrix,Matrix.of_apply,Matrix.of_apply,ite_eq_right h,ite_eq_right h,← hv]
      push_cast
      ring
  have hh : D.det * D.det = (↑(∏ i, (1 + z i) : ℝ) : ℂ) := by
    unfold D
    rw [Matrix.det_diagonal,← prod_mul_distrib,Complex.ofReal_prod]
    exact prod_congr rfl fun i _ => by rw [← Complex.ofReal_mul,hm]
  rw [he,Matrix.det_mul,Matrix.det_mul,mul_right_comm,hh,Complex.re_ofReal_mul,unitDet_probe u z hA]

end QuantumImmanantPetz
