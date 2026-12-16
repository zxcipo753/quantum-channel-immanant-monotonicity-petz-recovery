module

public import QuantumImmanantPetz.SevenOutput
public import QuantumImmanantPetz.SevenTensor

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Exact comparison for the seven internal vectors before and
after discarding the conjugate tensor factor. -/

def sevenScale (i : Fin 7) : ℂ := if i.val < 2 then 1 else ((Real.sqrt 2 : ℝ):ℂ)⁻¹

def sevenVector (z : ℂ) (i : Fin 7) : Fin 2 → ℂ :=
  ![sevenScale i*firstSeven i,sevenScale i*directSeven z i]

def doubleVector {I X : Type} (v : I → X → ℂ) (i : I) (k : X × X) :=
  v i k.1 * star (v i k.2)

theorem double_gram {I X : Type} [Fintype X] (v : I → X → ℂ) (i j : I) :
    innerArray (doubleVector v) (doubleVector v) i j = innerArray v v i j * innerArray v v j i := by
  simp only [innerArray,Matrix.of_apply,doubleVector,Fintype.sum_prod_type,star_mul,star_star]
  rw [sum_mul]
  simp_rw [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def scaleGram {I : Type} (s : I → ℂ) (M : Matrix I I ℂ) :=
  Matrix.of fun i j => s i*M i j*s j

theorem scaled_permanent {I : Type} [Fintype I] [DecidableEq I] (s : I → ℂ)
    (M : Matrix I I ℂ) :
    (scaleGram s M).permanent = (∏ i, s i*s i)*M.permanent := by
  rw [permanent_sum,permanent_sum,mul_sum]
  refine sum_congr rfl fun g _ => ?_
  simp only [term,scaleGram,Matrix.of_apply,prod_mul_distrib,Equiv.prod_comp g s]
  ring

theorem seven_gram {z : ℂ} (hz : IsPrimitiveRoot z 5) :
    innerArray (sevenVector z) (sevenVector z) = scaleGram sevenScale (rawSeven z) := by
  have hs (i : Fin 7) : star (sevenScale i) = sevenScale i := by
    unfold sevenScale
    split
    · exact star_one _
    · rw [Complex.star_def,map_inv₀,Complex.conj_ofReal]
  have he (i : Fin 7) : star (firstSeven i) = firstSeven i := by
    fin_cases i <;> first | exact star_zero _ | exact star_one _
  ext i j
  rw [innerArray,Matrix.of_apply,Fin.sum_univ_two]
  change star (sevenScale i*firstSeven i)*(sevenScale j*firstSeven j) +
    star (sevenScale i*directSeven z i)*(sevenScale j*directSeven z j) =
    sevenScale i*(firstSeven i*firstSeven j+dualSeven z i*directSeven z j)*sevenScale j
  rw [star_mul,star_mul,hs,he,fifth_conjugate hz]
  ring

theorem seven_tensor_gram {z : ℂ} (hz : IsPrimitiveRoot z 5) :
    innerArray (doubleVector (sevenVector z)) (doubleVector (sevenVector z)) =
      scaleGram (fun i => sevenScale i*sevenScale i) (tensorSeven z) := by
  ext i j
  rw [double_gram,seven_gram hz]
  simp only [scaleGram,Matrix.of_apply,tensorSeven]
  ring

theorem seven_scale_product : ∏ i, sevenScale i*sevenScale i = (1:ℂ)/32 := by
  have h : ((Real.sqrt 2 : ℝ):ℂ)⁻¹ * ((Real.sqrt 2 : ℝ):ℂ)⁻¹ = 1/2 := by
    rw [← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
    norm_num
  have he (i : Fin 7) : sevenScale i * sevenScale i = if i.val < 2 then (1:ℂ) else 1/2 := by
    unfold sevenScale
    split
    · exact one_mul _
    · exact h
  simp_rw [he]
  norm_num [Fin.prod_univ_succ]

theorem seven_permanents {z : ℂ} (hz : IsPrimitiveRoot z 5) :
    let v := sevenVector z
    (innerArray v v).permanent = 45 ∧
      (innerArray (doubleVector v) (doubleVector v)).permanent = 6185/128 := by
  intro v
  unfold v
  rw [seven_gram hz,seven_tensor_gram hz,scaled_permanent,scaled_permanent,
    rawSeven_permanent z (fifth_relation hz),tensorSeven_permanent z (fifth_relation hz)]
  have he : (∏ i, (sevenScale i*sevenScale i)*(sevenScale i*sevenScale i)) = (1:ℂ)/32*(1/32) := by
    rw [prod_mul_distrib,seven_scale_product]
  rw [he,seven_scale_product]
  constructor <;> norm_num

theorem seven_drop {z : ℂ} (hz : IsPrimitiveRoot z 5) {u : Fin 7 → ℂ}
    (hu : ∀ i, Complex.normSq (u i) = 1/7) :
    let v := sevenVector z
    port u (innerArray (doubleVector v) (doubleVector v)) - port u (innerArray v v) =
      (425:ℂ)/(128*7^7) := by
  intro v
  have he : ∀ i, Complex.normSq (u i) = 1/Fintype.card (Fin 7) := by
    simpa only [Fintype.card_fin,Nat.cast_ofNat] using hu
  obtain ⟨h₁,h₂⟩ := seven_permanents hz
  rw [balanced_bunching u he,balanced_bunching u he,h₁,h₂,Fintype.card_fin]
  norm_num

end QuantumImmanantPetz
