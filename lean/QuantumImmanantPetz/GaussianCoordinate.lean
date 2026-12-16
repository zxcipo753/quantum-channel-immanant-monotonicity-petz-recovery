module

public import QuantumImmanantPetz.InverseExpectation

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Rotation kills unequal powers in a single complex coordinate.
The diagonal integral is the radial gamma integral. -/

open MeasureTheory
open scoped Real

def wickCoordinate (m n : ℕ) (z : ℂ) : ℂ :=
  star z ^ m * z ^ n * (↑(Real.exp (-‖z‖^2) / π) : ℂ)

theorem wickCoordinate_continuous (m n : ℕ) : Continuous (wickCoordinate m n) := by
  unfold wickCoordinate
  fun_prop

theorem wick_radial (m : ℕ) :
    (∫ z : ℂ, ‖z‖^m * (Real.exp (-‖z‖^2) / π)) =
      Real.Gamma (((m:ℝ)+2)/2) := by
  have h := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := (m:ℝ))
    (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) m; linarith)
  simp_rw [Real.rpow_natCast,Real.rpow_two] at h
  simp_rw [← mul_div_assoc]
  rw [integral_div,h]
  field_simp

theorem wick_integrable (m n : ℕ) : Integrable (wickCoordinate m n) := by
  apply (integrable_norm_iff (wickCoordinate_continuous m n).aestronglyMeasurable).mp
  have h (z : ℂ) : ‖wickCoordinate m n z‖ =
      ‖z‖^(m+n) * (Real.exp (-‖z‖^2) / π) := by
    rw [wickCoordinate,norm_mul,norm_mul,norm_pow,norm_pow,norm_star,
      Complex.norm_real,Real.norm_of_nonneg (by positivity),pow_add]
  simp_rw [h]
  apply Integrable.of_integral_ne_zero
  rw [wick_radial]
  exact (Real.Gamma_pos_of_pos (by positivity)).ne'

theorem wick_balanced (m : ℕ) :
    (∫ z : ℂ, wickCoordinate m m z) = (Nat.factorial m : ℂ) := by
  have e (z : ℂ) : wickCoordinate m m z =
      ((‖z‖^(2*m) * (Real.exp (-‖z‖^2) / π) : ℝ) : ℂ) := by
    rw [wickCoordinate,← mul_pow,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq,pow_mul]
    simp only [Complex.ofReal_mul,Complex.ofReal_pow]
  simp_rw [e]
  rw [integral_complex_ofReal,wick_radial,
    show ((↑(2*m) : ℝ)+2)/2 = (m:ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial]
  norm_cast

theorem rotate_lebesgue {ξ : ℂ} (hξ : ‖ξ‖ = 1) {f : ℂ → ℂ} (hf : Continuous f) :
    (∫ z : ℂ, f (ξ * z)) = ∫ z : ℂ, f z := by
  let L := (ξ • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).restrictScalars ℝ
  have hd : L.det = 1 := by
    unfold L
    rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply,LinearMap.det_smul,
      Module.finrank_self,pow_one,LinearMap.det_id,mul_one,Complex.normSq_eq_norm_sq,hξ,one_pow]
  have hμ := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (f := L) (volume : Measure ℂ) (by rw [hd]; exact one_ne_zero)
  have e := integral_map (μ := (volume : Measure ℂ))
    L.continuous_of_finiteDimensional.aemeasurable hf.aestronglyMeasurable
  rw [hμ,hd,inv_one,abs_one,ENNReal.ofReal_one,one_smul] at e
  exact e.symm

theorem wick_unbalanced {m n : ℕ} (hmn : m ≠ n) :
    (∫ z : ℂ, wickCoordinate m n z) = 0 := by
  let k := m+n+1
  let ξ := Complex.exp (2 * π * Complex.I / k)
  have hk : k ≠ 0 := Nat.succ_ne_zero _
  have hξ : IsPrimitiveRoot ξ k := Complex.isPrimitiveRoot_exp _ hk
  have hr := hξ.norm'_eq_one hk
  have hn : ξ ^ m ≠ ξ ^ n :=
    fun h => hmn (hξ.pow_inj (by unfold k; omega) (by unfold k; omega) h)
  have hu : ξ * star ξ = 1 := by
    rw [mul_comm,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq,hr,one_pow,Complex.ofReal_one]
  have h (z : ℂ) : ξ ^ m * wickCoordinate m n (ξ*z) =
      ξ ^ n * wickCoordinate m n z := by
    rw [wickCoordinate,wickCoordinate,norm_mul,hr,one_mul,star_mul,mul_pow,mul_pow]
    calc
      _ = (ξ * star ξ)^m * (ξ^n * (star z ^ m * z ^ n *
            (↑(Real.exp (-‖z‖^2) / π) : ℂ))) := by rw [mul_pow]; ring
      _ = _ := by rw [hu,one_pow,one_mul]
  refine (mul_eq_zero.mp (show (ξ^m-ξ^n) * (∫ z : ℂ, wickCoordinate m n z) = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr hn)
  rw [sub_mul,sub_eq_zero]
  conv_lhs => rw [← rotate_lebesgue hr (wickCoordinate_continuous m n)]
  rw [← integral_const_mul,← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall h)

theorem wick_coordinate (m n : ℕ) :
    (∫ z : ℂ, wickCoordinate m n z) =
      (if m = n then (Nat.factorial m : ℂ) else 0) := by
  split
  · subst n
    exact wick_balanced m
  · exact wick_unbalanced ‹m ≠ n›

end QuantumImmanantPetz
