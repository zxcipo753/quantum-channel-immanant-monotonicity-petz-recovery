module

public import QuantumImmanantPetz.Wick

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Conditional photon counts in independent coherent modes.
For signed tests the conditional sum is taken first. When the joint
test is absolutely integrable this is also the joint expectation. -/

open MeasureTheory

def photonMass (a : ℝ) (n : ℕ) := Real.exp (-a) * (a^n / (Nat.factorial n : ℝ))

theorem count_sum {f : ℕ → ℝ} {b : ℝ} (h : HasSum f b) :
    (∫ n, f n ∂Measure.count) = b := by
  have hi : Integrable f Measure.count := integrable_count_iff.mpr h.summable.norm
  rw [integral_countable hi]
  simpa [measureReal_def] using h.tsum_eq

theorem photon_generator (a t : ℝ) :
    HasSum (fun n => photonMass a n * (1+t)^n) (Real.exp (t*a)) := by
  have h : HasSum (fun n : ℕ => (a*(1+t))^n / (Nat.factorial n : ℝ))
      (Real.exp (a*(1+t))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have he (n : ℕ) : photonMass a n * (1+t)^n =
      Real.exp (-a) * ((a*(1+t))^n / (Nat.factorial n : ℝ)) := by
    rw [photonMass,mul_pow]
    ring
  simp_rw [he]
  have e := h.mul_left (Real.exp (-a))
  rwa [← Real.exp_add,show -a + a*(1+t) = t*a by ring] at e

theorem photon_total (a : ℝ) : HasSum (photonMass a) 1 := by
  simpa only [add_zero,one_pow,mul_one,zero_mul,Real.exp_zero] using photon_generator a 0

theorem photon_factorial (a : ℝ) (r : ℕ) :
    HasSum (fun n => photonMass a n * (n.descFactorial r : ℝ)) (a^r) := by
  rw [← hasSum_nat_add_iff' r]
  have hz : (∑ n ∈ range r, photonMass a n * (n.descFactorial r : ℝ)) = 0 := by
    apply sum_eq_zero
    intro n hn
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (mem_range.mp hn),Nat.cast_zero,mul_zero]
  rw [hz,sub_zero]
  have he (n : ℕ) : photonMass a (n+r) * ((n+r).descFactorial r : ℝ) =
      photonMass a n * a^r := by
    have e := Nat.factorial_mul_descFactorial (Nat.le_add_left r n)
    rw [Nat.add_sub_cancel] at e
    have he : (Nat.factorial n : ℝ) * ((n+r).descFactorial r : ℝ) =
        (Nat.factorial (n+r) : ℝ) := by exact_mod_cast e
    have hn : (0:ℝ) < Nat.factorial n := by positivity
    have hk : (0:ℝ) < Nat.factorial (n+r) := by positivity
    rw [photonMass,photonMass,pow_add]
    field_simp
    rw [← he]
    ring
  simp_rw [he]
  simpa only [one_mul] using (photon_total a).mul_right (a^r)

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def jointCounts (a : I → ℝ) (n : I → ℕ) := ∏ i, photonMass (a i) (n i)

def conditionalCounts (a : I → ℝ) (f : (I → ℕ) → ℝ) :=
  ∫ n, jointCounts a n * f n ∂Measure.pi (fun _ : I => (Measure.count : Measure ℕ))

omit [DecidableEq I] in
theorem conditional_product (a : I → ℝ) (f : I → ℕ → ℝ) (b : I → ℝ)
    (h : ∀ i, HasSum (fun n => photonMass (a i) n * f i n) (b i)) :
    conditionalCounts a (fun n => ∏ i, f i (n i)) = ∏ i, b i := by
  unfold conditionalCounts jointCounts
  simp_rw [← prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i n => photonMass (a i) n * f i n)]
  exact prod_congr rfl fun i _ => count_sum (h i)

omit [DecidableEq I] in
theorem counts_probability {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (∀ n, 0 ≤ jointCounts a n) ∧ conditionalCounts a (fun _ => 1) = 1 := by
  refine ⟨fun n => prod_nonneg fun i _ => ?_,?_⟩
  · exact mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg (ha i) _) (by positivity))
  · simpa only [prod_const_one] using conditional_product a (fun _ _ => 1) (fun _ => 1)
      (fun i => by simpa only [mul_one] using photon_total (a i))

omit [DecidableEq I] in
theorem count_generator (a z : I → ℝ) (b : ℝ) :
    conditionalCounts a (fun n => ∏ i, (1+b*z i)^(n i)) =
      Real.exp (b * ∑ i, z i * a i) := by
  rw [conditional_product a (fun i n => (1+b*z i)^n) (fun i => Real.exp (b*z i*a i))
    (fun i => photon_generator _ _),← Real.exp_sum,mul_sum]
  simp only [mul_assoc]

omit [DecidableEq J] in
theorem count_factorial (a : I → ℝ) (f : J → I) :
    conditionalCounts a (fun n => ∏ i, ((n i).descFactorial (Fintype.card {j // f j = i}) : ℝ)) =
      ∏ j, a (f j) := by
  rw [conditional_product a (fun i n => (n.descFactorial (Fintype.card {j // f j = i}) : ℝ))
    (fun i => a i ^ Fintype.card {j // f j = i}) (fun i => photon_factorial _ _),
    ← Fintype.prod_fiberwise' f a]
  simp only [prod_const,card_univ]

def opticalCountTest (H : Matrix I I ℂ) (f : (I → ℕ) → ℝ) :=
  ∫ x : I → ℂ, complexGaussian x * conditionalCounts (intensity H x) f

theorem optical_factorial (f : J → I) {H : Matrix I I ℂ} (hh : H.PosSemidef) :
    (opticalCountTest H (fun n => ∏ i,
      ((n i).descFactorial (Fintype.card {j // f j = i}) : ℝ)) : ℂ) =
        (copyMatrix f H).permanent := by
  unfold opticalCountTest
  simp_rw [count_factorial _ f]
  exact wick_moment f hh

theorem optical_generator {u : Matrix I I ℂ} {A : Matrix I I ℝ} {b : ℝ} {z : I → ℝ}
    (hc : (covariance u A).PosSemidef) (hz : ∀ i, 0 ≤ z i)
    (hb : b = 1 ∨ b = -1) (hp : (gaussianTest b z u A).PosDef) :
    opticalCountTest (covariance u A) (fun n => ∏ i, (1+b*z i)^(n i)) =
      (gaussianTest b z u A).det.re⁻¹ := by
  unfold opticalCountTest
  simp_rw [count_generator _ z b]
  exact gaussian_expectation hc hz hb hp

end QuantumImmanantPetz
