module

public import QuantumImmanantPetz.CycleExpansion

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Edge phases may vanish on unobserved pairs. The real cycle coefficient
uses each orientation once. Two-cycles have nonnegative coefficients
without any condition on longer cycles. -/

open Equiv.Perm

variable {I : Type} [Fintype I] [DecidableEq I]

def phaseMatrix (d : I → ℝ) (b : ℝ) (u : Matrix I I ℂ) (A : Matrix I I ℝ) : Matrix I I ℂ :=
  Matrix.of fun i j => if i = j then (d i : ℂ) else (b:ℂ)*u i j*(A i j : ℂ)

def cycleCoefficient (b : ℝ) (u : Matrix I I ℂ) (c : Perm I) : ℝ :=
  b ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re

def cycleMass (b : ℝ) (u : Matrix I I ℂ) (A : Matrix I I ℝ) (c : Perm I) : ℝ :=
  cycleCoefficient b u c * ∏ i ∈ c.support, A i (c i)

def phaseCondition (b : ℝ) (u : Matrix I I ℂ) : Prop :=
  ∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card → 0 ≤ cycleCoefficient b u c

variable {u : Matrix I I ℂ} {A B : Matrix I I ℝ} {c : Perm I} {b : ℝ}

omit [Fintype I] in
theorem phase_hermitian (d : I → ℝ) (b : ℝ) (hu : u.IsHermitian) (ha : A.IsSymm) :
    (phaseMatrix d b u A).IsHermitian := by
  apply Matrix.ext
  intro i j
  rw [Matrix.conjTranspose_apply]
  by_cases hij : i = j
  · subst j
    simp [phaseMatrix]
  · have e : A j i = A i j := ha.apply i j
    rw [phaseMatrix,Matrix.of_apply,Matrix.of_apply,ite_eq_right (Ne.symm hij),ite_eq_right hij,
      star_mul',star_mul',hu.apply,e]
    simp

theorem cycle_coefficient_swap (b : ℝ) (hu : u.IsHermitian) {i j : I} (hij : i ≠ j) :
    cycleCoefficient b u (swap i j) = b^2 * Complex.normSq (u i j) := by
  have e : u j i = star (u i j) := (hu.apply j i).symm
  rw [cycleCoefficient,support_swap hij,card_pair hij,
    prod_insert (notMem_singleton.mpr hij),prod_singleton,
    swap_apply_left,swap_apply_right,e,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]

theorem cycle_mass_swap (b : ℝ) (hu : u.IsHermitian) (ha : A.IsSymm) {i j : I} (hij : i ≠ j) :
    cycleMass b u A (swap i j) = b^2 * Complex.normSq (u i j) * A i j ^ 2 := by
  have e : A j i = A i j := ha.apply i j
  rw [cycleMass,cycle_coefficient_swap b hu hij,support_swap hij,
    prod_insert (notMem_singleton.mpr hij),prod_singleton,swap_apply_left,swap_apply_right,e,sq (A i j)]

theorem cycle_coefficient_nonneg (hu : u.IsHermitian) (hp : phaseCondition b u)
    (hc : c.IsCycle) : 0 ≤ cycleCoefficient b u c := by
  rcases (hc.two_le_card_support).eq_or_lt with h|h
  · obtain ⟨i,j,hij,rfl⟩ := card_support_eq_two.mp h.symm
    rw [cycle_coefficient_swap b hu hij]
    exact mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
  · exact hp c hc h

theorem cycle_mass_bounds (hu : u.IsHermitian) (hp : phaseCondition b u)
    (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j) (hc : c.IsCycle) :
    0 ≤ cycleMass b u A c ∧ cycleMass b u A c ≤ cycleMass b u B c := by
  have hn := cycle_coefficient_nonneg hu hp hc
  exact ⟨mul_nonneg hn (prod_nonneg fun _ _ => ha _ _),mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun _ _ => ha _ _) (fun _ _ => hab _ _)) hn⟩

theorem cycle_phase_prod (d : I → ℝ) (b : ℝ) (u : Matrix I I ℂ)
    (A : Matrix I I ℝ) (c : Perm I) :
    (∏ i ∈ c.support, phaseMatrix d b u A i (c i)) =
      (b:ℂ)^c.support.card * (∏ i ∈ c.support, u i (c i)) *
        ((∏ i ∈ c.support, A i (c i) : ℝ) : ℂ) := by
  have h : (∏ i ∈ c.support, phaseMatrix d b u A i (c i)) =
      ∏ i ∈ c.support, (b:ℂ)*u i (c i)*(A i (c i) : ℂ) :=
    prod_congr rfl fun _ hi => ite_eq_right (mem_support.mp hi).symm
  rw [h,prod_mul_distrib,prod_mul_distrib,prod_const,Complex.ofReal_prod]

theorem permanent_cycle_mass (d : I → ℝ) (b : ℝ) (u : Matrix I I ℂ) (A : Matrix I I ℝ)
    (c : Perm I) :
    (cycleTerm false (phaseMatrix d b u A) c.support c).re = cycleMass b u A c := by
  rw [cycleTerm,cycle_phase_prod, show parityWeight false c = 1 by rfl,one_mul,
    ← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.ofReal_re,Complex.re_ofReal_mul]
  rfl

theorem determinant_cycle_mass (d : I → ℝ) (b : ℝ) (u : Matrix I I ℂ) (A : Matrix I I ℝ)
    (hc : c.IsCycle) :
    (cycleTerm true (phaseMatrix d (-b) u A) c.support c).re = -cycleMass b u A c := by
  have es : parityWeight true c * ((-b:ℝ):ℂ)^c.support.card = -((b:ℂ)^c.support.card) := by
    have h : parityWeight true c = -(-1:ℂ)^c.support.card := by
      simp [parityWeight,hc.sign]
    rw [h,Complex.ofReal_neg,neg_mul,← mul_pow,neg_one_mul,neg_neg]
  rw [← permanent_cycle_mass d,cycleTerm,cycleTerm,cycle_phase_prod,cycle_phase_prod,
    show parityWeight false c = 1 by rfl,one_mul]
  rw [← mul_assoc,← mul_assoc,es,neg_mul,neg_mul,Complex.neg_re]

end QuantumImmanantPetz
