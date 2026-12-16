module

public import QuantumImmanantPetz.SharedSymbols

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {a b c : I}

def halfPower (t : ℝ) := (1/2:ℝ)^t

def beforeCoeff (a b c : I) (t : ℝ) (i j : I) :=
  if i = c then halfPower t * (atom a j + atom b j) else atom i j

def afterCoeff (a b c : I) (t : ℝ) (i j : I) :=
  if i = c then (halfPower t)^2 * (atom a j + atom b j) +
    (halfPower t*(1-2*halfPower t)) * atom c j
  else if i = a ∨ i = b then halfPower t * atom i j else atom i j

def powerRows (P : Matrix I I ℝ) (t : ℝ) (i j : I) := (↑(P i j ^ t) : ℂ)

omit [Fintype I] in
theorem atom_power {t : ℝ} (ht : 0 < t) (i j : I) :
    (↑(atom i j ^ t):ℂ) = basisLetter i j := by
  unfold atom basisLetter
  split <;> simp [Real.zero_rpow ht.ne']

omit [Fintype I] in
theorem half_power {t : ℝ} (ht : 0 < t) (hab : a ≠ b) (x : I) :
    halfRow a b x ^ t = halfPower t * (atom a x + atom b x) := by
  by_cases ha : a = x
  · subst x
    simp [halfRow,atom,hab.symm,halfPower]
  by_cases hb : b = x
  · subst x
    simp [halfRow,atom,hab,halfPower]
  simp [halfRow,atom,ha,hb,Real.zero_rpow ht.ne']

theorem split_power_rows (hab : a ≠ b) (c : I) (v : I → I) {t : ℝ} (ht : 0 < t) :
    powerRows (splitInput a b c v) t =
      fun i x => ∑ j, (beforeCoeff a b c t (v i) j : ℂ) * basisLetter j x := by
  funext i x
  simp only [basisLetter,mul_ite,mul_one,mul_zero,sum_ite_eq',ite_eq_left (mem_univ _)]
  by_cases h : v i = c
  · have he : splitInput a b c v i = halfRow a b := ite_eq_left h
    rw [powerRows,he,beforeCoeff,ite_eq_left h,half_power ht hab]
  · have he : splitInput a b c v i = atom (v i) := ite_eq_right h
    rw [powerRows, he, beforeCoeff, ite_eq_right h, atom_power ht]
    by_cases hx : v i = x <;> simp [basisLetter, atom, hx]

theorem coeff_sum_basis (C : I → ℝ) (x : I) :
    (∑ j, (C j : ℂ)*sharedLetter a b c j x) =
      ((C x : ℂ) + (∑ j, if j = a ∨ j = b then (C j:ℂ) else 0)*basisLetter c x) := by
  have e (j : I) : (C j : ℂ) * sharedLetter a b c j x =
      (C j : ℂ)*basisLetter j x + (if j = a ∨ j = b then (C j:ℂ) else 0)*basisLetter c x := by
    rw [sharedLetter,mul_add]
    split
    · rfl
    · rw [zero_mul,mul_zero]
  simp_rw [e]
  rw [sum_add_distrib,← sum_mul]
  exact congrArg (· + _) (by simp [basisLetter])

theorem coeff_sum_shared (C : I → ℝ) (hab : a ≠ b) (c x : I) :
    (∑ j, (C j : ℂ)*sharedLetter a b c j x) =
      ((C x + (C a+C b)*atom c x : ℝ):ℂ) := by
  have e : (∑ j, if j = a ∨ j = b then (C j:ℂ) else 0) = (C a:ℂ) + C b := by
    have h : univ.filter (fun j => j = a ∨ j = b) = {a,b} := by ext; simp
    rw [← sum_filter,h,sum_insert (by simp [hab]),sum_singleton]
  rw [coeff_sum_basis, e, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_add]
  by_cases hx : c = x <;> simp [atom, basisLetter, hx]

omit [Fintype I] in
theorem half_mixture_power (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {t : ℝ} (ht : 0 < t) (x : I) :
    (halfRow a c x/2+halfRow b c x/2)^t =
      (halfPower t)^2*(atom a x+atom b x)+halfPower t*atom c x := by
  have he : (2⁻¹ / 2 : ℝ) ^ t = (halfPower t) ^ 2 := by
    rw [show (2⁻¹ / 2 : ℝ) = (1 / 2) * (1 / 2) by norm_num,
      Real.mul_rpow (by norm_num) (by norm_num), sq]
    rfl
  by_cases hx : a = x
  · subst x
    simp [halfRow, atom, hab.symm, hac.symm, he]
  by_cases hy : b = x
  · subst x
    simp [halfRow, atom, hab, hbc.symm, he]
  by_cases hz : c = x
  · subst x
    simp [halfRow, atom, hac, hbc, halfPower]
  simp [halfRow,atom,hx,hy,hz,Real.zero_rpow ht.ne']

theorem shared_power_rows (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (v : I → I) {t : ℝ} (ht : 0 < t) :
    powerRows (splitInput a b c v * sharedChannel a b c) t =
      fun i x => ∑ j, (afterCoeff a b c t (v i) j : ℂ)*sharedLetter a b c j x := by
  funext i x
  rw [powerRows,shared_output,coeff_sum_shared _ hab]
  apply congrArg Complex.ofReal
  by_cases h : v i = c
  · rw [ite_eq_left h,half_mixture_power hab hac hbc ht]
    simp only [afterCoeff,ite_eq_left h]
    have ha : atom a a = 1 := ite_eq_left rfl
    have hb : atom b b = 1 := ite_eq_left rfl
    rw [ha,hb,show atom b a = 0 from ite_eq_right hab.symm,show atom a b = 0 from ite_eq_right hab,
      show atom c a = 0 from ite_eq_right hac.symm,show atom c b = 0 from ite_eq_right hbc.symm]
    ring
  rw [ite_eq_right h]
  have he : sharedChannel a b c (v i) x =
      (if v i = a ∨ v i = b then halfRow (v i) c else atom (v i)) x := rfl
  rw [he]
  by_cases hy : v i = a ∨ v i = b
  · rw [ite_eq_left hy,half_power ht h]
    simp only [afterCoeff,ite_eq_right h,ite_eq_left hy]
    rcases hy with e|e
    · simp [e,atom,hab,mul_add]
    · simp [e,atom,hab.symm,mul_add]
  rw [ite_eq_right hy]
  simp only [afterCoeff,ite_eq_right h,ite_eq_right hy]
  rw [show atom (v i) a = 0 from ite_eq_right (fun e => hy (Or.inl e)),
    show atom (v i) b = 0 from ite_eq_right (fun e => hy (Or.inr e)),add_zero,
    zero_mul,add_zero]
  unfold atom
  split <;> simp [Real.zero_rpow ht.ne']

end QuantumImmanantPetz
