module

public import QuantumImmanantPetz.PhotonExpansion

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The first two vectors are the coordinate vectors. The other
five have second coordinates given by consecutive fifth roots.
The diagonal normalization is applied after the permanent expansion. -/

def firstSeven : Fin 7 → ℂ := ![1,0,1,1,1,1,1]
def directSeven (z : ℂ) : Fin 7 → ℂ := ![0,1,1,z,z^2,z^3,z^4]
def dualSeven (z : ℂ) : Fin 7 → ℂ := ![0,1,1,z^4,z^3,z^2,z]
def rawSeven (z : ℂ) : Matrix (Fin 7) (Fin 7) ℂ := Matrix.of fun i j =>
  firstSeven i * firstSeven j + dualSeven z i * directSeven z j
def tensorSeven (z : ℂ) : Matrix (Fin 7) (Fin 7) ℂ := Matrix.of fun i j =>
  rawSeven z i j * rawSeven z j i

theorem fifth_relation {z : ℂ} (hz : IsPrimitiveRoot z 5) :
    z^4+z^3+z^2+z+1 = 0 := by
  have e := hz.geom_sum_eq_zero (by decide)
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one] at e
  linear_combination e

theorem fifth_conjugate {z : ℂ} (hz : IsPrimitiveRoot z 5) :
    ∀ i, star (directSeven z i) = dualSeven z i := by
  have h : star z * z = 1 := by
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
      hz.norm'_eq_one (by decide),one_pow,Complex.ofReal_one]
  have hp := hz.pow_eq_one
  have k : star z = z^4 := by
    linear_combination z^4 * h - star z * hp
  intro i
  fin_cases i
  · exact star_zero _
  · exact star_one _
  · exact star_one _
  · exact k
  · change star (z^2) = z^3
    rw [star_pow,k]
    linear_combination z^3 * hp
  · change star (z^3) = z^2
    rw [star_pow,k]
    linear_combination (z^7+z^2)*hp
  · change star (z^4) = z
    rw [star_pow,k]
    linear_combination (z^11+z^6+z)*hp

theorem rawSeven_star {z : ℂ} (hz : IsPrimitiveRoot z 5) (i j : Fin 7) :
    star (rawSeven z i j) = rawSeven z j i := by
  have e (k : Fin 7) : star (firstSeven k) = firstSeven k := by
    fin_cases k <;> first | exact star_zero _ | exact star_one _
  have h (k : Fin 7) : star (dualSeven z k) = directSeven z k := by
    rw [← fifth_conjugate hz,star_star]
  rw [rawSeven,Matrix.of_apply,Matrix.of_apply,star_add,star_mul,star_mul,
    e,e,h,fifth_conjugate hz]

end QuantumImmanantPetz
