module

public import QuantumImmanantPetz.HalfProjections

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {X : Type} [Fintype X]

def halfPair (A B : Matrix X X ℂ) := (1/2:ℂ) • (A+B)

theorem orthogonal_rays {u v : X → ℝ} (h : ∑ i, u i*v i = 0) : ray u * ray v = 0 := by
  ext i j
  rw [ray_pair,h,mul_zero,zero_mul,Complex.ofReal_zero,Matrix.zero_apply]

theorem halfPair_pow {u v : X → ℝ} (hu : ∑ i, u i ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1)
    (he : ∑ i, u i * v i = 0) :
    halfPair (ray u) (ray v) * halfPair (ray u) (ray v) = (1/2:ℂ) • halfPair (ray u) (ray v) := by
  have he' : ∑ i, v i * u i = 0 := by simpa only [mul_comm] using he
  unfold halfPair
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,ray_idem hu,
    ray_idem hv,orthogonal_rays he,orthogonal_rays he',add_zero,zero_add]

def binIn (c t : ℝ) := halfPair (tiltStates c t 0) (tiltStates c t 2)

def binOut (c t : ℝ) := halfPair (ray (tiltOut c t 0)) (ray (tiltOut c t 2))

theorem bin_push (c t : ℝ) : push forgetFlag (binIn c t) = binOut c t := by
  have h (A B : Matrix (Fin 4) (Fin 4) ℂ) :
      push forgetFlag (A+B) = push forgetFlag A + push forgetFlag B := by
    simp only [push,Matrix.mul_add,Matrix.add_mul,sum_add_distrib]
  unfold binIn binOut tiltStates halfPair
  rw [push_smul,h,forgetFlag_push,forgetFlag_push]

theorem binIn_psd (c t : ℝ) : (binIn c t).PosSemidef :=
  ((ray_psd (tiltIn c t 0)).add (ray_psd (tiltIn c t 2))).smul
    (show (0:ℂ) ≤ 1/2 from by
      have h : ((1/2 : ℝ) : ℂ) = 1/2 := by push_cast; rfl
      rw [← h]
      exact Complex.zero_le_real.mpr (by norm_num))

theorem binIn_trace {c t : ℝ} (h : c^2+t^2 = 1) : (binIn c t).trace = 1 := by
  rw [binIn,halfPair,Matrix.trace_smul,Matrix.trace_add,tiltStates,tiltStates,
    ray_trace (tiltIn_unit h 0),ray_trace (tiltIn_unit h 2),smul_eq_mul]
  norm_num

theorem binIn_square {c t : ℝ} (h : c^2+t^2 = 1) :
    binIn c t * binIn c t = (1/2:ℂ) • binIn c t :=
  halfPair_pow (tiltIn_unit h 0) (tiltIn_unit h 2) (by norm_num [Fin.sum_univ_four,tiltIn])

theorem binOut_square : binOut 1 0 * binOut 1 0 = (1/2:ℂ) • binOut 1 0 :=
  halfPair_pow (tiltOut_unit (by norm_num : (1:ℝ)^2+0^2 = 1) 0)
    (tiltOut_unit (by norm_num : (1:ℝ)^2+0^2 = 1) 2) (by norm_num [Fin.sum_univ_three,tiltOut])

theorem binOut_psd (c t : ℝ) : (binOut c t).PosSemidef := by
  rw [← bin_push]
  exact push_psd _ (binIn_psd c t)

def perpendicular (c t : ℝ) : Fin 3 → ℝ := ![t,t,-c]

def plane (c t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  1 - (((1+t^2)⁻¹ : ℝ) : ℂ) • ray (perpendicular c t)

theorem plane_psd {c t : ℝ} (h : c^2+t^2 = 1) : (plane c t).PosSemidef := by
  let P := ray (perpendicular c t)
  have hp : P*P = ((1+t^2 : ℝ) : ℂ) • P := by
    have he : ∑ i, perpendicular c t i * perpendicular c t i = 1+t^2 := by
      norm_num [perpendicular,Fin.sum_univ_three]
      linarith only [h]
    ext i j
    unfold P
    rw [ray_pair,he,Matrix.smul_apply,smul_eq_mul,ray,Matrix.of_apply,← Complex.ofReal_mul]
    congr 1
    ring
  let Q := (((1+t^2)⁻¹ : ℝ) : ℂ) • P
  have hq : Qᴴ = Q := by
    have he : Pᴴ = P := (ray_psd _).isHermitian.eq
    unfold Q
    rw [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,he]
  have he : Q * Q = Q := by
    unfold Q
    rw [Matrix.smul_mul,Matrix.mul_smul,hp,smul_smul _ ((1+t^2 : ℝ) : ℂ),
      ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one, one_smul]
  have m := Matrix.posSemidef_conjTranspose_mul_self (1-Q)
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hq,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,he,sub_self,sub_zero] at m
  exact m

theorem plane_support (c t : ℝ) : binOut c t * plane c t = binOut c t := by
  have e (i : Fin 4) (hi : i = 0 ∨ i = 2) : ray (tiltOut c t i) * ray (perpendicular c t) = 0 := by
    apply orthogonal_rays
    rcases hi with rfl|rfl <;> norm_num [Fin.sum_univ_three,perpendicular,tiltOut] <;> ring
  rw [plane,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,binOut,halfPair,
    Matrix.smul_mul,Matrix.add_mul,e 0 (Or.inl rfl),e 2 (Or.inr rfl),add_zero,smul_zero,
    smul_zero,sub_zero]

theorem plane_trace (c t : ℝ) :
    (plane c t * binOut 1 0).trace.re = 1 - (1+t^2)⁻¹*t^2 := by
  rw [plane, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul]
  have h1 : (binOut 1 0).trace.re = 1 := by
    norm_num [binOut, halfPair, ray, tiltOut, Matrix.trace, Fin.sum_univ_three,
      Complex.mul_re, Complex.mul_im]
  have h2 : (ray (perpendicular c t) * binOut 1 0).trace.re = t ^ 2 := by
    norm_num [binOut, halfPair, ray, perpendicular, tiltOut, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_three, Complex.mul_re, Complex.mul_im]
    ring
  rw [h1, h2]

theorem bin_first (c t : ℝ) : (binOut c t * binOut 1 0).trace.re = c^2/2 := by
  norm_num [binOut,halfPair,ray,tiltOut,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,
    Complex.mul_re,Complex.mul_im]
  ring

theorem bin_source {a c t : ℝ} (h : c^2+t^2 = 1) (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    qOverlap a (binIn c t) (binIn 1 0) = c^2 := by
  rw [half_overlap (binIn_psd _ _) (binIn_psd _ _) (binIn_square h)
    (binIn_square (by norm_num)) ha]
  norm_num [binIn,halfPair,tiltStates,ray,tiltIn,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_four,
    Complex.mul_re,Complex.mul_im]
  ring

theorem bin_gap {a c t : ℝ} (h : c^2+t^2=1) (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    qOverlap a (binOut c t) (binOut 1 0) - qOverlap a (binIn c t) (binIn 1 0) ≤ t^4 := by
  have e := half_upper (binOut_psd c t) (binOut_psd 1 0) binOut_square (plane_psd h)
    (plane_support c t) ha
  rw [bin_first,plane_trace] at e
  rw [bin_source h ha]
  have h' : 1-(1+t^2)⁻¹*t^2 = c^2 + t^4/(1+t^2) := by
    rw [show c^2 = 1-t^2 by linarith]
    have hp : 0 < 1+t^2 := by positivity
    field_simp
    ring
  rw [h'] at e
  have hl : (1-a)*(t^4/(1+t^2)) ≤ t^4 :=
    (mul_le_of_le_one_left (by positivity) (sub_le_self 1 ha.1.le)).trans
      (div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg t)))
  linarith only [hl,e]

end QuantumImmanantPetz
