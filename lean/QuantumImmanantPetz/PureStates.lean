module

public import QuantumImmanantPetz.FlagBound

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X]

theorem projection_power {A : Matrix X X ℂ} (ha : A.PosSemidef) (he : A*A = A)
    {b : ℝ} (hb : 0 < b) : cfc (fun x : ℝ => x^b) A = A := by
  have e := spectrum_mul_same ha (levels ha) (levels ha)
  rw [diagonalize,he] at e
  have h := e.symm.trans (diagonalize ha).symm
  have h' := congrArg (fun B : Matrix X X ℂ => (basis ha)ᴴ * B * basis ha) h
  dsimp only [spectrumMatrix] at h'
  rw [frame_entry, frame_entry] at h'
  have r (i : X) : levels ha i ^ b = levels ha i := by
    have m := congrFun (congrFun h' i) i
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Complex.ofReal_inj] at m
    by_cases h₀ : levels ha i = 0
    · rw [h₀,Real.zero_rpow hb.ne']
    · have h₁ := mul_left_cancel₀ h₀ (m.trans (mul_one _).symm)
      rw [h₁,Real.one_rpow]
  rw [← spectral_power ha]
  simp only [r,diagonalize]

def ray (u : X → ℝ) : Matrix X X ℂ := Matrix.of fun i j => ((u i * u j : ℝ) : ℂ)

omit [DecidableEq X] in
theorem ray_psd (u : X → ℝ) : (ray u).PosSemidef := by
  have e : ray u = Matrix.vecMulVec (fun i => (u i : ℂ)) (star (fun i => (u i : ℂ))) := by
    ext i j
    change ((u i * u j : ℝ) : ℂ) = (u i : ℂ) * star (u j : ℂ)
    rw [Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul]
  rw [e]
  exact Matrix.posSemidef_vecMulVec_self_star _

omit [DecidableEq X] in
theorem ray_trace {u : X → ℝ} (h : ∑ i, u i ^ 2 = 1) : (ray u).trace = 1 := by
  simp only [Matrix.trace,Matrix.diag_apply,ray,Matrix.of_apply,← Complex.ofReal_sum,
    ← pow_two,h,Complex.ofReal_one]

omit [DecidableEq X] in
theorem ray_pair (u v : X → ℝ) (i j : X) :
    (ray u * ray v) i j = ((u i * (∑ k, u k * v k) * v j : ℝ) : ℂ) := by
  rw [Matrix.mul_apply,mul_sum,sum_mul,Complex.ofReal_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [ray,Matrix.of_apply,Complex.ofReal_mul]
  ring

omit [DecidableEq X] in
theorem ray_idem {u : X → ℝ} (h : ∑ i, u i ^ 2 = 1) : ray u * ray u = ray u := by
  ext i j
  rw [ray_pair]
  simp only [← pow_two,h,mul_one,ray,Matrix.of_apply]

theorem ray_overlap {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) {u v : X → ℝ}
    (hu : ∑ i, u i ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1) :
    qOverlap a (ray u) (ray v) = (∑ i, u i * v i)^2 := by
  rw [qOverlap,projection_power (ray_psd _) (ray_idem hu) ha.1,
    projection_power (ray_psd _) (ray_idem hv) (sub_pos.mpr ha.2),Matrix.trace,Complex.re_sum,
    pow_two,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,ray_pair,Complex.ofReal_re]
  ring

def tiltIn (c t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![c,t,0,0; c,-t,0,0; 0,0,c,t; 0,0,c,-t]

def tiltOut (c t : ℝ) : Matrix (Fin 4) (Fin 3) ℝ :=
  !![c,0,t; c,0,-t; 0,c,t; 0,c,-t]

def forgetFlag : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ :=
  ![!![1,0,0,0; 0,0,0,0; 0,1,0,0],!![0,0,0,0; 0,0,1,0; 0,0,0,1]]

theorem forgetFlag_tp : TP forgetFlag := by
  unfold TP
  rw [Fin.sum_univ_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [forgetFlag,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_three,
      Matrix.one_apply]

set_option maxHeartbeats 1600000 in
theorem forgetFlag_push (c t : ℝ) (i : Fin 4) :
    push forgetFlag (ray (tiltIn c t i)) = ray (tiltOut c t i) := by
  ext j k
  simp only [push, Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [forgetFlag, ray, tiltIn, tiltOut, Fin.sum_univ_four]

theorem tiltIn_unit {c t : ℝ} (h : c^2+t^2 = 1) (i : Fin 4) :
    ∑ k, tiltIn c t i k ^ 2 = 1 := by
  fin_cases i <;> norm_num [tiltIn,Fin.sum_univ_four] <;> linarith only [h]

theorem tiltOut_unit {c t : ℝ} (h : c^2+t^2 = 1) (i : Fin 4) :
    ∑ k, tiltOut c t i k ^ 2 = 1 := by
  fin_cases i <;> norm_num [tiltOut,Fin.sum_univ_three] <;> linarith only [h]

def tiltStates (c t : ℝ) (i : Fin 4) := ray (tiltIn c t i)

set_option maxHeartbeats 1600000 in
theorem tilt_arrays {a c t : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (h : c^2+t^2 = 1) :
    quantumArray a (tiltStates c t) = flagged ((1-2*t^2)^2) 0 ∧
    quantumArray a (outputs forgetFlag (tiltStates c t)) = flagged ((1-2*t^2)^2) (t^4) := by
  have he : c*c = 1 - t^2 := by linarith only [h]
  constructor
  · ext i j
    change qOverlap a (ray (tiltIn c t i)) (ray (tiltIn c t j)) = _
    rw [ray_overlap ha (tiltIn_unit h i) (tiltIn_unit h j)]
    by_cases hij : i = j
    · subst j
      have h1 : ∑ k, tiltIn c t i k * tiltIn c t i k = 1 := by
        simp_rw [← pow_two]; exact tiltIn_unit h i
      rw [h1, one_pow]
      fin_cases i <;> rfl
    · fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
      all_goals (simp [tiltIn, flagged, Fin.sum_univ_four, he]; try ring)
  · ext i j
    change qOverlap a (push forgetFlag (ray (tiltIn c t i)))
      (push forgetFlag (ray (tiltIn c t j))) = _
    rw [forgetFlag_push,forgetFlag_push,ray_overlap ha (tiltOut_unit h i) (tiltOut_unit h j)]
    by_cases hij : i = j
    · subst j
      have h1 : ∑ k, tiltOut c t i k * tiltOut c t i k = 1 := by
        simp_rw [← pow_two]; exact tiltOut_unit h i
      rw [h1, one_pow]
      fin_cases i <;> rfl
    · fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
      all_goals (simp [tiltOut, flagged, Fin.sum_univ_three, he]; try ring)

end QuantumImmanantPetz
