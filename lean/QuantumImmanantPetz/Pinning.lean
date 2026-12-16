module

public import QuantumImmanantPetz.RareLabel

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

def localTest : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0,1,0,0; 1,0,0,0; 0,0,0,0; 0,0,0,0]

def localSupport : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1,0,0,0; 0,1,0,0; 0,0,0,0; 0,0,0,0]

theorem localTest_star : localTestᴴ = localTest := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [localTest,Matrix.conjTranspose_apply]

theorem localTest_sq : localTest * localTest = localSupport := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [localTest,localSupport,Matrix.mul_apply,Fin.sum_univ_four]

theorem local_bounds : contractive localTest ∧ contractive localSupport := by
  have h : localSupportᴴ = localSupport := by
    rw [← localTest_sq,Matrix.conjTranspose_mul,localTest_star]
  have e : localSupport * localSupport = localSupport := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [localSupport,Matrix.mul_apply,Fin.sum_univ_four]
  have hp : (1-localSupport).PosSemidef := by
    have he : (1-localSupport)ᴴ*(1-localSupport) = 1-localSupport := by
      rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,h,Matrix.sub_mul,
        Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,e,sub_self,sub_zero]
    rw [← he]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  simp only [contractive,localTest_star,localTest_sq,h,e]
  exact ⟨⟨hp,hp⟩,hp,hp⟩

theorem element_le {M U : Matrix (Fin 3) (Fin 3) ℂ} (h : (M-Uᴴ*U).PosSemidef)
    (i j : Fin 3) : (U i j).re ^ 2 ≤ (M j j).re := by
  have e := (Complex.nonneg_iff.mp (h.diag_nonneg (i := j))).1
  rw [Matrix.sub_apply,Complex.sub_re,Matrix.mul_apply,Complex.re_sum] at e
  simp only [Matrix.conjTranspose_apply,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re] at e
  rw [pow_two]
  exact (Complex.re_sq_le_normSq _).trans ((single_le_sum
    (f := fun k => Complex.normSq (U k j)) (fun _ _ => Complex.normSq_nonneg _) (mem_univ i)).trans
    (sub_nonneg.mp e))

variable {F : Type} [Fintype F] {R : F → Matrix (Fin 4) (Fin 3) ℂ}

theorem pin_offdiag (hr : TP R) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (he : traceSize (push R (diagonalState (rareOut t)) - diagonalState (rareIn t)) < t/16) :
    (pull R localTest 0 2).re ≤ 1/4 := by
  let M := pull R localSupport
  let Z := pull R localTest
  have hd : (M-Zᴴ*Z).PosSemidef := by
    have h := compression_defect hr localTest
    rw [localTest_star,localTest_sq] at h
    change (pull R localSupport-(pull R localTest)ᴴ*pull R localTest).PosSemidef
    rw [h]
    exact Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_conjTranspose_mul_self _
  have hx := (traceSize_test _ local_bounds.2).trans_lt he
  rw [Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re,← pull_trace] at hx
  have hb : (diagonalState (rareIn t)*localSupport).trace.re = 0 := by
    norm_num [diagonalState,rareIn,localSupport,Matrix.trace,Matrix.diagonal_mul,Fin.sum_univ_four]
  have ho : (diagonalState (rareOut t) * M).trace.re =
      (1-t)*(M 1 1).re + t*(M 2 2).re := by
    norm_num [diagonalState,rareOut,Matrix.trace,Matrix.diagonal_mul,Fin.sum_univ_three,Complex.mul_re]
  rw [hb,sub_zero] at hx
  have haux := (le_abs_self _).trans_lt hx
  change (diagonalState (rareOut t) * M).trace.re < _ at haux
  rw [ho] at haux
  have hn : 0 ≤ (M 1 1).re := (sq_nonneg _).trans (element_le hd 0 1)
  have h₂ : (M 2 2).re ≤ (1/4)^2 := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [haux,mul_nonneg (sub_nonneg.mpr hu) hn]
  exact le_of_sq_le_sq ((element_le hd 0 2).trans h₂) (by norm_num)

theorem pin_contrast (R : F → Matrix (Fin 4) (Fin 3) ℂ) (c t : ℝ) :
    let Z := pull R localTest
    let f := fun i => ((push R (push forgetFlag (rareStates c t i)) - rareStates c t i)
      * localTest).trace.re
    f 0 - f 1 = 2*c*t*(Z 0 2).re + t^2*(Z 2 2).re +
      (c^2-1)*(Z 0 0).re - 2*c*t := by
  intro Z f
  have hz : Zᴴ = Z := by unfold Z; rw [← pull_adjoint,localTest_star]
  have e : (Z 2 0).re = (Z 0 2).re := by
    have he := congrArg Complex.re (congrFun (congrFun hz 0) 2)
    rwa [Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_re] at he
  have r (b s : ℝ) :
      ((push R (push forgetFlag (tiltStates b s 0)) - tiltStates b s 0) * localTest).trace.re =
      b^2*(Z 0 0).re + 2*b*s*(Z 0 2).re + s^2*(Z 2 2).re - 2*b*s := by
    rw [Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re,← pull_trace,tiltStates,forgetFlag_push]
    change (ray (tiltOut b s 0) * Z).trace.re - _ = _
    norm_num [ray,tiltOut,tiltIn,localTest,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_four,
      Fin.sum_univ_three,Complex.mul_re,e]
    ring
  have h₀ : f 0 = _ := r c t
  have h₁ : f 1 = _ := r 1 0
  rw [h₀,h₁]
  ring

theorem rare_error (hr : TP R) {c t : ℝ} (h : c^2+t^2 = 1)
    (hc : 1/2 ≤ c) (ht : 0 < t) (hu : t ≤ 1/8) :
    ∃ i, t/16 ≤ traceSize (push R (push forgetFlag (rareStates c t i)) - rareStates c t i) := by
  by_contra! hbad
  have he : traceSize (push R (diagonalState (rareOut t)) - diagonalState (rareIn t)) < t/16 := by
    rw [← rare_push]
    exact hbad 2
  let Z := pull R localTest
  have hm : (Z 0 2).re ≤ 1/4 := pin_offdiag hr ht (by linarith) he
  have hz : contractive Z := pull_contractive hr local_bounds.1
  have hd (i : Fin 3) : |(Z i i).re| ≤ 1 := by
    have hl := element_le hz.1 i i
    rw [Matrix.one_apply_eq,Complex.one_re] at hl
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs,one_pow]
    exact hl
  let f := fun i => ((push R (push forgetFlag (rareStates c t i)) - rareStates c t i)
    * localTest).trace.re
  have hf (i : Fin 3) : |f i| < t/16 := (traceSize_test _ local_bounds.1).trans_lt (hbad i)
  have hs : f 0 - f 1 = 2*c*t*(Z 0 2).re + t^2*(Z 2 2).re +
      (c^2-1)*(Z 0 0).re - 2*c*t := pin_contrast R c t
  rw [show c^2-1 = -t^2 by linarith] at hs
  have ht' := mul_le_mul_of_nonneg_right hc ht.le
  have he' : 0 ≤ c*t := by linarith
  linarith only [ht,hs,(abs_lt.mp (hf 0)).1,(abs_lt.mp (hf 1)).2, ht',
    mul_le_mul_of_nonneg_left hm he', mul_le_mul_of_nonneg_right hu ht.le,
    mul_le_mul_of_nonneg_left (abs_le.mp (hd 0)).1 (sq_nonneg t),
    mul_le_mul_of_nonneg_left (abs_le.mp (hd 2)).2 (sq_nonneg t)]

theorem three_obstruction {a g C : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (hg : 1/5 < g) (hc : 0 ≤ C) :
    ∃ (ρ : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ),
      (∀ i, (ρ i).PosSemidef) ∧ (∀ i, (ρ i).trace = 1) ∧ TP V ∧
      ∀ (D : Type) [Fintype D] (S : D → Matrix (Fin 4) (Fin 3) ℂ), TP S → ∃ i,
        C * ((quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent)^g <
          traceSize (push S (push V (ρ i)) - ρ i) := by
  obtain ⟨r,hr,hu,hsmall⟩ := beat_power (g := g) (d := 5) (k := 1) (C := 128*C)
    (by norm_num; linarith) (by positivity) zero_le_one
  rw [one_mul] at hsmall
  let t := r/8
  let c := Real.sqrt (1-t^2)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/8 := by unfold t; linarith
  have he : c^2+t^2 = 1 := by
    unfold c
    rw [Real.sq_sqrt (by nlinarith only [ht,ht'])]
    ring
  have hp : 1/2 ≤ c := Real.le_sqrt_of_sq_le (by nlinarith only [ht,ht'] : (1/2:ℝ)^2 ≤ 1-t^2)
  obtain ⟨h₁,h₂⟩ := rare_laws he ⟨ht.le,by linarith⟩
  refine ⟨rareStates c t,forgetFlag,h₁,h₂,forgetFlag_tp,?_⟩
  intro D _ S hS
  obtain ⟨i,hi⟩ := rare_error hS he hp ht ht'
  refine ⟨i,lt_of_lt_of_le ?_ hi⟩
  rw [rare_deficit ha he ⟨ht,by linarith⟩]
  have h0 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (pow_nonneg ht.le 5)
    (pow_le_pow_left₀ ht.le (show t ≤ r by unfold t; linarith) 5) (show 0 ≤ g by linarith)) hc
  apply lt_of_le_of_lt h0
  unfold t
  linarith only [hsmall]

end QuantumImmanantPetz
