module

public import QuantumImmanantPetz.BinaryStates

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

def binary (c t : ℝ) : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ := ![binIn c t,binIn 1 0]

theorem binary_laws {c t : ℝ} (h : c^2+t^2=1) :
    (∀ i, (binary c t i).PosSemidef) ∧ (∀ i, (binary c t i).trace = 1) := by
  constructor
  · intro i
    fin_cases i
    · exact binIn_psd c t
    · exact binIn_psd 1 0
  · intro i
    fin_cases i
    · exact binIn_trace h
    · exact binIn_trace (by norm_num : (1:ℝ)^2+0^2=1)

theorem binary_deficit {a c t : ℝ} (h : c^2+t^2=1) (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    let ρ := binary c t
    let σ := outputs forgetFlag ρ
    (quantumArray a σ).permanent - (quantumArray a ρ).permanent ≤ 2*t^4 ∧
    ∀ i j, quantumArray a σ i j - quantumArray a ρ i j ≤ t^4 := by
  intro ρ σ
  obtain ⟨hp,hd⟩ := binary_laws h
  have ho (i : Fin 2) := push_psd forgetFlag (hp i)
  have ht (i : Fin 2) : (σ i).trace = 1 := (push_trace forgetFlag_tp _).trans (hd i)
  let B := quantumArray a σ
  let A := quantumArray a ρ
  have e₁ (i : Fin 2) : A i i = 1 := by
    change qOverlap a (binary c t i) (binary c t i) = 1
    rw [qOverlap_self (hp i),hd,Complex.one_re]
  have e₂ (i : Fin 2) : B i i = 1 := by
    change qOverlap a (push forgetFlag (binary c t i)) (push forgetFlag (binary c t i)) = 1
    have hti : (push forgetFlag (binary c t i)).trace = 1 := ht i
    rw [qOverlap_self (ho i), hti, Complex.one_re]
  have hg (i j : Fin 2) : B i j - A i j ≤ t^4 := by
    by_cases he : i = j
    · rw [he,e₁,e₂,sub_self]
      positivity
    have he' : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by
      omega
    rcases he' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change qOverlap a (push forgetFlag (binIn c t)) (push forgetFlag (binIn 1 0)) -
        qOverlap a (binIn c t) (binIn 1 0) ≤ _
      rw [bin_push,bin_push]
      exact bin_gap h ha
    · change qOverlap a (push forgetFlag (binIn 1 0)) (push forgetFlag (binIn c t)) -
        qOverlap a (binIn 1 0) (binIn c t) ≤ _
      rw [bin_push,bin_push,qOverlap_flip a (binOut 1 0),qOverlap_flip a (binIn 1 0)]
      exact bin_gap h ⟨sub_pos.mpr ha.2,sub_lt_self _ ha.1⟩
  refine ⟨?_,hg⟩
  have h₁ : B 0 1 * (B 1 0-A 1 0) ≤ t^4 :=
    (mul_le_mul_of_nonneg_left (hg 1 0) (qOverlap_nonneg (ho 0) (ho 1) a)).trans
      (mul_le_of_le_one_left (by positivity) (qOverlap_le_one (ho 0) (ho 1) (ht 0) (ht 1) ha))
  have h₂ : A 1 0 * (B 0 1-A 0 1) ≤ t^4 :=
    (mul_le_mul_of_nonneg_left (hg 0 1) (qOverlap_nonneg (hp 1) (hp 0) a)).trans
      (mul_le_of_le_one_left (by positivity) (qOverlap_le_one (hp 1) (hp 0) (hd 1) (hd 0) ha))
  change B.permanent - A.permanent ≤ _
  rw [perm_two,perm_two,e₁,e₁,e₂,e₂]
  linarith only [h₁,h₂]

set_option maxHeartbeats 1800000 in
theorem bin_test_in (c t : ℝ) : (binIn c t * exchange).trace.re = 2*c*t := by
  norm_num [binIn,halfPair,tiltStates,tiltIn,exchange,ray,Matrix.trace,Matrix.mul_apply,
    Fin.sum_univ_four,Complex.mul_re,Complex.mul_im]
  ring

set_option maxHeartbeats 1800000 in
theorem bin_test_out (c t : ℝ) (Z : Matrix (Fin 3) (Fin 3) ℂ) :
    (binOut c t * Z).trace.re =
      c^2/2*((Z 0 0).re+(Z 1 1).re) + t^2*(Z 2 2).re +
      c*t/2*((Z 0 2).re+(Z 1 2).re+((Z 2 0).re+(Z 2 1).re)) := by
  norm_num [binOut,halfPair,tiltOut,ray,Matrix.trace,Matrix.mul_apply,
    Fin.sum_univ_three,Complex.mul_re,Complex.mul_im]
  ring

theorem binary_test_bound {Z : Matrix (Fin 3) (Fin 3) ℂ} (hz : contractive Z) {c t : ℝ}
    (h : c^2+t^2=1) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    (binOut c t * Z).trace.re - (binOut 1 0 * Z).trace.re ≤ 3*c*t/2 + 2*t^2 := by
  have hd (i : Fin 3) : |(Z i i).re| ≤ 1 := by
    have e := element_le hz.1 i i
    rw [Matrix.one_apply_eq,Complex.one_re] at e
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs,one_pow]
    exact e
  rw [bin_test_out,bin_test_out,show c^2 = 1-t^2 by linarith]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (column_contraction hz)
    (row_contraction hz)) (mul_nonneg hc ht),
    mul_le_mul_of_nonneg_left (abs_le.mp (hd 0)).1 (sq_nonneg t),
    mul_le_mul_of_nonneg_left (abs_le.mp (hd 1)).1 (sq_nonneg t),
    mul_le_mul_of_nonneg_left (abs_le.mp (hd 2)).2 (sq_nonneg t)]

theorem binary_error {F : Type} [Fintype F] {R : F → Matrix (Fin 4) (Fin 3) ℂ}
    (hr : TP R) {c t : ℝ} (h : c^2+t^2=1) (hc : 1/2 ≤ c) (ht : 0 < t) (hu : t ≤ 1/16) :
    ∃ i, t/16 ≤ traceSize (push R (push forgetFlag (binary c t i)) - binary c t i) := by
  by_contra! hbad
  let Z := pull R exchange
  have he (b s : ℝ) (hv : traceSize (push R (push forgetFlag (binIn b s)) - binIn b s) < t/16) :
      |(binOut b s * Z).trace.re - 2*b*s| < t/16 := by
    have e := (traceSize_test _ exchange_test).trans_lt hv
    rw [Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re,bin_test_in,bin_push,← pull_trace] at e
    exact e
  have e₀ := (abs_lt.mp (he c t (hbad 0))).1
  have e₁ := (abs_lt.mp (he 1 0 (hbad 1))).2
  have hz : contractive Z := pull_contractive hr exchange_test
  linarith only [e₀,e₁,binary_test_bound hz h (by linarith) ht.le,
    mul_le_mul_of_nonneg_right hc ht.le,mul_le_mul_of_nonneg_right hu ht.le]

theorem two_obstruction {a g C : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (hg : 1/4 < g) (hc : 0 ≤ C) :
    ∃ (ρ : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) (V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ),
      (∀ i, (ρ i).PosSemidef) ∧ (∀ i, (ρ i).trace = 1) ∧ TP V ∧
      ∀ (F : Type) [Fintype F] (R : F → Matrix (Fin 4) (Fin 3) ℂ), TP R → ∃ i,
        C * ((quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent)^g <
          traceSize (push R (push V (ρ i)) - ρ i) := by
  obtain ⟨r,hr,hu,hsmall⟩ := beat_power (g := g) (d := 4) (k := 2) (C := 256*C)
    (by norm_num; linarith) (by positivity) (by norm_num)
  let t := r/16
  let c := Real.sqrt (1-t^2)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/16 := by unfold t; linarith
  have he : c^2+t^2 = 1 := by
    unfold c
    rw [Real.sq_sqrt (by nlinarith only [ht,ht'])]
    ring
  have hp : 1/2 ≤ c := Real.le_sqrt_of_sq_le (by nlinarith only [ht,ht'] : (1/2:ℝ)^2 ≤ 1-t^2)
  obtain ⟨h₁,h₂⟩ := binary_laws he
  refine ⟨binary c t,forgetFlag,h₁,h₂,forgetFlag_tp,?_⟩
  intro F _ R hR
  obtain ⟨i,hi⟩ := binary_error hR he hp ht ht'
  refine ⟨i,lt_of_lt_of_le ?_ hi⟩
  have hh := (binary_deficit he ha).1.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ht.le (show t ≤ r by unfold t; linarith) 4) (by norm_num : (0:ℝ) ≤ 2))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (sub_nonneg.mpr (quantum_permanent h₁ forgetFlag_tp ha)) hh (by linarith : 0 ≤ g)) hc)
  unfold t
  linarith only [hsmall]

end QuantumImmanantPetz
