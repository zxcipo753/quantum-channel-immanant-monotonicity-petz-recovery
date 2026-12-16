module

public import QuantumImmanantPetz.QuantumSharpness
public import QuantumImmanantPetz.Phases

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X]

theorem ray_diagonal {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) {u p : X → ℝ}
    (hu : ∑ i, u i ^ 2 = 1) (hp : Law p) :
    qOverlap a (ray u) (diagonalState p) = ∑ i, u i ^ 2 * p i ^ (1-a) := by
  rw [qOverlap,projection_power (ray_psd _) (ray_idem hu) ha.1,diagonal_power hp,diagonalState,
    Matrix.trace,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_diagonal,ray,Matrix.of_apply,← Complex.ofReal_mul,
    Complex.ofReal_re,pow_two]

theorem qOverlap_flip (a : ℝ) (A B : Matrix X X ℂ) : qOverlap a A B = qOverlap (1-a) B A := by
  rw [qOverlap,qOverlap,sub_sub_cancel,Matrix.trace_mul_comm]

def rareIn (t : ℝ) : Fin 4 → ℝ := ![0,0,1-t,t]
def rareOut (t : ℝ) : Fin 3 → ℝ := ![0,1-t,t]

def rareStates (c t : ℝ) : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![tiltStates c t 0,tiltStates 1 0 0,diagonalState (rareIn t)]

theorem rareIn_law {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : Law (rareIn t) := by
  constructor
  · intro i
    fin_cases i <;> norm_num [rareIn] <;> linarith only [ht.1,ht.2]
  · norm_num [rareIn,Fin.sum_univ_four]

theorem rareOut_law {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : Law (rareOut t) := by
  constructor
  · intro i
    fin_cases i <;> norm_num [rareOut] <;> linarith only [ht.1,ht.2]
  · norm_num [rareOut,Fin.sum_univ_three]

theorem rare_push (t : ℝ) :
    push forgetFlag (diagonalState (rareIn t)) = diagonalState (rareOut t) := by
  ext i j
  simp only [push, Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [forgetFlag, rareIn, rareOut, diagonalState, Fin.sum_univ_four]

theorem rare_laws {c t : ℝ} (h : c^2+t^2=1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∀ i, (rareStates c t i).PosSemidef) ∧ (∀ i, (rareStates c t i).trace = 1) := by
  constructor
  · intro i
    fin_cases i
    · exact ray_psd _
    · exact ray_psd _
    · exact diagonal_psd (rareIn_law ht)
  · intro i
    fin_cases i
    · exact ray_trace (tiltIn_unit h 0)
    · exact ray_trace (tiltIn_unit (by norm_num : (1:ℝ)^2+0^2 = 1) 0)
    · exact diagonal_trace (rareIn_law ht)

theorem rare_contact {a c t : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (h : c^2+t^2 = 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    qOverlap a (tiltStates c t 0) (diagonalState (rareIn t)) = 0 ∧
    qOverlap a (ray (tiltOut c t 0)) (diagonalState (rareOut t)) = t^2*t^(1-a) := by
  constructor
  · rw [tiltStates,ray_diagonal ha (tiltIn_unit h 0) (rareIn_law ht)]
    norm_num [Fin.sum_univ_four,tiltIn,rareIn,Real.zero_rpow (sub_pos.mpr ha.2).ne']
  · rw [ray_diagonal ha (tiltOut_unit h 0) (rareOut_law ht)]
    norm_num [Fin.sum_univ_three,tiltOut,rareOut,Real.zero_rpow (sub_pos.mpr ha.2).ne']

theorem rare_zero_contact {a t : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    qOverlap a (tiltStates 1 0 0) (diagonalState (rareIn t)) = 0 ∧
    qOverlap a (ray (tiltOut 1 0 0)) (diagonalState (rareOut t)) = 0 := by
  have h : (1:ℝ)^2+0^2 = 1 := by norm_num
  constructor
  · rw [tiltStates,ray_diagonal ha (tiltIn_unit h 0) (rareIn_law ht)]
    norm_num [Fin.sum_univ_four,tiltIn,rareIn,Real.zero_rpow (sub_pos.mpr ha.2).ne']
  · rw [ray_diagonal ha (tiltOut_unit h 0) (rareOut_law ht)]
    norm_num [Fin.sum_univ_three,tiltOut,rareOut,Real.zero_rpow (sub_pos.mpr ha.2).ne']

theorem rare_pair {a c t : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (h : c^2+t^2=1) :
    qOverlap a (tiltStates c t 0) (tiltStates 1 0 0) = c^2 ∧
    qOverlap a (ray (tiltOut c t 0)) (ray (tiltOut 1 0 0)) = c^2 := by
  have h' : (1:ℝ)^2+0^2 = 1 := by norm_num
  constructor
  · unfold tiltStates
    rw [ray_overlap ha (tiltIn_unit h 0) (tiltIn_unit h' 0)]
    norm_num [Fin.sum_univ_four,tiltIn]
  · rw [ray_overlap ha (tiltOut_unit h 0) (tiltOut_unit h' 0)]
    norm_num [Fin.sum_univ_three,tiltOut]

theorem rare_permanent {X : Type} [Fintype X] [DecidableEq X]
    {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) {ρ : Fin 3 → Matrix X X ℂ}
    (hp : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1)
    {x y z : ℝ} (e₁ : qOverlap a (ρ 0) (ρ 1) = x)
    (e₂ : qOverlap (1-a) (ρ 0) (ρ 1) = x)
    (e₃ : qOverlap a (ρ 0) (ρ 2) = y) (e₄ : qOverlap (1-a) (ρ 0) (ρ 2) = z)
    (e₅ : qOverlap a (ρ 1) (ρ 2) = 0) :
    (quantumArray a ρ).permanent = 1+x^2+y*z := by
  have hz : qOverlap a (ρ 2) (ρ 1) = 0 := by
    apply le_antisymm _ (qOverlap_nonneg (hp 2) (hp 1) a)
    by_contra! h
    exact (qOverlap_reverse ha (hp 2) (hp 1) h).ne' e₅
  have hd (i : Fin 3) : qOverlap a (ρ i) (ρ i) = 1 := by
    rw [qOverlap_self (hp i),ht,Complex.one_re]
  rw [perm_three]
  simp only [quantumArray,Matrix.of_apply,hd,e₁,e₃,e₅,hz,qOverlap_flip a (ρ 1) (ρ 0),
    qOverlap_flip a (ρ 2) (ρ 0),e₂,e₄]
  ring

theorem rare_deficit {a c t : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (h : c^2+t^2 = 1)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    (quantumArray a (outputs forgetFlag (rareStates c t))).permanent -
      (quantumArray a (rareStates c t)).permanent = t^5 := by
  have hb : 1-a ∈ Set.Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ha.2,sub_lt_self _ ha.1⟩
  have hu : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  obtain ⟨hp,hd⟩ := rare_laws h hu
  have e := rare_permanent ha hp hd (rare_pair ha h).1 (rare_pair hb h).1
    (rare_contact ha h hu).1 (rare_contact hb h hu).1 (rare_zero_contact ha hu).1
  let σ := outputs forgetFlag (rareStates c t)
  have he : σ 0 = ray (tiltOut c t 0) := forgetFlag_push _ _ _
  have hf : σ 1 = ray (tiltOut 1 0 0) := forgetFlag_push _ _ _
  have hg : σ 2 = diagonalState (rareOut t) := rare_push _
  have e' := rare_permanent (ρ := σ) (x := c^2) (y := t^2*t^(1-a)) (z := t^2*t^(1-(1-a)))
    ha (fun i => push_psd forgetFlag (hp i)) (fun i => (push_trace forgetFlag_tp _).trans (hd i))
    (by rw [he,hf]; exact (rare_pair ha h).2)
    (by rw [he,hf]; exact (rare_pair hb h).2)
    (by rw [he,hg]; exact (rare_contact ha h hu).2)
    (by rw [he,hg]; exact (rare_contact hb h hu).2)
    (by rw [hf,hg]; exact (rare_zero_contact ha hu).2)
  change (quantumArray a σ).permanent - _ = _
  rw [e',e,sub_sub_cancel]
  have er : t^(1-a)*t^a = t := by rw [← Real.rpow_add ht.1,sub_add_cancel,Real.rpow_one]
  linear_combination t^4 * er

end QuantumImmanantPetz
