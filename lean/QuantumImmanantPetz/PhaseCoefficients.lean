module

public import QuantumImmanantPetz.PositiveNeighborhood

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! In both tests we minimize a real polynomial. Its coefficient on a
single cycle is a negative multiple of the signed cycle coefficient. -/

variable {I : Type} [Fintype I] [DecidableEq I]

def probeMatrix (alt : Bool) (d b : ℝ) (u : Matrix I I ℂ) (A : Matrix I I ℝ) :=
  phaseMatrix (fun _ => d) (if alt then -b else b) u A

def probeWeights (alt : Bool) (d b : ℝ) (u : Matrix I I ℂ)
    (g : (⊤ : Subgroup (Perm I))) : ℝ :=
  (if alt then 1 else -1) * (cycleTerm alt (probeMatrix alt d b u
    (Matrix.of fun _ _ => 1)) univ g.val).re

theorem probe_inv (alt : Bool) (d b : ℝ) {u : Matrix I I ℂ} (hu : u.IsHermitian)
    (g : (⊤ : Subgroup (Perm I))) : probeWeights alt d b u g⁻¹ = probeWeights alt d b u g := by
  have h : (probeMatrix alt d b u (Matrix.of fun _ _ => 1)).IsHermitian :=
    phase_hermitian _ _ hu (Matrix.ext fun _ _ => rfl)
  have e := cycle_term_inv alt h (g := g.val) (s := univ) (pinned_iff.mpr (subset_univ _))
  rw [probeWeights,probeWeights,Subgroup.coe_inv,e,Complex.star_def,Complex.conj_re]

theorem probe_term (alt : Bool) (d b : ℝ) (u : Matrix I I ℂ) {A : Matrix I I ℝ}
    (ha : ∀ i, A i i = 1) (g : Perm I) :
    cycleTerm alt (probeMatrix alt d b u A) univ g =
      cycleTerm alt (probeMatrix alt d b u (Matrix.of fun _ _ => 1)) univ g *
        ((term A g : ℝ) : ℂ) := by
  let N := probeMatrix alt d b u (Matrix.of fun _ _ => 1)
  have e (i : I) : probeMatrix alt d b u A i (g i) = N i (g i) * (A i (g i) : ℂ) := by
    by_cases hi : i = g i
    · rw [← hi,ha,Complex.ofReal_one,mul_one]
      simp [N,probeMatrix,phaseMatrix]
    · simp [N,probeMatrix,phaseMatrix,hi]
  simp only [cycleTerm,term,e,prod_mul_distrib,Complex.ofReal_prod,N,mul_assoc]

theorem probe_eval (alt : Bool) (d b : ℝ) (u : Matrix I I ℂ) {A : Matrix I I ℝ}
    (ha : ∀ i, A i i = 1) :
    polynomial (probeWeights alt d b u) A =
      (if alt then 1 else -1) * (principalSum alt (probeMatrix alt d b u A) univ).re := by
  have h : pinnedPerms (univ : Finset I) = univ := by
    ext g
    rw [pinned_iff]
    exact iff_of_true (subset_univ _) (mem_univ _)
  rw [principalSum,h,Complex.re_sum,mul_sum,polynomial]
  apply Fintype.sum_equiv Subgroup.topEquiv.toEquiv
  intro g
  change probeWeights alt d b u g * term A g.val =
    _ * (cycleTerm alt (probeMatrix alt d b u A) univ g.val).re
  rw [probe_term alt d b u ha,probeWeights,mul_comm _ (↑(term A g.val) : ℂ),
    Complex.re_ofReal_mul]
  ring

theorem probe_single_cycle (alt : Bool) (d b : ℝ) (u : Matrix I I ℂ)
    (g : (⊤ : Subgroup (Perm I))) (hg : g.val.IsCycle) :
    probeWeights alt d b u g =
      -(d ^ (univ \ g.val.support).card * cycleCoefficient b u g.val) := by
  let A : Matrix I I ℝ := Matrix.of fun _ _ => 1
  let M := probeMatrix alt d b u A
  have e : (∏ i ∈ univ \ g.val.support, M i (g.val i)) =
      (d:ℂ) ^ (univ \ g.val.support).card := by
    rw [← prod_const]
    refine prod_congr rfl fun i hi => ?_
    rw [Perm.notMem_support.mp (mem_sdiff.mp hi).2]
    exact ite_eq_left rfl
  have h : cycleTerm alt M univ g.val =
      (↑(d ^ (univ \ g.val.support).card) : ℂ) * cycleTerm alt M g.val.support g.val := by
    rw [cycleTerm,cycleTerm,← prod_sdiff (subset_univ g.val.support),e,Complex.ofReal_pow]
    ring
  have hm : cycleMass b u A g.val = cycleCoefficient b u g.val := by
    simp [cycleMass,A]
  change (if alt then 1 else -1) * (cycleTerm alt M univ g.val).re = _
  rw [h,Complex.re_ofReal_mul]
  unfold M probeMatrix
  cases alt
  · change (-1:ℝ) * (_ * (cycleTerm false (phaseMatrix (fun _ => d) b u A)
      g.val.support g.val).re) = _
    rw [permanent_cycle_mass,hm,neg_one_mul]
  · change (1:ℝ) * (_ * (cycleTerm true (phaseMatrix (fun _ => d) (-b) u A)
      g.val.support g.val).re) = _
    rw [determinant_cycle_mass _ _ _ _ hg,hm,one_mul,mul_neg]

theorem local_phase_necessary {alt : Bool} {d b : ℝ} {u : Matrix I I ℂ}
    {U : Set (Matrix I I ℝ)} (hU : IsOpen U) (h₀ : Matrix.of (atom (I := I)) ∈ U)
    (hu : u.IsHermitian) (hd : 0 < d) (hl : localClassical (probeWeights alt d b u) U) :
    phaseCondition b u := by
  intro c hc hn
  let g : (⊤ : Subgroup (Perm I)) := ⟨c,Subgroup.mem_top c⟩
  have e := symmetric_cycle_sign hU h₀ hl (probe_inv alt d b hu) g hc hn
  rw [probe_single_cycle _ _ _ _ g hc,neg_nonpos] at e
  exact nonneg_of_mul_nonneg_right e (pow_pos hd _)

end QuantumImmanantPetz
