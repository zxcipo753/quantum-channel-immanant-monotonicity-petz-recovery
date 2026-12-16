module

public import QuantumImmanantPetz.PrincipalMinors

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Comparing ratios of principal minors. The recursion avoids differentiating
determinants and uses positivity only at the two endpoints. -/

open Equiv.Perm

variable {I : Type} [Fintype I] [DecidableEq I]

def phaseMinor (d : I → ℝ) (b : ℝ) (u : Matrix I I ℂ) (A : Matrix I I ℝ)
    (s : Finset I) : ℝ :=
  (principalSum true (phaseMatrix d (-b) u A) s).re

variable {u : Matrix I I ℂ} {A B : Matrix I I ℝ} {d : I → ℝ} {b : ℝ}
    {s t : Finset I} {i : I}

theorem phaseMinor_step (h : (phaseMatrix d (-b) u A).PosDef) (hi : i ∈ s) :
    phaseMinor d b u A s = d i * phaseMinor d b u A (s.erase i) -
      ∑ c ∈ cyclesAt s i, cycleMass b u A c * phaseMinor d b u A (s \ c.support) := by
  have e := cycle_expansion true h.isHermitian hi
  have hd : phaseMatrix d (-b) u A i i = (d i : ℂ) := by simp [phaseMatrix]
  rw [hd,Complex.ofReal_re] at e
  unfold phaseMinor
  rw [e,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun c hc => ?_
  rw [determinant_cycle_mass d b u A (cyclesAt_iff.mp hc).2.1,neg_mul]

theorem phaseMinor_deficit (hP : (phaseMatrix d (-b) u A).PosDef)
    (hQ : (phaseMatrix d (-b) u B).PosDef) (hi : i ∈ s) :
    let P := phaseMinor d b u A
    let Q := phaseMinor d b u B
    P s * Q (s.erase i) - Q s * P (s.erase i) =
      ∑ c ∈ cyclesAt s i, (cycleMass b u B c * (Q (s \ c.support) * P (s.erase i)) -
        cycleMass b u A c * (P (s \ c.support) * Q (s.erase i))) := by
  intro P Q
  unfold P Q
  rw [phaseMinor_step hP hi,phaseMinor_step hQ hi,sub_mul,sub_mul,
    show ∀ a p q x y : ℝ, a*p*q-x-(a*q*p-y) = y-x by intros; ring,
    sum_mul,sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem complement_subset {c : Perm I} (hc : c ∈ cyclesAt s i) :
    s \ c.support ⊆ s.erase i := by
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  exact mem_erase.mpr ⟨fun he => hn (he.symm ▸ (cyclesAt_iff.mp hc).2.2),hx⟩

theorem phaseMinor_ratio (hu : u.IsHermitian) (hp : phaseCondition b u)
    (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j)
    (hP : (phaseMatrix d (-b) u A).PosDef) (hQ : (phaseMatrix d (-b) u B).PosDef)
    (s t : Finset I) (ht : t ⊆ s) :
    let P := phaseMinor d b u A
    let Q := phaseMinor d b u B
    Q s / P s ≤ Q t / P t := by
  intro P Q
  have p (v : Finset I) : 0 < P v := principal_pos hP _
  have q (v : Finset I) : 0 < Q v := principal_pos hQ _
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    by_cases eq : s = t
    · rw [eq]
    obtain ⟨j,hj,hn⟩ := Finset.not_subset.mp (show ¬s ⊆ t from
      fun hs => eq (Subset.antisymm hs ht))
    have hj' := ih (s.erase j) (erase_ssubset hj)
    have et : t ⊆ s.erase j :=
      fun x hx => mem_erase.mpr ⟨fun e => hn (e ▸ hx),ht hx⟩
    apply le_trans _ (hj' t et)
    rw [div_le_div_iff₀ (p _) (p _),mul_comm (Q (s.erase j))]
    apply sub_nonneg.mp
    have e := phaseMinor_deficit hP hQ hj
    change 0 ≤ phaseMinor d b u A s * phaseMinor d b u B (s.erase j) -
      phaseMinor d b u B s * phaseMinor d b u A (s.erase j)
    rw [e]
    refine sum_nonneg fun c hc => sub_nonneg.mpr ?_
    have z := (div_le_div_iff₀ (p _) (p _)).mp
      (ih (s.erase j) (erase_ssubset hj) _ (complement_subset hc))
    rw [mul_comm (Q (s.erase j))] at z
    obtain ⟨hnc,hmc⟩ := cycle_mass_bounds hu hp ha hab (cyclesAt_iff.mp hc).2.1
    exact mul_le_mul hmc z (mul_nonneg (p _).le (q _).le) (hnc.trans hmc)

theorem phase_det_monotone (hu : u.IsHermitian) (hp : phaseCondition b u)
    (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j)
    (hP : (phaseMatrix d (-b) u A).PosDef) (hQ : (phaseMatrix d (-b) u B).PosDef) :
    (phaseMatrix d (-b) u A).det.re⁻¹ ≤ (phaseMatrix d (-b) u B).det.re⁻¹ := by
  have h := phaseMinor_ratio hu hp ha hab hP hQ univ ∅ (empty_subset _)
  dsimp only [phaseMinor] at h
  rw [principal_empty,principal_empty,Complex.one_re,div_one] at h
  have hn := (div_le_one (principal_pos hP _)).mp h
  rw [← (principal_full _).2,← (principal_full _).2]
  exact (inv_le_inv₀ (principal_pos hP _) (principal_pos hQ _)).mpr hn

theorem phase_det_strict (hu : u.IsHermitian) (hp : phaseCondition b u)
    (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j)
    (hP : (phaseMatrix d (-b) u A).PosDef) (hQ : (phaseMatrix d (-b) u B).PosDef)
    {c : Perm I} (hc : c.IsCycle) (hchange : cycleMass b u A c < cycleMass b u B c) :
    (phaseMatrix d (-b) u A).det.re⁻¹ < (phaseMatrix d (-b) u B).det.re⁻¹ := by
  let P := phaseMinor d b u A
  let Q := phaseMinor d b u B
  have p (v : Finset I) : 0 < P v := principal_pos hP _
  have q (v : Finset I) : 0 < Q v := principal_pos hQ _
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr
    (show c.support ≠ ∅ from fun he => hc.ne_one (support_eq_empty_iff.mp he))
  let t := univ.erase j
  have h₀ (g : Perm I) (hg : g ∈ cyclesAt univ j) :
      P (univ \ g.support)*Q t ≤ Q (univ \ g.support)*P t := by
    rw [mul_comm _ (Q t)]
    exact (div_le_div_iff₀ (p _) (p _)).mp
      (phaseMinor_ratio hu hp ha hab hP hQ t _ (complement_subset hg))
  have hi : c ∈ cyclesAt univ j := cyclesAt_iff.mpr ⟨subset_univ _,hc,hj⟩
  have hr : Q univ / P univ < Q t / P t := by
    rw [div_lt_div_iff₀ (p _) (p _),mul_comm (Q t)]
    apply sub_pos.mp
    unfold P Q t
    rw [phaseMinor_deficit hP hQ (mem_univ j)]
    refine sum_pos' (fun g hg => sub_nonneg.mpr ?_) ⟨c,hi,sub_pos.mpr ?_⟩
    · obtain ⟨hn,hm⟩ := cycle_mass_bounds hu hp ha hab (cyclesAt_iff.mp hg).2.1
      exact mul_le_mul hm (h₀ g hg) (mul_nonneg (p _).le (q _).le) (hn.trans hm)
    · have hn := (cycle_mass_bounds hu hp ha hab hc).1
      exact (mul_le_mul_of_nonneg_left (h₀ c hi) hn).trans_lt
        (mul_lt_mul_of_pos_right hchange (mul_pos (q _) (p _)))
  have h₁ : Q t/P t ≤ Q ∅/P ∅ := phaseMinor_ratio hu hp ha hab hP hQ t ∅ (empty_subset _)
  have hz : Q ∅/P ∅ = 1 := by simp [Q,P,phaseMinor,principal_empty]
  have he := (div_lt_one (p _)).mp (hr.trans_le (h₁.trans_eq hz))
  rw [← (principal_full _).2,← (principal_full _).2]
  exact (inv_lt_inv₀ (principal_pos hP _) (principal_pos hQ _)).mpr he

theorem phase_det_edge (hu : u.IsHermitian) (hp : phaseCondition b u) (hb : b ≠ 0)
    (hA : A.IsSymm) (hB : B.IsSymm) (ha : ∀ i j, 0 ≤ A i j) (hab : ∀ i j, A i j ≤ B i j)
    (hP : (phaseMatrix d (-b) u A).PosDef) (hQ : (phaseMatrix d (-b) u B).PosDef)
    {j : I} (hij : i ≠ j) (huij : u i j ≠ 0) (hchange : A i j < B i j) :
    (phaseMatrix d (-b) u A).det.re⁻¹ < (phaseMatrix d (-b) u B).det.re⁻¹ := by
  apply phase_det_strict hu hp ha hab hP hQ (isCycle_swap hij)
  rw [cycle_mass_swap b hu hA hij,cycle_mass_swap b hu hB hij]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hchange (ha i j) (by decide : (2:ℕ) ≠ 0))
    (mul_pos (sq_pos_of_ne_zero hb) (Complex.normSq_pos.mpr huij))

end QuantumImmanantPetz
