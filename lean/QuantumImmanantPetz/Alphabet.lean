module

public import QuantumImmanantPetz.ConicReduction

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! The diagonal coordinates of each column already record row
mass. Off-diagonal ordered pairs, or unordered pairs at the midpoint,
give the remaining coordinates for conic reduction. -/

variable {I X Y : Type} [Fintype X] [Fintype Y]
    {P : Matrix I X ℝ} {a : ℝ}

theorem extend_laws (hp : Stoch P) (ha : 0 < a) (hc : Fintype.card X ≤ Fintype.card Y) :
    ∃ Q : Matrix I Y ℝ, Stoch Q ∧ overlaps a Q = overlaps a P := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let Q := Matrix.of fun i => Function.extend e (P i) (0 : Y → ℝ)
  have hv (i : I) (x : X) : Q i (e x) = P i x := e.injective.extend_apply _ _ _
  have hz (i : I) (y : Y) (hy : ¬∃ x, e x = y) : Q i y = 0 :=
    Function.extend_apply' _ _ _ hy
  refine ⟨Q,fun i => ⟨fun y => ?_,?_⟩,?_⟩
  · by_cases h : ∃ x, e x = y
    · obtain ⟨x,rfl⟩ := h
      rw [hv]
      exact (hp i).1 x
    rw [hz i y h]
  · exact (sum_extend_zero_of_injective (P i) e.injective (fun x => mem_univ (e x))).trans (hp i).2
  · apply Matrix.ext
    intro i j
    have he (y : Y) : ker a (Q i y) (Q j y) =
        Function.extend e (fun x => ker a (P i x) (P j x)) (0 : Y → ℝ) y := by
      by_cases h : ∃ x, e x = y
      · obtain ⟨x,rfl⟩ := h
        rw [hv,hv,e.injective.extend_apply]
      rw [hz i _ h,ker_zero_left ha,Function.extend_apply' _ _ _ h]
      rfl
    simp only [overlaps,Matrix.of_apply,overlap,he]
    exact sum_extend_zero_of_injective _ e.injective (fun x => mem_univ (e x))

theorem compress_laws {J : Type} [Fintype J] (hp : Stoch P) (ha : 0 < a)
    (v : X → J → ℝ) (r : I → I → J) (hv : ∀ x i j, v x (r i j) = ker a (P i x) (P j x))
    (hc : Fintype.card J ≤ Fintype.card Y) :
    ∃ Q : Matrix I Y ℝ, Stoch Q ∧ overlaps a Q = overlaps a P := by
  obtain ⟨s,hs,w,hw,h⟩ := reduce_coordinates v
  let Q : Matrix I s ℝ := Matrix.of fun i x => w x.val * P i x.val
  have he (i j : I) : overlaps a Q i j = overlaps a P i j := by
    have e := h (r i j)
    simp_rw [hv] at e
    refine Eq.trans (sum_congr rfl fun x _ => ?_) e
    change ker a (w x.val * P i x.val) (w x.val * P j x.val) = _
    rw [ker_mul a (hw _ x.property) (hw _ x.property) ((hp i).1 _) ((hp j).1 _),
      ker_diag a (hw _ x.property)]
  have hq : Stoch Q := by
    intro i
    have hn (x : s) : 0 ≤ Q i x := mul_nonneg (hw _ x.property) ((hp i).1 _)
    refine ⟨hn,?_⟩
    calc
      _ = overlaps a Q i i := sum_congr rfl fun x _ => (ker_diag a (hn x)).symm
      _ = 1 := (he i i).trans (overlap_self _ (hp i))
  have hcard : Fintype.card s ≤ Fintype.card Y := by rw [Fintype.card_coe]; exact hs.trans hc
  obtain ⟨R,hr,er⟩ := extend_laws hq ha hcard
  exact ⟨R,hr,er.trans (Matrix.ext he)⟩

variable [Fintype I]

theorem directed_alphabet (hp : Stoch P) (ha : 0 < a) :
    ∃ Q : Matrix I (Fin (Fintype.card I ^ 2)) ℝ, Stoch Q ∧ overlaps a Q = overlaps a P := by
  apply compress_laws hp ha (fun x (p : I × I) => ker a (P p.1 x) (P p.2 x))
    Prod.mk (fun _ _ _ => rfl)
  rw [Fintype.card_fin,Fintype.card_prod,pow_two]

theorem symmetric_alphabet (hp : Stoch P) :
    ∃ Q : Matrix I (Fin ((Fintype.card I + 1).choose 2)) ℝ,
      Stoch Q ∧ overlaps (1/2) Q = overlaps (1/2) P := by
  have h (x : X) (i j : I) : ker (1/2) (P i x) (P j x) = ker (1/2) (P j x) (P i x) := by
    rw [ker,ker,show (1:ℝ)-1/2 = 1/2 by norm_num,mul_comm]
  let v := fun x => Sym2.lift ⟨fun i j => ker (1/2) (P i x) (P j x),h x⟩
  apply compress_laws hp (by norm_num : (0:ℝ) < 1/2) v Sym2.mk (fun _ _ _ => rfl)
  rw [Sym2.card,Fintype.card_fin]

def alphabetSize (I : Type) [Fintype I] (a : ℝ) :=
  if a = 1/2 then (Fintype.card I + 1).choose 2 else Fintype.card I ^ 2

theorem small_alphabet (hp : Stoch P) (ha : 0 < a) :
    ∃ Q : Matrix I (Fin (alphabetSize I a)) ℝ, Stoch Q ∧ overlaps a Q = overlaps a P := by
  by_cases h : a = 1/2
  · subst a
    rw [alphabetSize,ite_eq_left rfl]
    exact symmetric_alphabet hp
  rw [alphabetSize,ite_eq_right h]
  exact directed_alphabet hp ha

theorem finite_alphabet_test [DecidableEq I] {H : Subgroup (Perm I)}
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (c : H → ℝ) :
    classicalDecreasing a c ↔ ∀ P : Matrix I (Fin (alphabetSize I a)) ℝ,
      Stoch P → localSigns a c (overlaps a P) := by
  rw [classical_derivative_iff ha]
  refine ⟨fun h => h _,fun h X _ P hp => ?_⟩
  obtain ⟨Q,hq,he⟩ := small_alphabet hp ha.1
  rw [← he]
  exact h Q hq

theorem small_rational_iff [DecidableEq I] {H : Subgroup (Perm I)} (ha : a ∈ Set.Ioo (0:ℝ) 1) (c : H → ℝ) :
    classicalDecreasing a c ↔
    ∀ (Z : I → Fin (alphabetSize I a) → ℚ), (∀ i, 1/2 < rowMass (realFactor Z i)) →
      localSigns a c (overlaps a (fromRowsReal (realFactor Z))) := by
  rw [finite_alphabet_test ha]
  let Y := Fin (alphabetSize I a)
  constructor
  · exact fun h Z hz => h _ fun i => rowLaw_normal (hz i)
  · intro h P hp
    let U := ⋂ i : I, {W : I → Y → ℝ | 1/2 < rowMass (W i)}
    have ho : IsOpen U := isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (rowMass_continuous.comp (continuous_apply i))
    let W := fun i y => Real.sqrt (P i y)
    have hw : W ∈ U := Set.mem_iInter.mpr fun i => (rowLaw_sqrt (hp i)).1
    have e : fromRowsReal W = P := Matrix.ext fun i y => congrFun (rowLaw_sqrt (hp i)).2 y
    have s := dense_signs real_factors_dense ho (real_overlap_continuous ha) (a := a) (c := c)
      (fun z hz => h z (Set.mem_iInter.mp hz)) W hw
    rwa [e] at s

end QuantumImmanantPetz
