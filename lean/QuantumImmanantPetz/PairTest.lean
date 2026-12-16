module

public import QuantumImmanantPetz.Differential

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Move mass from the atom of one label to that of a second label.
The two directed exponents are separated by letting this mass tend to zero. -/

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
    {a t : ℝ} {i j : I}

def pairMove (i j : I) (t : ℝ) : Matrix I I ℝ :=
  Matrix.of fun k l => if k = i then (1-t)*atom i l + t*atom j l else atom k l

theorem move_stoch (i j : I) (ht : t ∈ Set.Icc (0:ℝ) 1) : Stoch (pairMove i j t) := by
  intro k
  by_cases h : k = i
  · have e : pairMove i j t k = fun l => (1-t)*atom i l + t*atom j l :=
      funext fun _ => ite_eq_left h
    rw [e]
    refine ⟨fun l => add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ((atom_law i).1 l))
      (mul_nonneg ht.1 ((atom_law j).1 l)), ?_⟩
    rw [sum_add_distrib,← mul_sum,← mul_sum,(atom_law i).2,(atom_law j).2,mul_one,mul_one,
      sub_add_cancel]
  · have e : pairMove i j t k = atom k := funext fun _ => ite_eq_right h
    rw [e]
    exact atom_law _

theorem atom_right (hb : a < 1) (p : I → ℝ) (j : I) :
    overlap a p (atom j) = p j ^ a := by
  rw [overlap,sum_eq_single_of_mem j (mem_univ _)]
  · rw [show atom j j = 1 from ite_eq_left rfl,ker,Real.one_rpow,mul_one]
  · intro k _ h
    rw [show atom j k = 0 from ite_eq_right h.symm, ker_zero_right hb]

theorem move_entry (ha : a ∈ Set.Ioo (0:ℝ) 1) (t : ℝ)
    (i j k l : I) (hl : l ≠ i) :
    overlaps a (pairMove i j t) k l - atom k l =
      if k = i ∧ l = j then t^a else 0 := by
  have e : pairMove i j t l = atom l := funext fun _ => ite_eq_right hl
  change overlap a (pairMove i j t k) (pairMove i j t l) - _ = _
  rw [e]
  by_cases hk : k = i
  · subst k
    rw [atom_right ha.2,show atom i l = 0 from ite_eq_right hl.symm,sub_zero]
    have h : pairMove i j t i l = t * atom j l := by
      rw [pairMove,Matrix.of_apply,ite_eq_left rfl,show atom i l = 0 from ite_eq_right hl.symm,
        mul_zero,zero_add]
    rw [h]
    by_cases hu : l = j
    · rw [ite_eq_left (And.intro rfl hu),show atom j l = 1 from ite_eq_left hu.symm,mul_one]
    · rw [ite_eq_right (fun h => hu h.2),show atom j l = 0 from ite_eq_right (Ne.symm hu),
        mul_zero, Real.zero_rpow ha.1.ne']
  · have e' : pairMove i j t k = atom k := funext fun _ => ite_eq_right hk
    rw [e',atom_overlap ha.1 ha.2,sub_self,ite_eq_right (fun h => hk h.1)]

theorem move_difference (ha : a ∈ Set.Ioo (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hij : i ≠ j) (k l : I) :
    (overlaps a (pairMove i j t) - (Matrix.of atom : Matrix I I ℝ)) k l =
      (if k = i ∧ l = j then t^a else 0) + (if k = j ∧ l = i then t^(1-a) else 0) := by
  rw [Matrix.sub_apply, Matrix.of_apply]
  by_cases hl : l = i
  · subst l
    rw [ite_eq_right (fun h => hij h.2),zero_add]
    by_cases hk : k = i
    · subst k
      change overlap a (pairMove i j t i) (pairMove i j t i) - atom i i = _
      rw [overlap_self _ (move_stoch _ _ ht _),show atom i i = 1 from ite_eq_left rfl,sub_self,
        ite_eq_right (fun h => hij h.1)]
    have e := move_entry (show 1-a ∈ Set.Ioo (0:ℝ) 1 from
      ⟨sub_pos.mpr ha.2,sub_lt_self _ ha.1⟩) t i j i k hk
    simp only [overlaps,Matrix.of_apply,overlap_flip,atom,
      ite_eq_right (Ne.symm hk),true_and] at e
    change overlap a (pairMove i j t k) (pairMove i j t i) - atom k i = _
    simpa only [atom,ite_eq_right hk,and_true] using e
  · rw [show (if k = j ∧ l = i then t^(1-a) else 0) = 0 from ite_eq_right (fun h => hl h.2),
      add_zero, move_entry ha t _ _ _ _ hl]

theorem move_direction (ha : a ∈ Set.Ioo (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (hij : i ≠ j)
    (c : H → ℝ) (M : Matrix I I ℝ) :
    direction c M (overlaps a (pairMove i j t) - Matrix.of atom) =
      arrowDerivative c M i j * t^a + arrowDerivative c M j i * t^(1-a) := by
  have e (x y : I) (u : ℝ) :
      (∑ k, ∑ l, arrowDerivative c M k l * (if k = x ∧ l = y then u else 0)) =
        arrowDerivative c M x y * u := by
    rw [sum_eq_single_of_mem x (mem_univ _)]
    · rw [sum_eq_single_of_mem y (mem_univ _),ite_eq_left (And.intro rfl rfl)]
      exact fun l _ hl => by rw [ite_eq_right (fun h => hl h.2),mul_zero]
    · exact fun k _ hk => sum_eq_zero fun l _ => by rw [ite_eq_right (fun h => hk h.1),mul_zero]
  simp only [direction,move_difference ha ht hij,mul_add,sum_add_distrib,e]

theorem signs_of_moves (ha : a ∈ Set.Ioo (0:ℝ) 1) {c : H → ℝ} {M : Matrix I I ℝ}
    (h : ∀ i j, i ≠ j → ∀ t ∈ Set.Icc (0:ℝ) 1,
      direction c M (overlaps a (pairMove i j t) - Matrix.of atom) ≤ 0) : localSigns a c M := by
  have hm (i j : I) (hij : i ≠ j) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :=
    (move_direction ha ht hij c M).symm.trans_le (h i j hij t ht)
  intro i j hij
  split
  next _ =>
    have ht := hm i j hij 1 ⟨zero_le_one,le_rfl⟩
    simpa only [Real.one_rpow,mul_one] using ht
  next e =>
    rcases lt_or_gt_of_ne e with u|u
    · exact scaled_sign (show a < 1-a by linarith)
        (v := arrowDerivative c M j i) fun t ht => hm i j hij t ⟨ht.1.le,ht.2.le⟩
    · apply scaled_sign (show 1-a < a by linarith) (v := arrowDerivative c M j i)
      intro t ht
      rw [add_comm]
      exact hm j i hij.symm t ⟨ht.1.le,ht.2.le⟩

end QuantumImmanantPetz
