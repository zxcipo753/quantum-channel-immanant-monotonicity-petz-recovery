module

public import QuantumImmanantPetz.Coverage

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Realize an arbitrary undirected input graph, then identify exactly two
private atoms. The construction is valid for every open-interval exponent. -/

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]
variable {a : ℝ} {P : Matrix I X ℝ} {G : I → I → Prop}

theorem all_pairs_empty (H : Subgroup (Perm I)) :
    (∀ i j, i ≠ j → covered H (fun _ _ => False) i j) ↔ H = ⊤ := by
  constructor
  · intro h
    apply top_unique
    intro g _
    induction g using Perm.swap_induction_on with
    | one => exact H.one_mem
    | swap_mul g i j e ih => exact H.mul_mem ((coverage_empty H e).mp (h i j e)) (ih (Subgroup.mem_top g))
  · rintro rfl i j h
    exact (coverage_empty ⊤ h).mpr (Subgroup.mem_top _)

def atom (i x : I) : ℝ := if i = x then 1 else 0

theorem atom_law (i : I) : Law (atom i) := by
  constructor
  · intro k
    unfold atom
    split <;> norm_num
  · simp [atom]

theorem atom_overlap (ha : 0 < a) (hb : a < 1) (i j : I) :
    overlap a (atom i) (atom j) = atom i j := by
  by_cases e : i = j
  · subst j
    rw [overlap_self a (atom_law i)]
    exact (ite_eq_left rfl).symm
  · rw [show atom i j = 0 from ite_eq_right e]
    refine sum_eq_zero fun x _ => ?_
    by_cases k : i = x
    · subst x
      rw [show atom j i = 0 from ite_eq_right (Ne.symm e), ker_zero_right hb]
    · rw [show atom i x = 0 from ite_eq_right k, ker_zero_left ha]

def augment (P : Matrix I X ℝ) (f : I → I) : Matrix I (X ⊕ I) ℝ :=
  Matrix.of fun k z => (1/2:ℝ) * Sum.elim (P k) (atom (f k)) z

theorem augment_stoch (hp : Stoch P) (f : I → I) : Stoch (augment P f) := by
  intro i
  constructor
  · intro z
    refine mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) ?_
    cases z with
    | inl x => exact (hp i).1 x
    | inr j => exact (atom_law (f i)).1 j
  · simp only [augment, Matrix.of_apply, ← mul_sum, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, (hp i).2, (atom_law (f i)).2]
    norm_num

theorem augment_overlap (ha : 0 < a) (hb : a < 1) (hp : Stoch P) (f : I → I) (k l : I) :
    overlaps a (augment P f) k l = 1/2 * overlaps a P k l + 1/2 * atom (f k) (f l) := by
  have hh : (0:ℝ) ≤ 1/2 := by norm_num
  rw [← atom_overlap ha hb]
  change (∑ z, ker a (augment P f k z) (augment P f l z)) =
    1/2 * (∑ x, ker a (P k x) (P l x)) + 1/2 * ∑ j, ker a (atom (f k) j) (atom (f l) j)
  rw [Fintype.sum_sum_type, mul_sum, mul_sum]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun x _ => ?_
    exact (ker_mul a hh hh ((hp k).1 x) ((hp l).1 x)).trans (by rw [ker_diag a hh])
  · refine sum_congr rfl fun j _ => ?_
    exact (ker_mul a hh hh ((atom_law (f k)).1 j) ((atom_law (f l)).1 j)).trans
      (by rw [ker_diag a hh])

def merge (X : Type) (f : I → I) : Matrix (X ⊕ I) (X ⊕ I) ℝ :=
  Matrix.of fun z => atom (Sum.map id f z)

theorem merge_stoch (X : Type) [Fintype X] (f : I → I) : Stoch (merge X f) :=
  fun _ => atom_law _

theorem augment_merge (P : Matrix I X ℝ) (f : I → I) :
    augment P id * merge X f = augment P f := by
  ext i z
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have e (j : I) : (1/2:ℝ) * atom i j * atom (Sum.inr (f j) : X ⊕ I) z =
      if i = j then (1/2:ℝ) * atom (Sum.inr (f i) : X ⊕ I) z else 0 := by
    by_cases h : i = j
    · subst j
      simp [atom]
    · rw [ite_eq_right h, show atom i j = 0 from ite_eq_right h, mul_zero, zero_mul]
  change (∑ x, 1/2 * P i x * atom (Sum.inl x : X ⊕ I) z) +
    (∑ j, 1/2 * atom i j * atom (Sum.inr (f j) : X ⊕ I) z) = _
  simp_rw [e, Fintype.sum_ite_eq]
  cases z <;> simp [augment, atom]

def incident (G : I → I → Prop) (i : I) (p : I × I) : Prop :=
  (p.1 = p.2 ∨ G p.1 p.2) ∧ (i = p.1 ∨ i = p.2)

omit [DecidableEq I] in
theorem realize_graph (ha : 0 < a) (hb : a < 1) (hs : ∀ x y, G x y → G y x) :
    ∃ P : Matrix I (I × I) ℝ, Stoch P ∧ hasGraph a P G := by
  let f : I → I × I → ℝ := fun i p => if incident G i p then 1 else 0
  have hn (i p) : 0 ≤ f i p := by unfold f; split <;> norm_num
  let s := fun i => ∑ p, f i p
  have sp (i : I) : 0 < s i := by
    have he : f i (i,i) = 1 := ite_eq_left ⟨Or.inl rfl, Or.inl rfl⟩
    exact (zero_lt_one.trans_eq he.symm).trans_le (single_le_sum
      (f := f i) (fun p _ => hn i p) (mem_univ (i,i)))
  let P : Matrix I (I × I) ℝ := Matrix.of fun i p => f i p / s i
  have hp : Stoch P := by
    intro i
    refine ⟨fun p => div_nonneg (hn i p) (sp i).le, ?_⟩
    change (∑ p, f i p / s i) = 1
    rw [← sum_div]
    exact div_self (sp i).ne'
  have he (i p) : 0 < P i p ↔ incident G i p := by
    change 0 < f i p / s i ↔ _
    rw [lt_div_iff₀ (sp i), zero_mul]
    unfold f
    split <;> simp_all only [lt_self_iff_false, zero_lt_one]
  refine ⟨P, hp, ?_⟩
  intro x y hxy
  change 0 < overlap a (P x) (P y) ↔ _
  rw [overlap_support ha hb (hp x) (hp y)]
  constructor
  · rintro ⟨⟨u,v⟩, hx, hy⟩
    obtain ⟨h, h₁⟩ := (he _ _).mp hx
    obtain ⟨_, h₂⟩ := (he _ _).mp hy
    change u = v ∨ G u v at h
    change x = u ∨ x = v at h₁
    change y = u ∨ y = v at h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> grind
  · intro h
    exact ⟨(x,y), (he _ _).mpr ⟨Or.inr h, Or.inl rfl⟩, (he _ _).mpr ⟨Or.inr h, Or.inr rfl⟩⟩

theorem missing_pair {H : Subgroup (Perm I)} {i j : I} (hij : i ≠ j)
    (ha : 0 < a) (hb : a < 1) (hs : ∀ x y, G x y → G y x)
    (hc : ¬covered H G i j) :
    ∃ (P : Matrix I ((I × I) ⊕ I) ℝ) (T : Matrix ((I × I) ⊕ I) ((I × I) ⊕ I) ℝ),
      Stoch P ∧ Stoch T ∧ hasGraph a P G ∧
      subper H (overlaps a P) = subper H (overlaps a (P*T)) ∧
      overlaps a P i j < overlaps a (P*T) i j := by
  obtain ⟨Q, hq, hg⟩ := realize_graph ha hb hs
  let f : I → I := fun k => if k = j then i else k
  let P := augment Q id
  let T := merge (I × I) f
  have he : P*T = augment Q f := augment_merge Q f
  have hp : Stoch P := augment_stoch hq id
  have ht : Stoch T := merge_stoch _ f
  have hx : hasGraph a P G := by
    intro k l hkl
    rw [← hg k l hkl]
    unfold P
    rw [augment_overlap ha hb hq, show atom (id k) (id l) = 0 from ite_eq_right hkl]
    constructor <;> intro h <;> linarith
  refine ⟨P, T, hp, ht, hx, ?_, ?_⟩
  · apply uncovered_unchanged hs (fun k l => overlap_nonneg a (hp k) (hp l))
      (classical_dpi ha hb hp ht) (fun k l d => (hx k l d).mp) _ hc
    intro k l hn
    rw [he, augment_overlap ha hb hq f]
    unfold P
    change overlaps a (augment Q id) k l = _
    rw [augment_overlap ha hb hq]
    have hh : k = l ↔ f k = f l := by
      constructor
      · exact congrArg f
      · unfold f
        unfold onPair at hn
        split_ifs <;> grind
    simp only [id_eq, atom, hh]
  · rw [he, augment_overlap ha hb hq f]
    unfold P
    rw [augment_overlap ha hb hq, show atom (id i) (id j) = 0 from ite_eq_right hij,
      show atom (f i) (f j) = 1 by simp [f, atom]]
    linarith

end QuantumImmanantPetz
