module

public import QuantumImmanantPetz.ClassicalRecovery

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! A covered arrow can be tested even when its own input overlap is
zero. The reverse arrow, if present, is allowed to be new too. -/

variable {I : Type} [Fintype I] {G : I → I → Prop}
variable {H : Subgroup (Perm I)} {i j : I}

def onPair (i j x y : I) : Prop := (x = i ∧ y = j) ∨ (x = j ∧ y = i)

def covered (H : Subgroup (Perm I)) (G : I → I → Prop) (i j : I) : Prop :=
  ∃ g : H, g.val i = j ∧ ∀ x, x ≠ g.val x → ¬onPair i j x (g.val x) → G x (g.val x)

omit [Fintype I] in
theorem covered_reverse (hs : ∀ x y, G x y → G y x) (hc : covered H G i j) :
    covered H G j i := by
  obtain ⟨g, hg, hm⟩ := hc
  refine ⟨g⁻¹, ?_, ?_⟩
  · change g.val.symm j = i
    rw [← hg, symm_apply_apply]
  · intro x
    change x ≠ g.val.symm x → ¬onPair j i x (g.val.symm x) → G x (g.val.symm x)
    intro h ne
    apply hs
    have he := hm (g.val.symm x)
    rw [apply_symm_apply] at he
    apply he h.symm
    intro h'
    exact ne (h'.elim (fun e => Or.inl ⟨e.2, e.1⟩) (fun e => Or.inr ⟨e.2, e.1⟩))

theorem covered_entry [DecidableEq I] {A B : Matrix I I ℝ} (ha : ∀ x y, 0 ≤ A x y)
    (hab : ∀ x y, A x y ≤ B x y) (db : ∀ x, B x x = 1)
    (hs : ∀ x y, 0 < B x y → 0 < B y x) (hg : ∀ x y, G x y → 0 < A x y)
    (he : subper H A = subper H B) (hc : covered H G i j) : A i j = B i j := by
  obtain ⟨g, h, k⟩ := hc
  by_contra hn
  have hp := (ha i j).trans_lt (lt_of_le_of_ne (hab i j) hn)
  have hpos (x : I) : 0 < B x (g.val x) := by
    by_cases e : x = g.val x
    · rw [← e, db]
      exact one_pos
    by_cases t : onPair i j x (g.val x)
    · rcases t with ⟨u, v⟩ | ⟨u, v⟩
      · rw [v, u]
        exact hp
      · rw [v, u]
        exact hs i j hp
    exact (hg x _ (k x e t)).trans_le (hab _ _)
  have q := (subper_eq_iff H ha hab).mp he g hpos i
  rw [h] at q
  exact hn q

theorem uncovered_unchanged [DecidableEq I] {A B : Matrix I I ℝ} (hs : ∀ x y, G x y → G y x)
    (ha : ∀ x y, 0 ≤ A x y) (hab : ∀ x y, A x y ≤ B x y)
    (hg : ∀ x y, x ≠ y → 0 < A x y → G x y)
    (hu : ∀ x y, ¬onPair i j x y → A x y = B x y)
    (hc : ¬covered H G i j) : subper H A = subper H B := by
  apply (subper_eq_iff H ha hab).mpr
  intro g hp x
  have h (k : I) (hd : k ≠ g.val k) (he : ¬onPair i j k (g.val k)) : G k (g.val k) := by
    apply hg k _ hd
    rw [hu k _ he]
    exact hp k
  apply hu
  rintro (⟨rfl, hj⟩ | ⟨rfl, hi⟩)
  · exact hc ⟨g, hj, h⟩
  · refine hc (covered_reverse hs ⟨g, hi, fun k hd he => h k hd ?_⟩)
    intro t
    exact he (Or.symm t)

omit [Fintype I] in
theorem coverage_complete (H : Subgroup (Perm I)) (i j : I) :
    covered H (fun x y => x ≠ y) i j ↔ ∃ g : H, g.val i = j := by
  constructor
  · rintro ⟨g, e, _⟩
    exact ⟨g, e⟩
  · rintro ⟨g, e⟩
    exact ⟨g, e, fun _ h _ => h⟩

omit [Fintype I] in
theorem coverage_empty [DecidableEq I] (H : Subgroup (Perm I)) (hij : i ≠ j) :
    covered H (fun _ _ => False) i j ↔ swap i j ∈ H := by
  constructor
  · rintro ⟨g, hi, h⟩
    have he : g.val = swap i j := by
      ext k
      by_cases e : k = i
      · rw [e, hi, swap_apply_left]
      by_cases t : k = j
      · rw [t, swap_apply_right]
        have hn : j ≠ g.val j := fun q => hij (g.val.injective (hi.trans q))
        exact ((not_not.mp (h j hn)).resolve_left fun u => hij u.1.symm).2
      rw [swap_apply_of_ne_of_ne e t]
      exact Eq.symm (Classical.byContradiction fun hn => h k hn fun q =>
        q.elim (fun u => e u.1) (fun u => t u.1))
    rw [← he]
    exact g.property
  · intro h
    refine ⟨⟨_, h⟩, swap_apply_left i j, ?_⟩
    intro x hx hn
    change x ≠ swap i j x at hx
    change ¬onPair i j x (swap i j x) at hn
    by_cases e : x = i
    · exact hn (Or.inl ⟨e, by rw [e, swap_apply_left]⟩)
    by_cases t : x = j
    · exact hn (Or.inr ⟨t, by rw [t, swap_apply_right]⟩)
    exact hx (swap_apply_of_ne_of_ne e t).symm

variable {X Y : Type} [Fintype X] [Fintype Y] {P : Matrix I X ℝ} {T : Matrix X Y ℝ} {a : ℝ}

def hasGraph (a : ℝ) (P : Matrix I X ℝ) (G : I → I → Prop) : Prop :=
  ∀ x y, x ≠ y → (0 < overlaps a P x y ↔ G x y)

omit [Fintype I] [Fintype Y] in
theorem select_rows {J : Type} (P : Matrix I X ℝ) (T : Matrix X Y ℝ) (s : J → I) :
    P.submatrix s id * T = (P*T).submatrix s id := rfl

theorem recover_covered [DecidableEq I] {J : Type} [Fintype J] [Nonempty J] (s : J → I)
    (ha : 0 < a) (hb : a < 1) (hp : Stoch P) (ht : Stoch T)
    (hg : hasGraph a P G) (he : subper H (overlaps a P) = subper H (overlaps a (P*T)))
    (hc : ∀ k l, s k ≠ s l → covered H G (s k) (s l)) :
    ∃ R : Matrix Y X ℝ, Stoch R ∧ ∀ k, (P*T*R) (s k) = P (s k) := by
  let Q := P.submatrix s id
  have hq : Stoch Q := fun k => hp (s k)
  have ho := stoch_mul hp ht
  have hm : overlaps a (Q*T) = overlaps a Q := by
    ext k l
    change overlaps a (P*T) (s k) (s l) = overlaps a P (s k) (s l)
    by_cases d : s k = s l
    · rw [d]
      exact (overlap_self a (ho _)).trans (overlap_self a (hp _)).symm
    have hpos (x y : I) (g : G x y) : 0 < overlaps a P x y := by
      by_cases h : x = y
      · subst y
        exact zero_lt_one.trans_eq (overlap_self a (hp x)).symm
      exact (hg x y h).mpr g
    exact (covered_entry (fun x y => overlap_nonneg a (hp x) (hp y)) (classical_dpi ha hb hp ht)
      (fun x => overlap_self a (ho x)) (fun x y => overlap_reverse_pos ha hb (ho x) (ho y))
      hpos he (hc k l d)).symm
  obtain ⟨c⟩ := ‹Nonempty J›
  have hw : ∀ _ : J, (0 : ℝ) < 1 := fun _ => one_pos
  exact ⟨_, posterior_stoch hw c hq ht,
    fun k => congrFun (posterior_exact ha hb hq ht hw c hm) k⟩

end QuantumImmanantPetz
