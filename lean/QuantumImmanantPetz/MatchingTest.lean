module

public import QuantumImmanantPetz.BinarySupport
public import QuantumImmanantPetz.CharacterRows

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Testing a matching amounts to summing the coefficients of the
permutations obtained by retaining any subset of its pairs. -/

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {H : Subgroup (Perm I)} {U : H →* unitary (Matrix D D ℂ)} {a : ℝ}

def restrictsTo (g k : H) := ∀ i, k.val i = i ∨ k.val i = g.val i

theorem merge_alphabet [Nonempty D] (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hd : classicalDecreasing a (charReal U)) {X : Type} [Fintype X] [DecidableEq X]
    (v : I → X) : (∑ k : H, if v ∘ k.val = v then charReal U k else 0) ≤ 1 := by
  let P : Matrix I I ℝ := Matrix.of atom
  let T : Matrix I X ℝ := Matrix.of fun i => atom (v i)
  have hp : Stoch P := fun i => atom_law i
  have ht : Stoch T := fun i => atom_law (v i)
  have he : P*T = T := by ext i j; simp [P,Matrix.mul_apply,atom]
  have hi : overlaps a P = Matrix.of atom :=
    Matrix.ext fun i j => atom_overlap ha.1 ha.2 i j
  have h := hd I X P T hp ht
  rw [he,hi] at h
  have hz := congrArg Complex.re (statistic_atom U)
  rw [statistic_re,Complex.one_re] at hz
  refine le_trans (le_of_eq ?_) (h.trans_eq hz)
  refine sum_congr rfl fun k _ => ?_
  have e (i j : I) : overlaps a T i j = atom (v i) (v j) := atom_overlap ha.1 ha.2 _ _
  by_cases hkv : v ∘ k.val = v
  · have hk (i : I) : v (k.val i) = v i := congrFun hkv i
    simp [hkv,term,e,hk,atom]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hkv
    have hz' : term (overlaps a T) k.val = 0 :=
      prod_eq_zero (mem_univ i) ((e _ _).trans (ite_eq_right (Ne.symm hi)))
    rw [ite_eq_right hkv,hz',mul_zero]

theorem matching_bound [Nonempty D] (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hd : classicalDecreasing a (charReal U)) (g : H) (hg : g*g = 1) (hn : g ≠ 1)
    (hz : ∀ k : H, k ≠ 1 → k ≠ g → restrictsTo g k → charReal U k = 0) :
    charReal U g ≤ 0 := by
  let v := fun i => ({i,g.val i} : Finset I)
  have he : v ∘ g.val = v := by
    funext i
    have e : g.val (g.val i) = i := congrArg (fun k : H => k.val i) hg
    change ({g.val i,g.val (g.val i)} : Finset I) = {i,g.val i}
    rw [e,Finset.pair_comm]
  let f := fun k : H => if v ∘ k.val = v then charReal U k else 0
  have hm : ∑ k, f k ≤ 1 := merge_alphabet ha hd v
  rw [← sum_erase_add _ f (mem_univ g),sum_eq_single_of_mem 1 (mem_erase.mpr
    ⟨hn.symm,mem_univ _⟩)] at hm
  · have h₁ : v ∘ (1 : H).val = v := rfl
    simpa only [f,ite_eq_left he,ite_eq_left h₁,charReal_one,add_le_iff_nonpos_right] using hm
  · intro k hk hk'
    unfold f
    split
    next ek =>
      apply hz k hk' (mem_erase.mp hk).1
      intro i
      have e : v (k.val i) = v i := congrFun ek i
      have hi : k.val i ∈ v i := by rw [← e]; simp [v]
      simpa only [v,mem_insert,mem_singleton] using hi
    next => rfl

omit [Fintype I] [DecidableEq I] in
theorem restriction_square {g k : H} (hg : g*g = 1) (hk : restrictsTo g k) : k*k = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  change k.val (k.val i) = i
  rcases hk i with e|e
  · rw [e,e]
  rcases hk (k.val i) with f|f
  · exact f.trans (k.val.injective f)
  rw [f,e]
  exact congrArg (fun u : H => u.val i) hg

theorem restriction_card {g k : H} (h : restrictsTo g k) (hne : k ≠ g) :
    k.val.support.card < g.val.support.card := by
  apply card_lt_card
  constructor
  · intro i hi
    rw [Perm.mem_support] at hi ⊢
    exact fun hgi => hi (((h i).resolve_left hi).trans hgi)
  · intro hsub
    apply hne
    apply Subtype.ext
    apply Equiv.ext
    intro i
    rcases h i with e|e
    · by_contra h'
      exact Perm.mem_support.mp (hsub (Perm.mem_support.mpr (fun he => h' (e.trans he.symm)))) e
    · exact e

theorem swap_nonpositive [Nonempty D] (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hd : classicalDecreasing a (charReal U)) (g : H) (hg : g.val.IsSwap) :
    charReal U g ≤ 0 := by
  obtain ⟨i,j,he,eq⟩ := hg
  have hs : g.val.support.card = 2 := by rw [eq,Perm.card_support_swap he]
  apply matching_bound ha hd g
  · exact Subtype.ext (show g.val*g.val = 1 by rw [eq,Equiv.swap_mul_self])
  · intro h
    have e : g.val = 1 := congrArg Subtype.val h
    exact he (Equiv.swap_eq_one_iff.mp (eq.symm.trans e))
  · intro k h h' hk
    have hl := restriction_card hk h'
    exact (h (Subtype.ext (Perm.card_support_le_one.mp (by omega)))).elim

end QuantumImmanantPetz
