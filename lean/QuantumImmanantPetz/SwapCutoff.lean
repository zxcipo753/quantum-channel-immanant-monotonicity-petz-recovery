module

public import QuantumImmanantPetz.BinaryClasses

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! A character nonpositive on swaps and visible on a binary
alphabet forces at most four letters. Three and four letters force
equality in the swap bound. -/

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {U : (⊤ : Subgroup (Perm I)) →* unitary (Matrix D D ℂ)} {a : ℝ}

variable [Nonempty D]

theorem swap_upper (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hd : classicalDecreasing a (charReal U)) :
    swapScalar U ≤ Fintype.card I ∧ (Fintype.card I ≤ swapScalar U →
      ∀ i j : I, i ≠ j → charReal U (fullSwap i j) = 0) := by
  let f := fun i j : I => if i = j then (0:ℝ) else charReal U (fullSwap i j)
  have hn (i j : I) : f i j ≤ 0 := by
    unfold f
    split
    · exact le_rfl
    next h => exact swap_nonpositive ha hd _ ⟨i,j,h,rfl⟩
  have hs (i : I) : (∑ j, f i j) ≤ 0 := sum_nonpos fun j _ => hn i j
  have h : (∑ i, ∑ j, f i j) ≤ 0 := sum_nonpos fun i _ => hs i
  have e : swapScalar U = (∑ i, ∑ j, f i j) + Fintype.card I := by
    have hp (i j : I) : charReal U (fullSwap i j) =
        f i j + if i = j then (1:ℝ) else 0 := by
      by_cases hi : i = j
      · subst j; simp [f,fullSwap_self,charReal_one]
      · simp [f,hi]
    unfold swapScalar
    simp_rw [hp]
    simp [sum_add_distrib]
  refine ⟨by linarith,fun he i j hij => ?_⟩
  have hz := (sum_eq_zero_iff_of_nonpos (fun i _ => hs i)).mp
    (le_antisymm h (by linarith)) i (mem_univ _)
  simpa only [f,ite_eq_right hij] using
    (sum_eq_zero_iff_of_nonpos (fun j _ => hn i j)).mp hz j (mem_univ _)

theorem swap_cutoff (hu : irreducible U) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hd : classicalDecreasing a (charReal U)) :
    Fintype.card I ≤ 4 ∧ (3 ≤ Fintype.card I → swapScalar U = Fintype.card I) := by
  obtain ⟨v,hv,hc⟩ := binary_support hu ha hd
  obtain ⟨M,hp,hM⟩ := stabilizer_matrix hv
  obtain ⟨s,t,hdj,he,hs,ht⟩ := binary_partition hc
  have h₁ := two_class_bound hu hp hdj he
    (fun j hj k hk => hM j k (hs j hj k hk)) (fun j hj k hk => hM j k (ht j hj k hk))
  have h₂ := two_class_bound hu hp hdj.symm ((union_comm _ _).trans he)
    (fun j hj k hk => hM j k (ht j hj k hk)) (fun j hj k hk => hM j k (hs j hj k hk))
  have hn : s.card + t.card = Fintype.card I :=
    (card_union_of_disjoint hdj).symm.trans (congrArg card he)
  have hn' : (s.card : ℝ) + t.card = Fintype.card I := by exact_mod_cast hn
  have h₃ : (Fintype.card I : ℝ)^2 ≤ 2 * swapScalar U + 2 * Fintype.card I := by
    rw [← hn']
    nlinarith only [h₁,h₂,sq_nonneg ((s.card : ℝ)-t.card)]
  have h₄ := (swap_upper ha hd).1
  have h₅ : Fintype.card I ≤ 4 := by
    by_contra! h
    have h' : (4:ℝ) < Fintype.card I := by exact_mod_cast h
    nlinarith only [h',h₃,h₄]
  refine ⟨h₅,fun h => le_antisymm h₄ ?_⟩
  rcases (show Fintype.card I = 3 ∨ Fintype.card I = 4 by omega) with e|e
  · rcases (show s.card = 0 ∧ t.card = 3 ∨ s.card = 1 ∧ t.card = 2 ∨
        s.card = 2 ∧ t.card = 1 ∨ s.card = 3 ∧ t.card = 0 by omega) with
        ⟨h₆,h₇⟩|⟨h₆,h₇⟩|⟨h₆,h₇⟩|⟨h₆,h₇⟩ <;>
      rw [h₆,h₇] at h₁ h₂ <;> rw [e] <;> norm_num at h₁ h₂ ⊢ <;> linarith
  · rw [e] at h₃ ⊢
    norm_num at h₃ ⊢
    linarith

theorem translated_trace (hu : irreducible U) (he : swapScalar U = Fintype.card I)
    (g : (⊤ : Subgroup (Perm I))) :
    (∑ i, ∑ j, if i = j then (0:ℝ) else charReal U (fullSwap i j * g)) = 0 := by
  have hz := congrArg (fun A : Matrix D D ℂ =>
    (A * (U g).val).trace / (Fintype.card D : ℂ)) (swap_scalar_identity hu)
  have h (i j : I) : (U (fullSwap i j * g)).val =
      (U (fullSwap i j)).val * (U g).val := by rw [map_mul]; rfl
  have h₁ : ∑ i, ∑ j, character U (fullSwap i j * g) =
      (swapScalar U : ℂ) * character U g := by
    simp only [character,h,← sum_div,← Matrix.trace_sum,← Matrix.sum_mul]
    simpa only [Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,smul_eq_mul,
      mul_div_assoc] using hz
  have h₂ := congrArg Complex.re h₁
  simp only [Complex.re_sum,Complex.re_ofReal_mul,he] at h₂
  have h₃ (i j : I) : (if i = j then (0:ℝ) else charReal U (fullSwap i j*g)) =
      charReal U (fullSwap i j*g) - if i = j then charReal U g else 0 := by
    by_cases h' : i = j
    · subst j; simp [fullSwap_self]
    · simp [h']
  simp_rw [h₃]
  simp [sum_sub_distrib,charReal,h₂]

end QuantumImmanantPetz
