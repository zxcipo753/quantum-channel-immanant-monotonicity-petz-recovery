module

public import QuantumImmanantPetz.ActiveSteps

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Multiplication by an involution translates a step class. If the
support is unchanged, the corresponding directed grid entries can be
permuted independently in each row. -/

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
    {g k m : H}

omit [Fintype I] [DecidableEq I] in
theorem sameStep.shift (hc : ∀ x y : H, x*y = y*x) (hm : m*m = 1)
    (h : sameStep g k) : sameStep (m*g) (m*k) := by
  intro i
  rw [perm_mul_at]
  rcases h i with e|e
  · left; rw [e,perm_mul_at]
  · right
    change m.val (k.val i) = ((m*g)⁻¹).val i
    rw [e,mul_inv_rev,inv_eq_of_mul_eq_one_right hm,hc]
    rfl

omit [Fintype I] [DecidableEq I] in
theorem shift_twice (hm : m*m = 1) (x : H) : m*(m*x) = x := by rw [← mul_assoc,hm,one_mul]

omit [Fintype I] [DecidableEq I] in
theorem shift_square (hc : ∀ x y : H, x*y = y*x) (hm : m*m = 1) (x : H) :
    m*x*(m*x) = x*x := by
  rw [mul_assoc,← mul_assoc x,hc x m,mul_assoc m x,shift_twice hm]

theorem shift_sum (hc : ∀ x y : H, x*y = y*x) (hm : m*m = 1)
    (g : H) (f : H → ℝ) : (∑ k ∈ stepClass (m*g), f k) = ∑ k ∈ stepClass g, f (m*k) := by
  refine sum_bij' (fun k _ => m*k) (fun k _ => m*k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have h := sameStep.shift hc hm (mem_filter.mp hk).2
    rw [shift_twice hm] at h
    exact mem_filter.mpr ⟨mem_univ _,h⟩
  · exact fun _ hk => mem_filter.mpr ⟨mem_univ _,sameStep.shift hc hm (mem_filter.mp hk).2⟩
  · exact fun k _ => shift_twice hm k
  · exact fun k _ => shift_twice hm k
  · exact fun k _ => congrArg f (shift_twice hm k).symm

theorem shift_grid {M : Matrix I I ℝ} {a : ℝ} (hM : onGrid a M)
    (hc : ∀ x y : H, x*y = y*x) (hm : m*m = 1)
    (hs : (m*g).val.support = g.val.support) :
    ∃ N : Matrix I I ℝ, onGrid a N ∧
      ∀ k ∈ stepClass g, term N (m*k).val = term M k.val := by
  let N := Matrix.of fun i j => if i = j ∨ i = m.val j then M i j else M i (m.val j)
  refine ⟨N,?_,?_⟩
  · rintro ⟨i,j⟩
    change N i j = gridLo I a (i,j) ∨ N i j = gridHi I a (i,j)
    by_cases h : i = j ∨ i = m.val j
    · rw [show N i j = M i j from ite_eq_left h]
      exact hM (i,j)
    rw [show N i j = M i (m.val j) from ite_eq_right h]
    have hx := hM (i,m.val j)
    simpa only [gridLo,gridHi,ite_eq_right (mt Or.inl h),ite_eq_right (mt Or.inr h)] using hx
  · intro k hk
    have ht := (mem_filter.mp hk).2
    have he : (m*k).val.support = k.val.support :=
      (sameStep.shift hc hm ht).support.trans (hs.trans ht.support.symm)
    refine prod_congr rfl fun i _ => ?_
    have hf : (m*k).val i = i ↔ k.val i = i := by rw [← Perm.notMem_support,he,Perm.notMem_support]
    have hj : m.val ((m*k).val i) = k.val i := congrArg (fun x : H => x.val i) (shift_twice hm k)
    change (if i = (m*k).val i ∨ i = m.val ((m*k).val i) then M i ((m*k).val i)
      else M i (m.val ((m*k).val i))) = M i (k.val i)
    by_cases h : k.val i = i
    · rw [hf.mpr h,h,ite_eq_left (Or.inl rfl)]
    rw [ite_eq_right (not_or.mpr ⟨Ne.symm (mt hf.mp h),fun e => h (hj.symm.trans (Eq.symm e))⟩),hj]

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {U : H →* unitary (Matrix D D ℂ)} {a : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem negative_translate (hu : irreducible U) (hc : ∀ x y : H, x*y = y*x)
    (hn : character U m = -1) (x : H) : charReal U (m*x) = -charReal U x := by
  rw [charReal,commuting_character hu hc,hn,neg_one_mul,Complex.neg_re,charReal]

theorem shift_weight (hu : irreducible U) (hc : ∀ x y : H, x*y = y*x)
    (hm : m*m = 1) (hn : character U m = -1) (g : H) :
    classWeight U (m*g) = -classWeight U g := by
  rw [classWeight,shift_sum hc hm,classWeight,← sum_neg_distrib]
  exact sum_congr rfl fun k _ => negative_translate hu hc hn k

omit [Nonempty D] in
theorem class_interpolate (hne : a ≠ 1/2) (g : H)
    (h : ∀ M : Matrix I I ℝ, onGrid a M → ∑ k ∈ stepClass g, charReal U k * term M k.val = 0) :
    charReal U g = 0 := by
  let f := fun k : H => fun x : I × I → ℝ => ∏ i, x (i,k.val i)
  let c := fun k : H => if sameStep g k then charReal U k else 0
  have hf (k : H) : separateLinear (f k) :=
    separate_product univ (fun i => (i,k.val i)) (fun _ _ e => congrArg Prod.fst e)
  have hz (x : I × I → ℝ) (hx : ∀ i, x i = gridLo I a i ∨ x i = gridHi I a i) :
      ∑ k : H, c k * f k x = 0 := by
    have e := h (Matrix.of fun i j => x (i,j)) hx
    simpa only [stepClass,sum_filter,term,Matrix.of_apply,c,f,ite_mul,zero_mul] using e
  let v := fun p : I × I => if p.2 = g.val p.1 then (1:ℝ) else 0
  have hv := interpolate_grid (separate_sum f c hf) _ _ (grid_distinct hne) hz v
  have hg : f g v = 1 := prod_eq_one fun _ _ => ite_eq_left rfl
  have ek (k : H) (_ : k ∈ univ) (hk : k ≠ g) : c k * f k v = 0 := by
    have hn : ¬∀ i, k.val i = g.val i := fun he => hk (Subtype.ext (Equiv.ext he))
    obtain ⟨i,hi⟩ := not_forall.mp hn
    have e : f k v = 0 := prod_eq_zero (mem_univ i) (ite_eq_right hi)
    rw [e,mul_zero]
  rw [sum_eq_single_of_mem g (mem_univ g) ek,hg,mul_one] at hv
  simpa only [c,ite_eq_left (sameStep.refl g)] using hv

end QuantumImmanantPetz
