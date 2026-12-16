module

public import QuantumImmanantPetz.MinimalWord

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {a b c : I}

def sharedLetter (a b c : I) (x y : I) : ℂ :=
  basisLetter x y + if x = a ∨ x = b then basisLetter c y else 0

theorem shared_triangular (hac : a ≠ c) (hbc : b ≠ c) (v : I → I) (g : Perm I) :
    word (sharedLetter a b c ∘ v) (wordMove g v) = basisWord v (wordMove g v) := by
  rw [word_shift,basisWord_move]
  by_cases h : v ∘ g = v
  · rw [ite_eq_left h]
    refine prod_eq_one fun i _ => ?_
    have e : v (g i) = v i := congrFun h i
    simp only [Function.comp_apply, e, sharedLetter, basisLetter, ite_true]
    split_ifs with hi hc
    · exact False.elim (hi.elim (fun ha => hac (ha.symm.trans hc.symm))
        (fun hb => hbc (hb.symm.trans hc.symm)))
    · ring
    · ring
  rw [ite_eq_right h]
  by_contra he
  have hl (i : I) : sharedLetter a b c (v (g i)) (v i) ≠ 0 :=
    fun e => he (prod_eq_zero (mem_univ i) e)
  have hp (i : I) : v (g i) = c → v i = c := by
    intro hi
    by_contra hk
    have hh := hl i
    simp [sharedLetter,basisLetter,hi,Ne.symm hac,Ne.symm hbc,Ne.symm hk] at hh
  let w := fun i => if v i = c then (1:ℕ) else 0
  have hm (i : I) : w (g i) ≤ w i := by
    unfold w
    split
    · rename_i hi
      rw [ite_eq_left (hp i hi)]
    · exact Nat.zero_le _
  have hw := (sum_eq_sum_iff_of_le (fun i (_ : i ∈ univ) => hm i)).mp (Equiv.sum_comp g w)
  apply h
  funext i
  have e := hw i (mem_univ _)
  change v (g i) = v i
  by_contra hn
  have hc : c ≠ v i := by
    intro ht
    have hk : v (g i) ≠ c := fun hv => hn (hv.trans ht)
    simp [w,hk,ht.symm] at e
  have hh := hl i
  simp [sharedLetter,basisLetter,hn,hc] at hh

def halfRow (a b : I) (y : I) := atom a y / 2 + atom b y / 2

theorem half_law (a b : I) : Law (halfRow a b) := by
  constructor
  · intro i
    exact add_nonneg (div_nonneg ((atom_law a).1 i) (by norm_num))
      (div_nonneg ((atom_law b).1 i) (by norm_num))
  · simp only [halfRow,sum_add_distrib,← sum_div,(atom_law a).2,(atom_law b).2]
    norm_num

def splitInput (a b c : I) (v : I → I) :=
  Matrix.of fun i => if v i = c then halfRow a b else atom (v i)

def sharedChannel (a b c : I) :=
  Matrix.of fun i => if i = a ∨ i = b then halfRow i c else atom i

theorem split_law (a b c : I) (v : I → I) : Stoch (splitInput a b c v) := by
  intro i
  change Law (if v i = c then halfRow a b else atom (v i))
  split
  · exact half_law _ _
  · exact atom_law _

theorem shared_law (a b c : I) : Stoch (sharedChannel a b c) := by
  intro i
  change Law (if i = a ∨ i = b then halfRow i c else atom i)
  split
  · exact half_law _ _
  · exact atom_law _

theorem shared_output (a b c : I) (v : I → I) (i x : I) :
    (splitInput a b c v * sharedChannel a b c) i x =
      if v i = c then halfRow a c x/2 + halfRow b c x/2 else sharedChannel a b c (v i) x := by
  let T := sharedChannel a b c
  have e (j : I) : ∑ k, atom j k * T k x = T j x := by simp [atom]
  rw [Matrix.mul_apply]
  by_cases h : v i = c
  · rw [ite_eq_left h]
    have ha : T a x = halfRow a c x := congrFun (ite_eq_left (Or.inl rfl) :
      (if a = a ∨ a = b then halfRow a c else atom a) = _) x
    have hb : T b x = halfRow b c x := congrFun (ite_eq_left (Or.inr rfl) :
      (if b = a ∨ b = b then halfRow b c else atom b) = _) x
    have he : splitInput a b c v i = halfRow a b := ite_eq_left h
    rw [he]
    change ∑ k, halfRow a b k*T k x = _
    simp only [halfRow,add_mul,div_mul_eq_mul_div,sum_add_distrib,← sum_div,e,ha,hb]
  · rw [ite_eq_right h]
    have he : splitInput a b c v i = atom (v i) := ite_eq_right h
    rw [he]
    exact e _

end QuantumImmanantPetz
