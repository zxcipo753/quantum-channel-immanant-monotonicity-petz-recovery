module

public import QuantumImmanantPetz.ColumnWeight
public import QuantumImmanantPetz.Optics

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder


/-! A pure marginal forces each Kraus image to be proportional to
the output vector. We represent a vector by a single complex column. -/

variable {I X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
  {V : E → Matrix Y X ℂ} {A : Matrix X Unit ℂ} {B : Matrix Y Unit ℂ}

def projectColumn (A : Matrix X Unit ℂ) := A*Aᴴ

def vectorList (A : I → Matrix X Unit ℂ) : Matrix X I ℂ :=
  Matrix.of fun x i => A i x ()

def pureGram (A : I → Matrix X Unit ℂ) := (vectorList A)ᴴ * vectorList A

def environmentPair (w : I → E → ℂ) (i j : I) := ∑ e, star (w i e) * w j e

omit [Fintype Y] in
theorem column_scalar (B : Matrix Y Unit ℂ) (c : Matrix Unit Unit ℂ) :
    B*c = c () () • B := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_unique,Matrix.smul_apply,smul_eq_mul,mul_comm]

theorem pure_marginal [DecidableEq Y] (hb : Bᴴ*B = 1)
    (he : push V (projectColumn A) = projectColumn B) (e : E) :
    ∃ c : ℂ, V e*A = c • B := by
  let Q := (1 : Matrix Y Y ℂ) - B*Bᴴ
  have hz : Q*B = 0 := by
    unfold Q
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hb,Matrix.mul_one,sub_self]
  let C := fun k => Q * (V k * A)
  have hf (k : E) : C k*(C k)ᴴ = Q*(V k * projectColumn A * (V k)ᴴ)*Qᴴ := by
    unfold C projectColumn
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hs' : ∑ k, C k*(C k)ᴴ = 0 := by
    simp_rw [hf]
    rw [← Matrix.sum_mul,← Matrix.mul_sum,← push,he,projectColumn,
      ← Matrix.mul_assoc,hz,Matrix.zero_mul,Matrix.zero_mul]
  have hn : ∑ k, hs (C k) = 0 := by
    have h := congrArg (fun P : Matrix Y Y ℂ => P.trace.re) hs'
    simp only [Matrix.trace_sum,Complex.re_sum,Matrix.trace_zero,Complex.zero_re] at h
    refine Eq.trans (sum_congr rfl fun k _ => ?_) h
    rw [hs,Matrix.trace_mul_comm]
  have h₀ := hs_zero (le_antisymm
    ((single_le_sum (f := fun k => hs (C k)) (fun k _ => hs_nonneg _) (mem_univ e)).trans_eq hn)
    (hs_nonneg _))
  change (1-B*Bᴴ)*(V e*A) = 0 at h₀
  rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero,Matrix.mul_assoc] at h₀
  exact ⟨_,h₀.trans (column_scalar _ _)⟩

theorem gram_pair (A : I → Matrix X Unit ℂ) (i j : I) :
    pureGram A i j = ((A i)ᴴ * A j) () () := rfl

theorem gram_channel [DecidableEq X] (hv : TP V) (A : I → Matrix X Unit ℂ) (i j : I) :
    pureGram A i j = ∑ e, ((V e*A i)ᴴ * (V e*A j)) () () := by
  have h (e : E) : (V e*A i)ᴴ * (V e*A j) =
      (A i)ᴴ * ((V e)ᴴ*V e) * A j := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [h]
  rw [← Matrix.sum_apply,← Matrix.sum_mul,← Matrix.mul_sum,hv,Matrix.mul_one,gram_pair]

theorem factor_gram [DecidableEq X] [DecidableEq Y] (hv : TP V)
    {P : I → Matrix X Unit ℂ} {Q : I → Matrix Y Unit ℂ}
    (hp : ∀ i, (P i)ᴴ * P i = 1) (hq : ∀ i, (Q i)ᴴ * Q i = 1)
    (he : ∀ i, push V (projectColumn (P i)) = projectColumn (Q i)) :
    ∃ w : I → E → ℂ, (∀ i, environmentPair w i i = 1) ∧
      ∀ i j, pureGram P i j = environmentPair w i j * pureGram Q i j := by
  choose w hw using fun i e => pure_marginal (hq i) (he i) e
  have h (i j : I) : pureGram P i j = environmentPair w i j * pureGram Q i j := by
    rw [gram_channel hv,environmentPair,sum_mul,gram_pair]
    refine sum_congr rfl fun e _ => ?_
    rw [hw,hw,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Matrix.smul_apply,smul_eq_mul]
  refine ⟨w,fun i => ?_,h⟩
  have hh := h i i
  rw [gram_pair,gram_pair,hp,hq,Matrix.one_apply_eq,mul_one] at hh
  exact hh.symm

end QuantumImmanantPetz
