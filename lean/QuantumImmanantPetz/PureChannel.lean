module

public import QuantumImmanantPetz.PureOutput

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder


/-! The converse by alignment of the input vectors with their
purified outputs, followed by trace completion. -/

variable {I X Y E : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
  {P : I → Matrix X Unit ℂ} {Q : I → Matrix Y Unit ℂ}
  {w : I → E → ℂ}

def purifiedList (w : I → E → ℂ) (Q : I → Matrix Y Unit ℂ) : Matrix (E × Y) I ℂ :=
  Matrix.of fun k i => w i k.1 * Q i k.2 ()

omit [Fintype I] [DecidableEq I] [DecidableEq Y] in
theorem purified_gram (w : I → E → ℂ) (Q : I → Matrix Y Unit ℂ) (i j : I) :
    ((purifiedList w Q)ᴴ * purifiedList w Q) i j = environmentPair w i j * pureGram Q i j := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,environmentPair,sum_mul,gram_pair,Matrix.mul_apply]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [Matrix.conjTranspose_apply,purifiedList,Matrix.of_apply,star_mul']
  ring

omit [Fintype I] [DecidableEq I] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem proportional_push {P : Matrix X Unit ℂ} {Q : Matrix Y Unit ℂ}
    {V : E → Matrix Y X ℂ} {z : E → ℂ} (hz : ∑ e, star (z e) * z e = 1)
    (h : ∀ e, V e * P = z e • Q) :
    push V (projectColumn P) = projectColumn Q := by
  have hf (e : E) : V e * projectColumn P * (V e)ᴴ =
      (star (z e) * z e) • projectColumn Q := by
    rw [projectColumn,← Matrix.mul_assoc,Matrix.mul_assoc (V e*P),
      ← Matrix.conjTranspose_mul,h,Matrix.conjTranspose_smul,Matrix.mul_smul,
      Matrix.smul_mul,smul_smul,projectColumn]
  rw [push]
  simp_rw [hf]
  rw [← sum_smul,hz,one_smul]

theorem channel_of_gram (y : Y) (hw : ∀ i, environmentPair w i i = 1)
    (he : ∀ i j, pureGram P i j = environmentPair w i j * pureGram Q i j) :
    ∃ V : E ⊕ X → Matrix Y X ℂ, TP V ∧
      ∀ i, push V (projectColumn (P i)) = projectColumn (Q i) := by
  have hg : (purifiedList w Q)ᴴ * purifiedList w Q = (vectorList P)ᴴ * vectorList P :=
    Matrix.ext fun i j => (purified_gram w Q i j).trans (he i j).symm
  obtain ⟨D,hd,hf,hp⟩ := align_gram _ _ hg
  refine ⟨complete y D,complete_tp y hp,fun i => ?_⟩
  let z := Sum.elim (w i) (fun _ : X => (0:ℂ))
  have hz : ∑ e, star (z e) * z e = 1 := by
    rw [Fintype.sum_sum_type]
    simp only [z,Sum.elim_inl,Sum.elim_inr,mul_zero,sum_const_zero,add_zero]
    exact hw i
  apply proportional_push hz
  rintro (e|x)
  · ext k u
    cases u
    exact congrFun (congrFun hd (e,k)) i
  · have h : Dᴴ*D*P i = P i := Matrix.ext fun k u => by
      cases u
      exact congrFun (congrFun hf k) i
    change eraseTo y x * (1-Dᴴ*D) * P i = (0:ℂ) • Q i
    rw [Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,h,sub_self,Matrix.mul_zero,zero_smul]

theorem pure_channel_iff (y : Y)
    (hp : ∀ i, (P i)ᴴ * P i = 1) (hq : ∀ i, (Q i)ᴴ * Q i = 1) :
    (∃ (F : Type) (iF : Fintype F), letI : Fintype F := iF; ∃ V : F → Matrix Y X ℂ, TP V ∧
      ∀ i, push V (projectColumn (P i)) = projectColumn (Q i)) ↔
    (∃ (F : Type) (iF : Fintype F), letI : Fintype F := iF; ∃ w : I → F → ℂ, (∀ i, environmentPair w i i = 1) ∧
      ∀ i j, pureGram P i j = environmentPair w i j * pureGram Q i j) := by
  constructor
  · rintro ⟨F,iF,V,hv,he⟩
    let _ : Fintype F := iF
    obtain ⟨w,hw,h⟩ := factor_gram hv hp hq he
    exact ⟨F,iF,w,hw,h⟩
  · rintro ⟨F,iF,w,hw,he⟩
    let _ : Fintype F := iF
    obtain ⟨V,hv,h⟩ := channel_of_gram y hw he
    exact ⟨F ⊕ X,inferInstance,V,hv,h⟩

end QuantumImmanantPetz
