module

public import QuantumImmanantPetz.DirectSum

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {X Y I E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A C : Matrix X X ℂ} {B D : Matrix Y Y ℂ} {t : ℝ}

def joined (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) (t : ℝ) :=
  direct (((1-t:ℝ):ℂ) • A) ((t:ℂ) • B)

theorem joined_psd (ha : A.PosSemidef) (hb : B.PosSemidef) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (joined A B t).PosSemidef :=
  direct_psd (ha.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr ht.2)))
    (hb.smul (Complex.zero_le_real.mpr ht.1))

omit [DecidableEq X] [DecidableEq Y] in
theorem joined_trace (ha : A.trace = 1) (hb : B.trace = 1) (t : ℝ) : (joined A B t).trace = 1 := by
  rw [joined,direct_trace,Matrix.trace_smul,Matrix.trace_smul,ha,hb,smul_eq_mul,
    smul_eq_mul,mul_one,mul_one,Complex.ofReal_sub,Complex.ofReal_one,sub_add_cancel]

theorem qOverlap_scale (ha : A.PosSemidef) (hc : C.PosSemidef) {s : ℝ} (hs : 0 ≤ s) (a : ℝ) :
    qOverlap a ((s:ℂ) • A) ((s:ℂ) • C) = s * qOverlap a A C := by
  rw [qOverlap,power_scalar ha hs,power_scalar hc hs,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,← Complex.ofReal_mul,show s^a*s^(1-a) = s from ker_diag a hs,
    Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  rfl

theorem qOverlap_direct (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (hd : D.PosSemidef) (a : ℝ) :
    qOverlap a (direct A B) (direct C D) = qOverlap a A C + qOverlap a B D := by
  rw [qOverlap,direct_power ha hb,direct_power hc hd,direct_mul,direct_trace,Complex.add_re]
  rfl

theorem joined_array {ρ : I → Matrix X X ℂ} {σ : I → Matrix Y Y ℂ}
    (hr : ∀ i, (ρ i).PosSemidef) (hs : ∀ i, (σ i).PosSemidef)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (a : ℝ) :
    quantumArray a (fun i => joined (ρ i) (σ i) t) =
      segmentArray (quantumArray a ρ) (quantumArray a σ) t := by
  have h₀ := sub_nonneg.mpr ht.2
  have h₁ := Complex.zero_le_real.mpr h₀
  have h₂ := Complex.zero_le_real.mpr ht.1
  ext i j
  simp only [quantumArray,Matrix.of_apply,joined,segmentArray]
  rw [qOverlap_direct ((hr i).smul h₁) ((hs i).smul h₂) ((hr j).smul h₁) ((hs j).smul h₂),
    qOverlap_scale (hr i) (hr j) h₀,qOverlap_scale (hs i) (hs j) ht.1]

def keepLeft (X : Type) [DecidableEq X] (V : E → Matrix Y Y ℂ) :
    Option E → Matrix (X ⊕ Y) (X ⊕ Y) ℂ :=
  fun k => Option.elim k (direct 1 0) (fun e => direct 0 (V e))

variable [Fintype E]

theorem keepLeft_tp (X : Type) [Fintype X] [DecidableEq X] {V : E → Matrix Y Y ℂ} (hv : TP V) :
    TP (keepLeft X V) := by
  rw [TP,Fintype.sum_option]
  change (direct (1 : Matrix X X ℂ) (0 : Matrix Y Y ℂ))ᴴ * direct 1 0 +
    (∑ e, (direct (0 : Matrix X X ℂ) (V e))ᴴ * direct 0 (V e)) = _
  simp only [direct_star,direct_mul,Matrix.conjTranspose_one,Matrix.conjTranspose_zero,
    Matrix.one_mul,Matrix.zero_mul,direct_sum,sum_const_zero,direct_add,add_zero,zero_add]
  rw [show ∑ e, (V e)ᴴ*V e = 1 from hv,direct, Matrix.fromBlocks_one]

omit [DecidableEq Y] in
theorem keepLeft_push (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) (V : E → Matrix Y Y ℂ) (t : ℝ) :
    push (keepLeft X V) (joined A B t) = joined A (push V B) t := by
  rw [push,Fintype.sum_option]
  change direct (1 : Matrix X X ℂ) (0 : Matrix Y Y ℂ) * joined A B t * (direct 1 0)ᴴ +
    (∑ e, direct (0 : Matrix X X ℂ) (V e) * joined A B t * (direct 0 (V e))ᴴ) = _
  simp only [joined, direct_star, direct_mul, Matrix.conjTranspose_one,
    Matrix.conjTranspose_zero, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    direct_sum, sum_const_zero, direct_add, smul_zero, add_zero, zero_add,
    Matrix.mul_smul, Matrix.smul_mul, ← smul_sum, push]

end QuantumImmanantPetz
