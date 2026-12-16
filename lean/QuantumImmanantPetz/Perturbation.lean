module

public import QuantumImmanantPetz.Bounds

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Continuity at singular inputs is taken along a Hermitian affine line.
The real power on that line is continuous for both positive exponents.
The distance estimate is uniform over the environment of the decoder. -/

open scoped Matrix.Norms.L2Operator

variable {I X Y E F : Type} {a t : ℝ}

def blend (ω A : Matrix X X ℂ) (t : ℝ) :=
  ((1-t:ℝ):ℂ) • A + (t:ℂ) • ω

theorem blend_zero (ω A : Matrix X X ℂ) : blend ω A 0 = A := by simp [blend]

theorem push_blend [Fintype E] [Fintype X] (V : E → Matrix Y X ℂ)
    (ω A : Matrix X X ℂ) (t : ℝ) :
    push V (blend ω A t) = blend (push V ω) (push V A) t := by
  simp only [blend,push,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    smul_sum,sum_add_distrib]

theorem blend_trace [Fintype X] {A ω : Matrix X X ℂ} (ht : A.trace = 1) (hw : ω.trace = 1)
    (t : ℝ) : (blend ω A t).trace = 1 := by
  rw [blend,Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ht, hw,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, Complex.ofReal_sub, Complex.ofReal_one]
  exact sub_add_cancel _ _

def white : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal fun _ => ((1/4:ℝ):ℂ)

theorem white_trace : white.trace = 1 := by
  norm_num [white,Matrix.trace_diagonal,Fin.sum_univ_four]

theorem white_pd : white.PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun _ => Complex.zero_lt_real.mpr (by norm_num)

theorem blend_faithful {A : Matrix (Fin 4) (Fin 4) ℂ} (ha : A.PosSemidef)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) : (blend white A t).PosDef := by
  apply Matrix.PosDef.posSemidef_add (ha.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr ht.2.le)))
  rw [white, ← Matrix.diagonal_smul]
  apply Matrix.posDef_diagonal_iff.mpr
  intro i
  rw [Pi.smul_apply,smul_eq_mul,← Complex.ofReal_mul]
  exact Complex.zero_lt_real.mpr (mul_pos ht.1 (by norm_num))

variable [Fintype X] [DecidableEq X] {A B ω : Matrix X X ℂ}

theorem blend_power_continuous (ha : A.PosSemidef) (hw : ω.PosSemidef) (h : 0 ≤ a) :
    Continuous (fun t => cfc (fun x : ℝ => x^a) (blend ω A t)) := by
  have hb : Continuous (blend ω A) := by unfold blend; fun_prop
  have hs (t : ℝ) : IsSelfAdjoint (blend ω A t) := by
    change (blend ω A t)ᴴ = blend ω A t
    simp only [blend, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, ha.isHermitian.eq, hw.isHermitian.eq]
  exact Continuous.cfc_of_mem_nhdsSet (s := Set.univ) (p := IsSelfAdjoint)
    (fun x : ℝ => x^a) Filter.univ_mem hb hs (Real.continuous_rpow_const h).continuousOn

theorem blend_overlap_continuous (ha : A.PosSemidef) (hb : B.PosSemidef) (hw : ω.PosSemidef)
    (h : a ∈ Set.Ioo (0:ℝ) 1) :
    Continuous (fun t => qOverlap a (blend ω A t) (blend ω B t)) :=
  Complex.continuous_re.comp ((blend_power_continuous ha hw h.1.le).matrix_mul
    (blend_power_continuous hb hw (sub_nonneg.mpr h.2.le))).matrix_trace

theorem blend_permanent_continuous [Fintype I] [DecidableEq I] {ρ : I → Matrix X X ℂ}
    (hr : ∀ i, (ρ i).PosSemidef) (hw : ω.PosSemidef) (h : a ∈ Set.Ioo (0:ℝ) 1) :
    Continuous (fun t => (quantumArray a (fun i => blend ω (ρ i) t)).permanent) := by
  simp only [permanent_sum,term,quantumArray,Matrix.of_apply]
  exact continuous_finsetSum _ fun _ _ => continuous_finsetProd _ fun _ _ =>
    blend_overlap_continuous (hr _) (hr _) hw h

variable [Fintype Y] [Fintype E] [Fintype F] {V : E → Matrix Y X ℂ} {R : F → Matrix X Y ℂ}

theorem error_cap [DecidableEq Y] (hv : TP V) (hr : TP R)
    (ha : A.PosSemidef) (ht : A.trace = 1) :
    traceSize (push R (push V A) - A) ≤ 2 :=
  state_cap (push_psd R (push_psd V ha)) (by rw [push_trace hr,push_trace hv,ht]) ha ht

theorem perturbation_error [DecidableEq Y] (hv : TP V) (hr : TP R)
    (ha : A.PosSemidef) (ht : A.trace = 1) (hw : ω.PosSemidef) (hs : ω.trace = 1)
    (hp : 0 ≤ t) :
    traceSize (push R (push V A) - A) ≤
      traceSize (push R (push V (blend ω A t)) - blend ω A t) + 4*t := by
  apply traceSize_le
  intro U hu
  let f := fun Z => ((push R (push V Z) - Z)*U).trace.re
  have h (Z : Matrix X X ℂ) (hz : Z.PosSemidef) (he : Z.trace = 1) : |f Z| ≤ 2 :=
    (traceSize_test _ hu).trans (error_cap hv hr hz he)
  have hm : f (blend ω A t) = (1-t)*f A + t*f ω := by
    unfold f
    rw [push_blend,push_blend]
    simp only [blend,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.trace_sub,
      Matrix.trace_add, Matrix.trace_smul,smul_eq_mul, Complex.sub_re,Complex.add_re,
      Complex.re_ofReal_mul]
    ring
  have hd : |f (blend ω A t)| ≤ traceSize (push R (push V (blend ω A t)) - blend ω A t) :=
    traceSize_test _ hu
  rw [hm] at hd
  have h₁ := abs_le.mp (h A ha ht)
  have h₂ := abs_le.mp (h ω hw hs)
  change |f A| ≤ _
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp hd).1, mul_le_mul_of_nonneg_left h₁.1 hp,
      mul_le_mul_of_nonneg_left h₂.2 hp]
  · linarith only [(abs_le.mp hd).2, mul_le_mul_of_nonneg_left h₁.2 hp,
      mul_le_mul_of_nonneg_left h₂.1 hp]

end QuantumImmanantPetz
