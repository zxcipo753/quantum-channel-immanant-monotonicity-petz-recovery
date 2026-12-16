module

public import QuantumImmanantPetz.MarkedPair

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! A common contraction and three norming tests are obtained
simultaneously from the finite-dimensional minimax theorem. -/

open scoped MatrixOrder Matrix.Norms.L2Operator

variable {Y J : Type} [Fintype Y] [DecidableEq Y] [Fintype J] [DecidableEq J]

theorem short_iff_opNorm (M : Matrix J Y ℂ) : shortMap M ↔ ‖M‖ ≤ 1 := by
  have h : (1-Mᴴ*M).PosSemidef ↔ ‖M‖ ≤ 1 := by
    rw [← Matrix.le_iff,← CStarAlgebra.norm_le_one_iff_of_nonneg _
      (Matrix.posSemidef_conjTranspose_mul_self M).nonneg,
      Matrix.l2_opNorm_conjTranspose_mul_self,← sq,sq_le_one_iff₀ (norm_nonneg _)]
  refine ⟨fun hs => h.mp hs.1,fun he => ⟨h.mpr he,?_⟩⟩
  have k := defect_flip M zero_le_one (by rw [Complex.ofReal_one,one_smul]; exact h.mpr he)
  rwa [Complex.ofReal_one,one_smul] at k

variable (A : Fin 3 → Matrix Y Y ℂ) (D : Fin 3 → Matrix J Y ℂ)

def payout (U : Matrix J Y ℂ) (T : Fin 3 → Matrix Y J ℂ) :=
  ∑ i, ((D i-U*A i)*T i).trace.re

omit [DecidableEq J] [DecidableEq Y] in
theorem payout_left (T : Fin 3 → Matrix Y J ℂ) (U W : Matrix J Y ℂ)
    {r s : ℝ} (h : r+s=1) :
    payout A D (r • U + s • W) T = r * payout A D U T + s * payout A D W T := by
  have he (i : Fin 3) : D i-(r • U+s • W)*A i =
      r • (D i-U*A i) + s • (D i-W*A i) := by
    rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,smul_sub,smul_sub,
      sub_add_sub_comm,← add_smul,h,one_smul]
  rw [payout,payout,payout]
  simp_rw [he]
  simp only [Matrix.add_mul,Matrix.smul_mul,Matrix.trace_add,Matrix.trace_smul,
    Complex.add_re,Complex.smul_re,smul_eq_mul,sum_add_distrib,mul_sum]

omit [DecidableEq J] [DecidableEq Y] in
theorem payout_right (U : Matrix J Y ℂ) (T S : Fin 3 → Matrix Y J ℂ) (r s : ℝ) :
    payout A D U (r • T+s • S) = r * payout A D U T + s * payout A D U S := by
  simp only [payout,Pi.add_apply,Pi.smul_apply,Matrix.mul_add,Matrix.mul_smul,Matrix.trace_add,
    Matrix.trace_smul,Complex.add_re,Complex.smul_re,smul_eq_mul,sum_add_distrib,mul_sum]

theorem saddle_contraction :
    ∃ (U : Matrix J Y ℂ) (T : Fin 3 → Matrix Y J ℂ), shortMap U ∧ (∀ i, shortMap (T i)) ∧
      ∀ W : Matrix J Y ℂ, shortMap W → ∀ S : Fin 3 → Matrix Y J ℂ, (∀ i, shortMap (S i)) →
        payout A D U S ≤ payout A D W T := by
  let X := Metric.closedBall (0 : Matrix J Y ℂ) 1
  let B := Metric.closedBall (0 : Fin 3 → Matrix Y J ℂ) 1
  have hx (U : Matrix J Y ℂ) : U ∈ X ↔ shortMap U := by
    rw [short_iff_opNorm]
    exact (Metric.mem_closedBall.trans (by rw [dist_zero_right]))
  have hb (T : Fin 3 → Matrix Y J ℂ) : T ∈ B ↔ ∀ i, shortMap (T i) := by
    simp only [B,Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one,
      short_iff_opNorm]
  have cx : Convex ℝ X := convex_closedBall _ _
  have cb : Convex ℝ B := convex_closedBall _ _
  have lx (T : Fin 3 → Matrix Y J ℂ) : Continuous (fun U => payout A D U T) :=
    continuous_finsetSum _ fun _ _ => Complex.continuous_re.comp
      (((continuous_const.sub (continuous_id.matrix_mul continuous_const)).matrix_mul
        continuous_const).matrix_trace)
  have lb (U : Matrix J Y ℂ) : Continuous (fun T => payout A D U T) :=
    continuous_finsetSum _ fun i _ => Complex.continuous_re.comp
      ((continuous_const.matrix_mul (continuous_apply i)).matrix_trace)
  have ax (T : Fin 3 → Matrix Y J ℂ) : ConvexOn ℝ X (fun U => payout A D U T) :=
    ⟨cx,fun U _ W _ _ _ _ _ h => (payout_left A D T U W h).le⟩
  have ab (U : Matrix J Y ℂ) : ConcaveOn ℝ B (payout A D U) :=
    ⟨cb,fun T _ S _ r s _ _ _ => (payout_right A D U T S r s).ge⟩
  obtain ⟨U,hu,T,ht,hm⟩ := Sion.exists_isSaddlePointOn (f := payout A D)
    (X := X) (Y := B) ⟨0,Metric.mem_closedBall_self zero_le_one⟩ cx
    (isCompact_closedBall _ _) (fun T _ => (lx T).continuousOn.lowerSemicontinuousOn)
    (fun T _ => (ax T).quasiconvexOn) cb ⟨0,Metric.mem_closedBall_self zero_le_one⟩
    (isCompact_closedBall _ _) (fun U _ => (lb U).continuousOn.upperSemicontinuousOn)
    (fun U _ => (ab U).quasiconcaveOn)
  exact ⟨U,T,(hx U).mp hu,(hb T).mp ht,fun W hw S hs => hm W ((hx W).mpr hw) S ((hb S).mpr hs)⟩

end QuantumImmanantPetz
