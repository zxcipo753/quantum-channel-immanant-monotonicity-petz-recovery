module

public import QuantumImmanantPetz.ResolventBounds

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

open MeasureTheory

theorem envelope_integral {a : ℝ} (h : a ∈ Set.Ioo (0:ℝ) 1) :
    IntegrableOn (envelope a) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0:ℝ), envelope a t) = 1/(1-a) + 1/a := by
  have h₁ : -1 < -a := neg_lt_neg h.2
  have h₂ : -a-1 < -1 := by linarith only [h.1]
  have e₁ : Set.EqOn (envelope a) (fun t => t ^ (-a)) (Set.Ioc (0:ℝ) 1) :=
    fun _ ht => ite_eq_left ht.2
  have e₂ : Set.EqOn (envelope a) (fun t => t ^ (-a-1)) (Set.Ioi (1:ℝ)) :=
    fun _ ht => ite_eq_right (not_le.mpr ht)
  have i₁ : IntegrableOn (envelope a) (Set.Ioc (0:ℝ) 1) :=
    (integrableOn_congr_fun e₁ measurableSet_Ioc).mpr (intervalIntegral.intervalIntegrable_rpow' h₁).1
  have i₂ : IntegrableOn (envelope a) (Set.Ioi (1:ℝ)) :=
    (integrableOn_congr_fun e₂ measurableSet_Ioi).mpr (integrableOn_Ioi_rpow_of_lt h₂ zero_lt_one)
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  refine ⟨i₁.union i₂, ?_⟩
  rw [setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi i₁ i₂,
    setIntegral_congr_fun measurableSet_Ioc e₁, setIntegral_congr_fun measurableSet_Ioi e₂,
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl h₁),
    integral_Ioi_rpow_of_lt h₂ zero_lt_one, Real.one_rpow, Real.one_rpow,
    Real.zero_rpow (by linarith : -a+1 ≠ 0), sub_zero,
    show -a+1 = 1-a by ring, sub_add_cancel, neg_div_neg_eq]

theorem square_integral {f g k : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0))
    (hg : IntegrableOn g (Set.Ioi 0)) (hk : IntegrableOn k (Set.Ioi 0))
    (hpos : ∀ t : ℝ, 0 < t → 0 < k t) (hp : 0 < ∫ t in Set.Ioi (0:ℝ), k t)
    (h : ∀ t : ℝ, 0 < t → f t ^ 2 ≤ g t * k t) :
    (∫ t in Set.Ioi (0:ℝ), f t)^2 ≤ (∫ t in Set.Ioi (0:ℝ), g t) * ∫ t in Set.Ioi (0:ℝ), k t := by
  have l (r : ℝ) : 2*r*(∫ t in Set.Ioi (0:ℝ), f t) ≤
      (∫ t in Set.Ioi (0:ℝ), g t) + r^2*(∫ t in Set.Ioi (0:ℝ), k t) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hg (hk.const_mul (r^2))]
    apply setIntegral_mono_on (hf.const_mul _) (hg.add (hk.const_mul _)) measurableSet_Ioi
    intro t ht
    dsimp only [Pi.add_apply]
    apply le_of_mul_le_mul_right _ (hpos t ht)
    linarith only [sq_nonneg (f t - r * k t), h t ht]
  have m := l ((∫ t in Set.Ioi (0:ℝ), f t) / (∫ t in Set.Ioi (0:ℝ), k t))
  field_simp at m
  linarith only [m]

theorem integrates.sub {X Y : Type} {F G : ℝ → Matrix X Y ℂ} {M N : Matrix X Y ℂ}
    (hf : integrates F M) (hg : integrates G N) :
    integrates (fun t => F t - G t) (M - N) := by
  intro i j
  simp only [Matrix.sub_apply]
  exact ⟨(hf i j).1.sub (hg i j).1, by rw [integral_sub (hf i j).1 (hg i j).1,
    (hf i j).2, (hg i j).2]⟩

theorem integrates.realTrace {X : Type} [Fintype X] {F : ℝ → Matrix X X ℂ} {M : Matrix X X ℂ}
    (hf : integrates F M) :
    IntegrableOn (fun t => (F t).trace.re) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0:ℝ), (F t).trace.re) = M.trace.re := by
  have hi : IntegrableOn (fun t => (F t).trace) (Set.Ioi 0) :=
    integrable_finsetSum univ (f := fun i t => F t i i) (fun i _ => (hf i i).1)
  refine ⟨hi.re, (integral_re hi).trans ?_⟩
  apply congrArg Complex.re
  change (∫ t in Set.Ioi (0:ℝ), ∑ i, F t i i) = ∑ i, M i i
  rw [integral_finsetSum univ (f := fun i t => F t i i) fun i _ => (hf i i).1]
  exact sum_congr rfl fun i _ => (hf i i).2

def transferConst (a : ℝ) := Real.sqrt (mellin a * (1/(1-a) + 1/a)) / mellin (1/2)

variable {X Y E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
variable {A B : Matrix X X ℂ} {V : E → Matrix Y X ℂ}

def residue (V : E → Matrix Y X ℂ) (A B : Matrix X X ℂ) :=
  root (push V A) * root (push V B) - push V (root A * root B)

theorem transfer_test (hv : TP V) (ha : A.PosSemidef) (hb : B.PosSemidef)
    {U : Matrix Y Y ℂ} (hA : charge (push V A) U ≤ 1) (hB : charge (push V B) Uᴴ ≤ 1)
    {a : ℝ} (h : a ∈ Set.Ioo (0:ℝ) 1) :
    |(residue V A B * U).trace.re| ≤
      transferConst a * Real.sqrt (qOverlap a (push V A) (push V B) - qOverlap a A B) := by
  have hf := (((wave_integral (push_psd V ha) (push_psd V hb)).sub
    ((wave_integral ha hb).push V)).right U).realTrace
  have hi := integrand_integrable h ha hb
  have ho := integrand_integrable h (push_psd V ha) (push_psd V hb)
  have he := envelope_integral h
  have hp : 0 < 1/(1-a) + 1/a :=
    add_pos (one_div_pos.mpr (sub_pos.mpr h.2)) (one_div_pos.mpr h.1)
  have hen (t : ℝ) (ht : 0 < t) : 0 < envelope a t := by
    unfold envelope
    split <;> exact Real.rpow_pos_of_pos ht _
  have hh := square_integral hf.1 (ho.sub hi) he.1 hen (he.2.symm ▸ hp)
    (fun _ ht => wave_bound hv ha hb hA hB h ht)
  dsimp only [Pi.sub_apply] at hh
  rw [hf.2, push_smul, ← smul_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, integral_sub ho hi, integral_overlap h, integral_overlap h, he.2,
    ← sub_mul, mul_assoc, mul_comm (_ - _) (mellin _ * _)] at hh
  have hm := mellin_pos (by norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1)
  have r := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hm, Real.sqrt_mul (mul_pos (mellin_pos h) hp).le] at r
  rw [transferConst, div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm |(residue V A B * U).trace.re|]
  exact r

theorem quantitative_transfer (hv : TP V) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hA : A.trace = 1) (hB : B.trace = 1) {U : Matrix Y Y ℂ} (hu : contractive U)
    {a : ℝ} (h : a ∈ Set.Ioo (0:ℝ) 1) :
    |(residue V A B * U).trace.re| ≤
      transferConst a * Real.sqrt (qOverlap a (push V A) (push V B) - qOverlap a A B) := by
  refine transfer_test hv ha hb ?_ ?_ h
  · simpa only [push_trace hv,hA,Complex.one_re] using charge_le_trace (push_psd V ha) hu.1
  · simpa only [push_trace hv,hB,Complex.one_re] using charge_le_trace (push_psd V hb) hu.adjoint.1

end QuantumImmanantPetz
