module

public import QuantumImmanantPetz.BalancePair

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {I X Y E : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℂ}

def scoreMatrix (S A : Matrix X X ℂ) := invRoot S * A * invRoot S

theorem effect_short (h : A.PosSemidef) (he : (1-A).PosSemidef) : contractive A := by
  have h₁ := he.mul_mul_conjTranspose_same (root A)
  rw [root_star h,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,root_sq h] at h₁
  have e : root A * A * root A = A*A := by
    calc
      _ = root A * (root A * root A) * root A := by rw [root_sq h]
      _ = _ := by rw [← Matrix.mul_assoc,root_sq h,Matrix.mul_assoc,root_sq h]
  rw [e] at h₁
  have h₂ := Matrix.posSemidef_conjTranspose_mul_self (1-A)
  rw [he.isHermitian.eq,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one] at h₂
  have h₃ := h₂.add (h₁.add h₁)
  rw [show 1-A-(A-A*A)+(A-A*A+(A-A*A)) = 1-A*A by abel] at h₃
  rw [contractive,h.isHermitian.eq]
  exact ⟨h₃,h₃⟩

theorem score_self (ha : A.PosSemidef) :
    scoreMatrix A A = root A * invRoot A := by
  have h : invRoot A = spectrumMatrix (basis ha) (fun i => (Real.sqrt (levels ha i))⁻¹) :=
    ha.isHermitian.cfc_eq _
  have e : invRoot A * root A = root A * invRoot A := by
    rw [h,spectral_root ha,spectrum_mul_same ha,spectrum_mul_same ha]
    exact congrArg (spectrumMatrix (basis ha)) (funext fun _ => mul_comm _ _)
  calc
    _ = invRoot A * (root A * root A) * invRoot A := by rw [scoreMatrix, root_sq ha]
    _ = _ := by rw [← Matrix.mul_assoc,e,inverse_root_law ha]

theorem score_psd {B : Matrix X X ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (scoreMatrix A B).PosSemidef := by
  have e := hb.mul_mul_conjTranspose_same (invRoot A)
  rwa [invRoot_star ha] at e

theorem score_projection (ha : A.PosSemidef) :
    scoreMatrix A A * scoreMatrix A A = scoreMatrix A A := by
  rw [score_self ha,← Matrix.mul_assoc,inverse_root_law ha]

variable [Fintype I] {p : I → ℝ} {ρ : I → Matrix X X ℂ}

omit [DecidableEq X] in
theorem mixture_trace (ht : ∀ i, (ρ i).trace = 1) (hw : ∑ i, p i = 1) :
    (mix p ρ).trace = 1 := by
  simp only [mix,Matrix.trace_sum,Matrix.trace_smul,ht,smul_eq_mul,mul_one,← Complex.ofReal_sum,
    hw,Complex.ofReal_one]

theorem score_member (hp : ∀ i, 0 < p i) (hr : ∀ i, (ρ i).PosSemidef) (i : I) :
    sandwich (mix p ρ) (scoreMatrix (mix p ρ) (ρ i)) = ρ i := by
  let S := mix p ρ
  have h : S.PosSemidef := mix_psd hp hr
  have e : root S * invRoot S * root (ρ i) = root (ρ i) := member_projection hp hr i
  have f := congrArg (fun M => M*Mᴴ) e
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,root_star (hr i),
    root_star h,invRoot_star h,root_sq (hr i)] at f
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (root S * invRoot S),root_sq (hr i)] at f
  change root S * (invRoot S * ρ i * invRoot S) * root S = ρ i
  simpa only [Matrix.mul_assoc] using f

theorem score_effect (hp : ∀ i, 0 < p i) (hr : ∀ i, (ρ i).PosSemidef) (i : I) :
    contractive ((p i : ℂ) • scoreMatrix (mix p ρ) (ρ i)) := by
  let S := mix p ρ
  let F := fun k => (p k : ℂ) • scoreMatrix S (ρ k)
  have h : S.PosSemidef := mix_psd hp hr
  have hn (k : I) : (F k).PosSemidef :=
    (score_psd h (hr k)).smul (Complex.zero_le_real.mpr (hp k).le)
  have he : ∑ k, F k = scoreMatrix S S := by
    change _ = invRoot S * (∑ k, (p k : ℂ) • ρ k) * invRoot S
    simp only [F,scoreMatrix,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  have hd := projection_defect (score_psd h h).isHermitian.eq (score_projection h)
  rw [← he,← add_sum_erase _ F (mem_univ i)] at hd
  have hu := hd.add (Matrix.posSemidef_sum (x := F) (univ.erase i) (fun k _ => hn k))
  rw [← sub_sub,sub_add_cancel] at hu
  exact effect_short (hn i) hu

variable [Fintype Y] [DecidableEq Y] [Fintype E]

def petzStack (V : E → Matrix Y X ℂ) (S : Matrix X X ℂ) : Matrix (E × X) Y ℂ :=
  Matrix.of fun x y => petzKraus V S x.1 x.2 y

theorem petz_gram (V : E → Matrix Y X ℂ) (ha : A.PosSemidef) :
    (petzStack V A)ᴴ * petzStack V A = scoreMatrix (push V A) (push V A) := by
  rw [← slice_gram]
  change ∑ e, (petzKraus V A e)ᴴ * petzKraus V A e =
    invRoot (push V A) * (∑ e, V e * A * (V e)ᴴ) * invRoot (push V A)
  rw [Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun e _ => ?_
  rw [petzKraus,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,root_star ha,invRoot_star (push_psd V ha)]
  let T := invRoot (push V A)
  change T*(V e * root A)*(root A*(V e)ᴴ*T) = T*(V e*A*(V e)ᴴ)*T
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc T (V e),Matrix.mul_assoc (T*V e),root_sq ha]
  simp only [Matrix.mul_assoc]

theorem petz_complete (x : X) (V : E → Matrix Y X ℂ) (hp : ∀ i, 0 < p i)
    (hr : ∀ i, (ρ i).PosSemidef) :
    let R := complete x (petzStack V (mix p ρ))
    TP R ∧ ∀ i, push R (push V (ρ i)) = petz V (mix p ρ) (push V (ρ i)) := by
  intro R
  let S := mix p ρ
  let D := petzStack V S
  have h : S.PosSemidef := mix_psd hp hr
  have hd : Dᴴ*D = scoreMatrix (push V S) (push V S) := petz_gram V h
  refine ⟨complete_tp x (by rw [hd]; exact score_projection (push_psd V h)),fun i => ?_⟩
  have he : (1-Dᴴ*D) * root (push V (ρ i)) = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,hd,score_self (push_psd V h)]
    unfold S
    rw [mix_push]
    change root (outputs V ρ i) -
      root (mix p (outputs V ρ)) * invRoot (mix p (outputs V ρ)) * root (outputs V ρ i) = 0
    rw [member_projection hp (ρ := outputs V ρ) (fun k => push_psd V (hr k)) i, sub_self]
  have hz : (1-Dᴴ*D) * push V (ρ i) = 0 := by
    calc
      _ = (1-Dᴴ*D) * (root (push V (ρ i))*root (push V (ρ i))) := by
        rw [root_sq (push_psd V (hr i))]
      _ = 0 := by rw [← Matrix.mul_assoc,he,Matrix.zero_mul]
  rw [push,Fintype.sum_sum_type,petz_eq_push V h]
  have hzero (y : Y) : R (Sum.inr y) * push V (ρ i) * (R (Sum.inr y))ᴴ = 0 := by
    change eraseTo x y * (1-Dᴴ*D) * push V (ρ i) * _ = _
    rw [Matrix.mul_assoc (eraseTo x y),hz,Matrix.mul_zero,Matrix.zero_mul]
  rw [sum_eq_zero (fun y _ => hzero y),add_zero]
  rfl

end QuantumImmanantPetz
