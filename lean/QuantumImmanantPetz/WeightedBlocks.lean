module

public import QuantumImmanantPetz.TraceDistance

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {I X Y J E : Type}

def cols (M : Matrix X (I × Y) ℂ) (i : I) : Matrix X Y ℂ :=
  Matrix.of fun x y => M x (i,y)

def weigh (p : I → ℝ) (M : Matrix X (I × Y) ℂ) : Matrix X (I × Y) ℂ :=
  Matrix.of fun x k => (Real.sqrt (p k.1) : ℂ) * M x k

theorem cols_weigh (p : I → ℝ) (M : Matrix X (I × Y) ℂ) (i : I) :
    cols (weigh p M) i = (Real.sqrt (p i) : ℂ) • cols M i := rfl

theorem hs_cols [Fintype X] [Fintype I] [Fintype Y] (M N : Matrix X (I × Y) ℂ) :
    (∑ i, hs (cols M i - cols N i)) = hs (M-N) := by
  simp only [hs_sum, Fintype.sum_prod_type, Matrix.sub_apply, cols, Matrix.of_apply]

theorem col_product [Fintype X] (p : I → ℝ) (M : Matrix X (I × Y) ℂ) (i j : I) :
    (cols (weigh p M) i)ᴴ * cols (weigh p M) j =
      ((Real.sqrt (p i) * Real.sqrt (p j) : ℝ) : ℂ) • ((cols M i)ᴴ * cols M j) := by
  rw [cols_weigh, cols_weigh, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]

theorem col_state [Fintype Y] {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (M : Matrix X (I × Y) ℂ) (i : I) :
    cols (weigh p M) i * (cols (weigh p M) i)ᴴ =
      (p i : ℂ) • (cols M i * (cols M i)ᴴ) := by
  rw [cols_weigh, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp i)]

theorem align_cols [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype J] [DecidableEq J] [Fintype E]
    (x : X) (W : Matrix J (I × Y) ℂ) (L : Matrix (E × X) (I × Y) ℂ)
    (h : Lᴴ * L = Wᴴ * W) :
    ∃ R : E ⊕ J → Matrix X J ℂ, TP R ∧ ∀ i : I,
      push R (cols W i * (cols W i)ᴴ) =
        ∑ e, cols (slice L e) i * (cols (slice L e) i)ᴴ := by
  obtain ⟨D, hl, hp, hd⟩ := align_gram W L h
  refine ⟨complete x D, complete_tp x hd, fun i => ?_⟩
  let P := cols W i
  have he (e : E) : complete x D (Sum.inl e) * P = cols (slice L e) i :=
    Matrix.ext fun k y => congrFun (congrFun hl (e,k)) (i,y)
  have hz (j : J) : complete x D (Sum.inr j) * P = 0 := by
    have h' : Dᴴ * D * P = P := Matrix.ext fun k y => congrFun (congrFun hp k) (i,y)
    change eraseTo x j * (1-Dᴴ*D) * P = _
    rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, h', sub_self, Matrix.mul_zero]
  have hm (u : E ⊕ J) : complete x D u * (P*Pᴴ) * (complete x D u)ᴴ =
      (complete x D u * P) * (complete x D u * P)ᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  change push _ (P * Pᴴ) = _
  rw [push, Fintype.sum_sum_type]
  simp only [hm, he, hz, Matrix.zero_mul, sum_const_zero, add_zero]

theorem align_to_root [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
    (j : I × Y) (W : Matrix Y (I × Y) ℂ) :
    ∃ S : Unit ⊕ Y → Matrix (I × Y) Y ℂ, TP S ∧ ∀ i : I,
      push S (cols W i * (cols W i)ᴴ) =
        cols (root (Wᴴ*W)) i * (cols (root (Wᴴ*W)) i)ᴴ := by
  let L : Matrix (Unit × (I × Y)) (I × Y) ℂ := Matrix.of fun u k => root (Wᴴ*W) u.2 k
  have hd : Lᴴ*L = Wᴴ*W := by
    have h := Matrix.posSemidef_conjTranspose_mul_self W
    rw [← slice_gram, Fintype.sum_unique]
    change (root (Wᴴ*W))ᴴ * root (Wᴴ*W) = _
    rw [root_star h, root_sq h]
  obtain ⟨S, hS, he⟩ := align_cols j W L hd
  refine ⟨S, hS, fun i => ?_⟩
  rw [he, Fintype.sum_unique]
  rfl

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
variable {V : E → Matrix Y X ℂ} {ρ : I → Matrix X X ℂ} {p : I → ℝ}

omit [DecidableEq Y] in
theorem weighted_input (hr : ∀ i, (ρ i).PosSemidef) (hv : TP V)
    (hp : ∀ i, 0 ≤ p i) (i : I) :
    (∑ e, cols (slice (weigh p (blockL V ρ)) e) i * (cols (slice (weigh p (blockL V ρ)) e) i)ᴴ) =
      (p i : ℂ) • ρ i := by
  have he (e : E) : cols (slice (weigh p (blockL V ρ)) e) i *
      (cols (slice (weigh p (blockL V ρ)) e) i)ᴴ =
      (p i : ℂ) • (root (ρ i) * ((V e)ᴴ * V e) * root (ρ i)) := by
    change cols (weigh p (slice (blockL V ρ) e)) i * (cols (weigh p (slice (blockL V ρ) e)) i)ᴴ = _
    rw [col_state hp]
    change (p i : ℂ) • ((root (ρ i) * (V e)ᴴ) * (root (ρ i) * (V e)ᴴ)ᴴ) = _
    rw [Matrix.conjTranspose_mul, root_star (hr i), Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  simp_rw [he]
  rw [← smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, show ∑ e, (V e)ᴴ * V e = 1 from hv,
    Matrix.mul_one, root_sq (hr i)]

omit [DecidableEq X] in
theorem weighted_output (V : E → Matrix Y X ℂ) (hr : ∀ i, (ρ i).PosSemidef)
    (hp : ∀ i, 0 ≤ p i) (i : I) :
    cols (weigh p (blockW V ρ)) i * (cols (weigh p (blockW V ρ)) i)ᴴ =
      (p i : ℂ) • push V (ρ i) := by
  have h := push_psd V (hr i)
  rw [col_state hp]
  change (p i : ℂ) • (root (push V (ρ i)) * (root (push V (ρ i)))ᴴ) = _
  rw [root_star h, root_sq h]

end QuantumImmanantPetz
