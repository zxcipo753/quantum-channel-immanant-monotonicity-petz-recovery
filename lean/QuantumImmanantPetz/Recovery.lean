module

public import QuantumImmanantPetz.Alignment
public import QuantumImmanantPetz.Coverage

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! One decoder for a whole experimental family. All columns with the
same label are treated as a single block. -/

variable {I X Y E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]

def quantumArray (a : ℝ) (ρ : I → Matrix X X ℂ) : Matrix I I ℝ :=
  Matrix.of fun i j => qOverlap a (ρ i) (ρ j)

def outputs (V : E → Matrix Y X ℂ) (ρ : I → Matrix X X ℂ) (i : I) := push V (ρ i)

def blockW (V : E → Matrix Y X ℂ) (ρ : I → Matrix X X ℂ) : Matrix Y (I × Y) ℂ :=
  Matrix.of fun y k => root (push V (ρ k.1)) y k.2

def blockL (V : E → Matrix Y X ℂ) (ρ : I → Matrix X X ℂ) : Matrix (E × X) (I × Y) ℂ :=
  Matrix.of fun u k => (root (ρ k.1) * (V u.1)ᴴ) u.2 k.2

variable {V : E → Matrix Y X ℂ} {ρ : I → Matrix X X ℂ}

theorem block_gram (hr : ∀ i, (ρ i).PosSemidef) (hv : TP V)
    {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (he : quantumArray a ρ = quantumArray a (outputs V ρ)) :
    (blockL V ρ)ᴴ * blockL V ρ = (blockW V ρ)ᴴ * blockW V ρ := by
  rw [← slice_gram]
  apply Matrix.ext
  rintro ⟨i,y⟩ ⟨j,z⟩
  have h := root_transfer (hr i) (hr j) hv ha (congrFun (congrFun he i) j)
  have e (u : E) :
      ((slice (blockL V ρ) u)ᴴ * slice (blockL V ρ) u) (i,y) (j,z) =
        (V u * (root (ρ i) * root (ρ j)) * (V u)ᴴ) y z := by
    change ((root (ρ i) * (V u)ᴴ)ᴴ * (root (ρ j) * (V u)ᴴ)) y z = _
    rw [Matrix.conjTranspose_mul, root_star (hr i), Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [Matrix.sum_apply]
  simp_rw [e]
  change (∑ u, (V u * (root (ρ i) * root (ρ j)) * (V u)ᴴ) y z) =
    ((root (push V (ρ i)))ᴴ * root (push V (ρ j))) y z
  rw [root_star (push_psd V (hr i)), h, push, Matrix.sum_apply]

theorem exact_decoder {D : Matrix (E × X) Y ℂ} (x : X) (hr : ∀ i, (ρ i).PosSemidef)
    (hv : TP V) (hl : D * blockW V ρ = blockL V ρ)
    (hp : Dᴴ * D * blockW V ρ = blockW V ρ) (i : I) :
    push (complete x D) (push V (ρ i)) = ρ i := by
  let W := root (push V (ρ i))
  have ho := push_psd V (hr i)
  have he : W * Wᴴ = push V (ρ i) := by unfold W; rw [root_star ho, root_sq ho]
  have hm (e : E) : slice D e * W = root (ρ i) * (V e)ᴴ := by
    ext k y
    exact congrFun (congrFun hl (e,k)) (i,y)
  have hz (y : Y) : eraseTo x y * (1-Dᴴ*D) * W = 0 := by
    have h : Dᴴ * D * W = W := Matrix.ext fun k j => congrFun (congrFun hp k) (i,j)
    rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, h, sub_self, Matrix.mul_zero]
  rw [push, ← he, Fintype.sum_sum_type]
  have f (e : E) : complete x D (Sum.inl e) * (W * Wᴴ) * (complete x D (Sum.inl e))ᴴ =
      root (ρ i) * ((V e)ᴴ * V e) * root (ρ i) := by
    change slice D e * (W*Wᴴ) * (slice D e)ᴴ = _
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (slice D e * W),
      ← Matrix.conjTranspose_mul, hm, Matrix.conjTranspose_mul, root_star (hr i),
      Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have g (y : Y) : complete x D (Sum.inr y) * (W * Wᴴ) * (complete x D (Sum.inr y))ᴴ = 0 := by
    rw [← Matrix.mul_assoc, show complete x D (Sum.inr y) * W = 0 from hz y,
      Matrix.zero_mul, Matrix.zero_mul]
  simp_rw [f, g]
  rw [sum_const_zero, add_zero, ← Matrix.sum_mul, ← Matrix.mul_sum,
    show ∑ e, (V e)ᴴ * V e = 1 from hv, Matrix.mul_one, root_sq (hr i)]

theorem qOverlap_reverse {a : ℝ} (h : a ∈ Set.Ioo (0:ℝ) 1)
    {A B : Matrix X X ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hp : 0 < qOverlap a A B) : 0 < qOverlap a B A := by
  rw [qOverlap_spectral ha hb] at hp
  rw [qOverlap_spectral hb ha]
  let U := (basis ha)ᴴ * basis hb
  have e : (basis hb)ᴴ * basis ha = Uᴴ := by
    rw [show U = (basis ha)ᴴ * basis hb from rfl, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  rw [e, sum_comm]
  have hle : ∀ i j, 0 ≤ ker a (levels ha i) (levels hb j) * Complex.normSq (U i j) :=
    fun i j => mul_nonneg (ker_nonneg a (level_nonneg ha i) (level_nonneg hb j))
      (Complex.normSq_nonneg _)
  obtain ⟨i, _, hi⟩ := (sum_pos_iff_of_nonneg
    (fun i _ => sum_nonneg fun j _ => hle i j)).mp hp
  obtain ⟨j, _, hj⟩ := (sum_pos_iff_of_nonneg (fun j _ => hle i j)).mp hi
  have hx : 0 < levels ha i := (level_nonneg ha i).lt_of_ne fun hz => by
    rw [← hz, ker_zero_left h.1, zero_mul] at hj
    exact lt_irrefl _ hj
  have hy : 0 < levels hb j := (level_nonneg hb j).lt_of_ne fun hz => by
    rw [← hz, ker_zero_right h.2, zero_mul] at hj
    exact lt_irrefl _ hj
  have hn : 0 < Complex.normSq (U i j) := (Complex.normSq_nonneg _).lt_of_ne fun hz => by
    rw [← hz, mul_zero] at hj
    exact lt_irrefl _ hj
  have hn' (k l : X) : 0 ≤ ker a (levels hb l) (levels ha k) * Complex.normSq (Uᴴ l k) :=
    mul_nonneg (ker_nonneg a (level_nonneg hb l) (level_nonneg ha k)) (Complex.normSq_nonneg _)
  apply (sum_pos_iff_of_nonneg (fun k _ => sum_nonneg fun l _ => hn' k l)).mpr
  refine ⟨i, mem_univ _, (sum_pos_iff_of_nonneg (fun l _ => hn' i l)).mpr
    ⟨j, mem_univ _, ?_⟩⟩
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.normSq_conj]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hy _) (Real.rpow_pos_of_pos hx _)) hn

variable [Fintype I]

theorem quantum_decoder (x : X) (hr : ∀ i, (ρ i).PosSemidef) (hv : TP V)
    {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (he : quantumArray a ρ = quantumArray a (outputs V ρ)) :
    ∃ R : E ⊕ Y → Matrix X Y ℂ, TP R ∧ ∀ i, push R (push V (ρ i)) = ρ i := by
  obtain ⟨D, hl, hp, hd⟩ := align_gram _ _ (block_gram hr hv ha he)
  exact ⟨complete x D, complete_tp x hd, exact_decoder x hr hv hl hp⟩

omit [Fintype I] in
theorem quantum_converse {D : Type} [Fintype D] {R : D → Matrix X Y ℂ}
    (hr : ∀ i, (ρ i).PosSemidef) (hv : TP V) (ht : TP R)
    (he : ∀ i, push R (push V (ρ i)) = ρ i) {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    quantumArray a ρ = quantumArray a (outputs V ρ) := by
  ext i j
  have h := quantum_dpi (push_psd V (hr i)) (push_psd V (hr j)) ht ha
  rw [he, he] at h
  exact le_antisymm (quantum_dpi (hr i) (hr j) hv ha) h

theorem quantum_permanent [DecidableEq I] (hr : ∀ i, (ρ i).PosSemidef) (hv : TP V)
    {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    (quantumArray a ρ).permanent ≤ (quantumArray a (outputs V ρ)).permanent :=
  permanent_mono (fun i j => qOverlap_nonneg (hr i) (hr j) a)
    (fun i j => quantum_dpi (hr i) (hr j) hv ha)

theorem quantum_exact {J : Type} [Fintype J] [DecidableEq J] (s : J → I) (hs : Function.Surjective s)
    (x : X) (hr : ∀ i, (ρ i).PosSemidef) (hd : ∀ i, (ρ i).trace = 1) (hv : TP V)
    {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    ((quantumArray a ρ).submatrix s s).permanent =
      ((quantumArray a (outputs V ρ)).submatrix s s).permanent ↔
      ∃ R : E ⊕ Y → Matrix X Y ℂ, TP R ∧ ∀ i, push R (push V (ρ i)) = ρ i := by
  constructor
  · intro he
    have d (i : I) : qOverlap a (ρ i) (ρ i) = 1 := by
      rw [qOverlap_self (hr i), hd, Complex.one_re]
    have d' (i : I) : qOverlap a (push V (ρ i)) (push V (ρ i)) = 1 := by
      rw [qOverlap_self (push_psd V (hr i)), push_trace hv, hd, Complex.one_re]
    exact quantum_decoder x hr hv ha (repeated_rigid s hs
      (fun i j => qOverlap_nonneg (hr i) (hr j) a)
      (fun i j => quantum_dpi (hr i) (hr j) hv ha) d d'
      (fun i j => qOverlap_reverse ha (push_psd V (hr i)) (push_psd V (hr j))) he.symm).symm
  · rintro ⟨R, ht, he⟩
    rw [quantum_converse hr hv ht he ha]

end QuantumImmanantPetz
