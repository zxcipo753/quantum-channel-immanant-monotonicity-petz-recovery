module

public import QuantumImmanantPetz.ArithmeticCriterion
public import QuantumImmanantPetz.Alphabet

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! For the classical test the variable matrices have only diagonal
entries. The alphabet reduction permits a single matrix size. -/

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    {H : Subgroup (Perm I)} {c : H → ℝ} {a b : ℝ}

def insertDiagonal (x : I × X × Bool → ℝ) : I × X × X × Bool → ℝ :=
  fun p => if p.2.1 = p.2.2.1 then x (p.1,p.2.1,p.2.2.2) else 0

omit [DecidableEq I] [Fintype I] [Fintype X] in
theorem insertDiagonal_continuous : Continuous (insertDiagonal (I := I) (X := X)) := by
  apply continuous_pi
  rintro ⟨i,j,k,b⟩
  by_cases e : j = k
  · simp only [insertDiagonal,ite_eq_left e]
    exact continuous_apply _
  · simp only [insertDiagonal,ite_eq_right e,continuous_const]

omit [DecidableEq I] [Fintype I] [Fintype X] in
theorem insertDiagonal_mem {x : I × X × Bool → ℝ} (hx : x ∈ rowCube _) :
    insertDiagonal x ∈ rowCube _ := by
  have h (p : I × X × X × Bool) : insertDiagonal x p ∈ Set.Icc (-1:ℝ) 1 := by
    rw [insertDiagonal]
    split
    · exact ⟨hx.1 _,hx.2 _⟩
    · norm_num
  exact ⟨fun p => (h p).1,fun p => (h p).2⟩

omit [Fintype I] [DecidableEq I] in
theorem diagonal_geo (x : I × X × Bool → ℝ) (l : ℕ) (i : I) :
    (cubeBlocks l (insertDiagonal x) i).IsDiag := by
  let W := cubeFactor (insertDiagonal x) i
  have hd : W.IsDiag := by
    intro j k h
    simp [W,cubeFactor,insertDiagonal,h]
  have he : (W*Wᴴ).IsDiag := by
    rw [← hd.diagonal_diag,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    exact Matrix.isDiag_diagonal _
  exact he.smul _

omit [Fintype I] [DecidableEq I] in
theorem as_classical {ρ : I → Matrix X X ℂ}
    (hp : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1)
    (hd : ∀ i, (ρ i).IsDiag) :
    ∃ P : Matrix I X ℝ, Stoch P ∧ (fun i => diagonalState (P i)) = ρ := by
  let P := Matrix.of fun i j => (ρ i j j).re
  have he (i : I) : diagonalState (P i) = ρ i := by
    have h (j : X) : (P i j : ℂ) = ρ i j j :=
      Complex.ext rfl (Complex.nonneg_iff.mp (hp i).diag_nonneg).2
    exact (congrArg Matrix.diagonal (funext h)).trans (hd i).diagonal_diag
  refine ⟨P,fun i => ⟨fun _ => (Complex.nonneg_iff.mp (hp i).diag_nonneg).1,?_⟩,funext he⟩
  have e := congrArg Complex.re (ht i)
  rw [Matrix.trace,Complex.re_sum,Complex.one_re] at e
  exact e

omit [Fintype I] [DecidableEq I] in
theorem encode_classical {P : Matrix I X ℝ} (hp : Stoch P) :
    ∃ y ∈ rowCube (I × X × Bool), ∀ l i,
      cubeBlocks l (insertDiagonal y) i = (retained X l : ℂ) • diagonalState (P i) := by
  let ρ := fun i => diagonalState (P i)
  have h₁ (i : I) := diagonal_psd (hp i)
  have h₂ (i : I) := diagonal_trace (hp i)
  have hw (i : I) : hs (root (ρ i)) = 1 := by
    rw [hs,root_star (h₁ i),root_sq (h₁ i),h₂,Complex.one_re]
  obtain ⟨x,hx,he⟩ := encode_cube (W := fun i => root (ρ i)) hw
  let y := fun p : I × X × Bool => x (p.1,p.2.1,p.2.1,p.2.2)
  have hr (i : I) : (root (ρ i)).IsDiag := by
    rw [root,show Real.sqrt = fun t : ℝ => t^(1/2:ℝ) from funext Real.sqrt_eq_rpow]
    rw [show ρ i = diagonalState (P i) from rfl,diagonal_power (hp i)]
    exact Matrix.isDiag_diagonal _
  have e (i : I) : cubeFactor (insertDiagonal y) i = (cubeScale X : ℂ) • root (ρ i) := by
    apply Matrix.ext
    intro j k
    by_cases h : j = k
    · rw [← he i]
      simp [cubeFactor,insertDiagonal,y,h]
    · simp [cubeFactor,insertDiagonal,h,(hr i) h]
  refine ⟨y,⟨fun _ => hx.1 _,fun _ => hx.2 _⟩,fun l i => ?_⟩
  rw [cubeBlocks,e]
  exact geo_root (h₁ i) (h₂ i) l

def classicalRows (a : ℝ) (c : H → ℝ) (b : ℝ) :=
  let Y := Fin (alphabetSize I a)
  ∀ l : ℕ, 1 ≤ l → arithmeticTest a c b (overlapAllowance Y a)
    (fun m (x : I × Y × Bool → ℝ) => approxB a m (cubeBlocks l (insertDiagonal x)))

theorem classical_arithmetic [Nonempty I] (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : ∑ g, |c g| ≤ b) :
    classicalDecreasing a c ↔ classicalRows a c b := by
  let Y := Fin (alphabetSize I a)
  have hy : 0 < alphabetSize I a := by
    have hi : 0 < Fintype.card I := Fintype.card_pos
    unfold alphabetSize
    split
    · exact Nat.choose_pos (by omega)
    · positivity
  let _ : Nonempty Y := ⟨⟨0,hy⟩⟩
  let A := fun l (x : I × Y × Bool → ℝ) => cubeBlocks l (insertDiagonal x)
  have hc (l : ℕ) (i : I) : Continuous fun x => A l x i :=
    (cubeBlocks_continuous l i).comp insertDiagonal_continuous
  have ht (l : ℕ) (x : I × Y × Bool → ℝ) (hx : x ∈ rowCube _) (i : I) :
      (A l x i).PosSemidef ∧ (A l x i).trace.re ≤ 1 :=
    cubeBlocks_control _ _ (insertDiagonal_mem hx) _
  constructor
  · intro h l _
    apply (approximation_B_rows ha hb (hc l) (ht l)).mpr
    intro x hx
    have h₁ (i : I) := (ht l x hx i).1
    have h₂ (i : I) := (ht l x hx i).2
    have hd (i : I) : (completedBlocks (A l x) i).IsDiag :=
      (diagonal_geo x l i).fromBlocks ((Matrix.isDiag_diagonal _).smul _)
    obtain ⟨P,hp,he⟩ := as_classical (completed_psd h₁ h₂) (completed_trace h₁) hd
    rw [← completed_overlaps ha h₁ h₂,← he,diagonal_array hp]
    exact (classical_derivative_iff ha c).mp h _ P hp
  · intro h
    apply (finite_alphabet_test ha c).mpr
    intro P hp
    obtain ⟨x,hx,he⟩ := encode_classical hp
    apply limit_signs (X := Y) (overlaps a P) (fun i => overlap_self a (hp i))
    intro l hl
    have h₁ := (approximation_B_rows ha hb (hc l) (ht l)).mp (h l hl) x hx
    have e : quantumArray a (A l x) = retained Y l • overlaps a P := by
      apply Matrix.ext
      intro i j
      unfold A
      rw [quantumArray,Matrix.of_apply,he,he,
        qOverlap_scale (diagonal_psd (hp i)) (diagonal_psd (hp j)) (retained_nonneg l),
        diagonal_overlap (hp i) (hp j)]
      rfl
    rwa [e] at h₁

end QuantumImmanantPetz
