module

public import QuantumImmanantPetz.PolynomialRows

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Weighted arithmetic rows for arbitrary real coefficient vectors
on every finite permutation action. -/

open Filter Topology

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    {H : Subgroup (Perm I)} {c : H → ℝ} {a b : ℝ}

def retained (X : Type) [Fintype X] (l : ℕ) : ℝ := 1-(1-cubeScale X^2)^l

omit [DecidableEq X] in
theorem retained_nonneg [Nonempty X] (l : ℕ) : 0 ≤ retained X l := by
  have h := scale_range (X := X)
  exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr h.2) (sub_le_self _ h.1.le))

omit [DecidableEq X] in
theorem retained_limit [Nonempty X] : Tendsto (retained X) atTop (𝓝 1) := by
  have h := scale_range (X := X)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr h.2) (sub_lt_self 1 h.1)
  unfold retained
  simpa only [sub_zero] using ht.const_sub 1

omit [DecidableEq X] in
theorem limit_signs [Nonempty X] (M : Matrix I I ℝ) (hm : ∀ i, M i i = 1)
    (h : ∀ l, 1 ≤ l → localSigns a c (unitDiagonal (retained X l • M))) :
    localSigns a c M := by
  let f := fun r : ℝ => unitDiagonal (r • M)
  have hf : Continuous f := by
    apply continuous_matrix
    intro i j
    by_cases e : i = j
    · simpa only [f,unitDiagonal,Matrix.of_apply,ite_eq_left e] using
        (continuous_const : Continuous (fun _ : ℝ => (1:ℝ)))
    · simp only [f,unitDiagonal,Matrix.of_apply,ite_eq_right e,Matrix.smul_apply,smul_eq_mul]
      exact continuous_id.mul continuous_const
  have he : f 1 = M := by
    ext i j
    by_cases e : i = j
    · subst j; simp [f,unitDiagonal,hm]
    · simp [f,unitDiagonal,e]
  rw [sign_rows]
  intro i j hij
  have ht := ((row_continuous a c i j).comp hf).continuousAt.tendsto.comp (retained_limit (X := X))
  rw [← he]
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop 1] with l hl
  exact (sign_rows _ _ _).mp (h l hl) i j hij

omit [Fintype I] [DecidableEq I] in
theorem encode_states {ρ : I → Matrix X X ℂ}
    (hp : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1) :
    ∃ x ∈ rowCube (I × X × X × Bool), ∀ l i,
      cubeBlocks l x i = (retained X l : ℂ) • ρ i := by
  have h (i : I) : hs (root (ρ i)) = 1 := by
    rw [hs,root_star (hp i),root_sq (hp i),ht,Complex.one_re]
  obtain ⟨x,hx,e⟩ := encode_cube (W := fun i => root (ρ i)) h
  refine ⟨x,hx,fun l i => ?_⟩
  rw [cubeBlocks,e]
  exact geo_root (hp i) (ht i) l

def overlapRows (a : ℝ) (c : H → ℝ) (b : ℝ) :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (l : ℕ), 1 ≤ l →
    arithmeticTest a c b (overlapAllowance X a) (fun m (x : I × X × X × Bool → ℝ) =>
      approxB a m (cubeBlocks l x))

def fidelityRows (c : H → ℝ) (b : ℝ) :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (l : ℕ), 1 ≤ l →
    arithmeticTest (1/2) c b (fidelityAllowance X) (fun m (x : I × X × X × Bool → ℝ) =>
      approxF m (cubeBlocks l x))

theorem quantum_arithmetic (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : ∑ g, |c g| ≤ b) :
    quantumDecreasing a c ↔ overlapRows a c b := by
  rw [quantum_derivative_iff ha]
  constructor
  · intro h Y _ _ _ l _
    apply (approximation_B_rows ha hb (cubeBlocks_continuous l) (cubeBlocks_control l)).mpr
    intro x hx
    have h₁ (i : I) := (cubeBlocks_control l x hx i).1
    have h₂ (i : I) := (cubeBlocks_control l x hx i).2
    rw [← completed_overlaps ha h₁ h₂]
    exact h _ _ (completed_psd h₁ h₂) (completed_trace h₁)
  · intro h Y _ _ ρ hp ht
    cases isEmpty_or_nonempty Y with
    | inl hY =>
      apply (sign_rows _ _ _).mpr
      intro i _ _
      have e := ht i
      simp [Matrix.trace] at e
    | inr hY =>
      obtain ⟨x,hx,he⟩ := encode_states hp ht
      have hm (i : I) : quantumArray a ρ i i = 1 := by
        change qOverlap a (ρ i) (ρ i) = 1
        rw [qOverlap_self (hp i),ht,Complex.one_re]
      apply limit_signs (X := Y) _ hm
      intro l hl
      have h₁ := (approximation_B_rows ha hb (cubeBlocks_continuous l)
        (cubeBlocks_control l)).mp (h Y l hl) x hx
      have e : quantumArray a (cubeBlocks l x) = retained Y l • quantumArray a ρ := by
        apply Matrix.ext
        intro i j
        rw [quantumArray,Matrix.of_apply,he,he,qOverlap_scale (hp i) (hp j) (retained_nonneg l)]
        rfl
      rwa [e] at h₁

theorem fidelity_arithmetic (hb : ∑ g, |c g| ≤ b) :
    fidelityDecreasing c ↔ fidelityRows c b := by
  rw [fidelity_derivative_iff]
  constructor
  · intro h Y _ _ _ l _
    apply (approximation_F_rows hb (cubeBlocks_continuous l) (cubeBlocks_control l)).mpr
    intro x hx
    have h₁ (i : I) := (cubeBlocks_control l x hx i).1
    have h₂ (i : I) := (cubeBlocks_control l x hx i).2
    rw [← completed_fidelities h₁ h₂]
    exact h _ _ (completed_psd h₁ h₂) (completed_trace h₁)
  · intro h Y _ _ ρ hp ht
    cases isEmpty_or_nonempty Y with
    | inl hY =>
      apply (sign_rows _ _ _).mpr
      intro i _ _
      have e := ht i
      simp [Matrix.trace] at e
    | inr hY =>
      obtain ⟨x,hx,he⟩ := encode_states hp ht
      have hm (i : I) : fidelityArray ρ i i = 1 := by
        change fidelity (ρ i) (ρ i) = 1
        rw [fidelity_self (hp i),ht,Complex.one_re]
      apply limit_signs (X := Y) _ hm
      intro l hl
      have h₁ := (approximation_F_rows hb (cubeBlocks_continuous l)
        (cubeBlocks_control l)).mp (h Y l hl) x hx
      have e : fidelityArray (cubeBlocks l x) = retained Y l • fidelityArray ρ := by
        apply Matrix.ext
        intro i j
        rw [fidelityArray,Matrix.of_apply,he,he,fidelity_scale (hp i) (hp j) (retained_nonneg l)]
        rfl
      rwa [e] at h₁

end QuantumImmanantPetz
