module

public import QuantumImmanantPetz.Main

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz.Audit

open Finset Equiv
open scoped Classical Matrix ComplexOrder

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

theorem spec_gate_petz_data_processing :
    SpecGate.petz_data_processing =
    (∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (A B : Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ),
    A.PosSemidef → B.PosSemidef → (∑ e, (V e)ᴴ * V e) = 1 → a ∈ Set.Ioo (0:ℝ) 1 →
    let Φ := fun Z : Matrix X X ℂ => ∑ e, V e * Z * (V e)ᴴ
    (cfc (fun u : ℝ => u ^ a) (A) * cfc (fun v : ℝ => v ^ (1-a)) (B)).trace.re ≤
      (cfc (fun u : ℝ => u ^ a) (Φ A) * cfc (fun v : ℝ => v ^ (1-a)) (Φ B)).trace.re) :=
  rfl

theorem spec_gate_petz_root_transfer :
    SpecGate.petz_root_transfer =
    (∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (A B : Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ),
    A.PosSemidef → B.PosSemidef → (∑ e, (V e)ᴴ * V e) = 1 → a ∈ Set.Ioo (0:ℝ) 1 →
    let Φ := fun Z : Matrix X X ℂ => ∑ e, V e * Z * (V e)ᴴ
    (cfc (fun u : ℝ => u ^ a) (A) * cfc (fun v : ℝ => v ^ (1-a)) (B)).trace.re =
      (cfc (fun u : ℝ => u ^ a) (Φ A) * cfc (fun v : ℝ => v ^ (1-a)) (Φ B)).trace.re →
    cfc Real.sqrt (Φ A) * cfc Real.sqrt (Φ B) = Φ (cfc Real.sqrt A * cfc Real.sqrt B)) :=
  rfl

theorem spec_gate_overlap_permanent_monotone :
    SpecGate.overlap_permanent_monotone =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ), a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, (ρ i).PosSemidef) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    B.permanent ≤ C.permanent) :=
  rfl

theorem spec_gate_exact_repeated_permanent :
    SpecGate.exact_repeated_permanent =
    (∀ (I X Y E : Type) [Fintype I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] (J : Type) [Fintype J] [DecidableEq J]
    (s : J → I) (_x : X) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ),
    Function.Surjective s → a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    ((B.submatrix s s).permanent = (C.submatrix s s).permanent ↔
    ∃ R : E ⊕ Y → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧
    ∀ i, (∑ e, R e * σ i * (R e)ᴴ) = ρ i)) :=
  rfl

theorem spec_gate_mixture_petz_at_equality :
    SpecGate.mixture_petz_at_equality =
    (∀ (I X Y E : Type) [Fintype I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (p : I → ℝ) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 → (∀ i, (ρ i).PosSemidef) → (∀ i, 0 < p i) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let τ := ∑ i, (p i : ℂ) • ρ i
    let S := ∑ e, V e * τ * (V e)ᴴ
    let L := cfc (fun u : ℝ => (Real.sqrt u)⁻¹) S
    B = C → ∀ i, cfc Real.sqrt τ * (∑ e, (V e)ᴴ * (L * σ i * L) * V e) * cfc Real.sqrt τ = ρ i) :=
  rfl

theorem spec_gate_classical_sqrt_recovery :
    SpecGate.classical_sqrt_recovery =
    (∀ (I X Y : Type) [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] [Nonempty I]
    (P : Matrix I X ℝ) (T : Matrix X Y ℝ) (a : ℝ), 0 < a → a < 1 → 
    (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
    let B := Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a))
    let C := Matrix.of (fun i j => ∑ x, (P*T) i x ^ a * (P*T) j x ^ (1-a))
    ∃ R : Matrix Y X ℝ, (∀ i, (∀ x, 0 ≤ R i x) ∧ ∑ x, R i x = 1) ∧
      ∀ i, (∑ x, |P i x - (P*T*R) i x|) ≤
        2 * Real.sqrt ((Fintype.card I - 1 : ℕ) : ℝ) / Real.sqrt (min a (1-a)) * Real.sqrt (C.permanent - B.permanent)) :=
  rfl

theorem spec_gate_classical_sqrt_optimal :
    SpecGate.classical_sqrt_optimal =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (i j : I) (a g C : ℝ),
    i ≠ j → 0 < a → a < 1 → 1/2 < g → 0 ≤ C →
    ∃ (P : Matrix I (Fin 2) ℝ) (T : Matrix (Fin 2) Unit ℝ),
      (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) ∧ (∀ k x, 0 < P k x) ∧
      (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) ∧
      ∀ R : Matrix Unit (Fin 2) ℝ, (∀ i, (∀ x, 0 ≤ R i x) ∧ ∑ x, R i x = 1) →
        ∃ k, C * ((Matrix.of (fun i j => ∑ x, (P*T) i x ^ a * (P*T) j x ^ (1-a))).permanent -
          (Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a))).permanent)^g < (∑ x, |P k x - (P*T*R) k x|)) :=
  rfl

theorem spec_gate_fixed_graph_detection :
    SpecGate.fixed_graph_detection =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (G : I → I → Prop)
    (S : Finset I) (a : ℝ), a ∈ Set.Ioo (0:ℝ) 1 → (∀ i j, G i j → G j i) →
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Nonempty X]
      [Fintype Y] [DecidableEq Y] [Fintype E] (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    (∀ i j, i ≠ j → (0 < B i j ↔ G i j)) →
    (∑ g : H, ∏ i, B i (g.val i)) = (∑ g : H, ∏ i, C i (g.val i)) →
    ∃ (d : ℕ) (R : Fin d → Matrix X Y ℂ), (∑ e, (R e)ᴴ * R e) = 1 ∧
      ∀ i ∈ S, (∑ e, R e * σ i * (R e)ᴴ) = ρ i) ↔
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (∃ g : H, g.val i = j ∧ ∀ k, k ≠ g.val k →
        ¬((k = i ∧ g.val k = j) ∨ (k = j ∧ g.val k = i)) → G k (g.val k)))) :=
  rfl

theorem spec_gate_unrestricted_coverage :
    SpecGate.unrestricted_coverage =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)),
    (∀ i j : I, i ≠ j → (∃ g : H, g.val i = j ∧ ∀ k, k ≠ g.val k →
        ¬((k = i ∧ g.val k = j) ∨ (k = j ∧ g.val k = i)) → False)) ↔ H = ⊤) :=
  rfl

theorem spec_gate_symmetric_immanant_real :
    SpecGate.symmetric_immanant_real =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (A : Matrix I I ℝ),
    (∀ i j, A i j = A j i) →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let F := fun A : Matrix I I ℝ => ∑ g : H, χ g * ((∏ i, A i (g.val i) : ℝ) : ℂ)
    (F A).im = 0) :=
  rfl

theorem spec_gate_immanant_increase_iff :
    SpecGate.immanant_increase_iff =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (a : ℝ), a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ W : Submodule ℂ (D → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let F := fun A : Matrix I I ℝ => ∑ g : H, χ g * ((∏ i, A i (g.val i) : ℝ) : ℂ)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    (F B).im = 0 ∧ (F C).im = 0 ∧ (F B).re ≤ (F C).re) ↔ ∀ g : H, U g = 1)) :=
  rfl

theorem spec_gate_quantum_residual :
    SpecGate.quantum_residual =
    (∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (A B : Matrix X X ℂ) (V : E → Matrix Y X ℂ) (U : Matrix Y Y ℂ) (a : ℝ),
    A.PosSemidef → B.PosSemidef → A.trace = 1 → B.trace = 1 → (∑ e, (V e)ᴴ * V e) = 1 →
    ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) → a ∈ Set.Ioo (0:ℝ) 1 →
    let Φ := fun Z : Matrix X X ℂ => ∑ e, V e * Z * (V e)ᴴ
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    let c := Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2)
    |((cfc Real.sqrt (Φ A) * cfc Real.sqrt (Φ B) - Φ (cfc Real.sqrt A * cfc Real.sqrt B)) * U).trace.re| ≤
      c * Real.sqrt ((cfc (fun u : ℝ => u ^ a) (Φ A) * cfc (fun v : ℝ => v ^ (1-a)) (Φ B)).trace.re - (cfc (fun u : ℝ => u ^ a) (A) * cfc (fun v : ℝ => v ^ (1-a)) (B)).trace.re)) :=
  rfl

theorem spec_gate_simultaneous_weighted :
    SpecGate.simultaneous_weighted =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (_j : I × Y) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ) (p : I → ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, 0 < p i) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    let c := Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2)
    let d := fun Z : Matrix X X ℂ => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    ∃ R : (Unit ⊕ Y) × (E ⊕ (I × Y)) → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧
      ∑ i, p i * d ((∑ e, R e * σ i * (R e)ᴴ) - ρ i)^2 ≤
      4 * c * ∑ i, ∑ k ∈ univ.erase i, Real.sqrt (p i * p k) *
        Real.sqrt (min (C i k - B i k) (C k i - B k i))) :=
  rfl

theorem spec_gate_balanced_port_probability :
    SpecGate.balanced_port_probability =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (u : I → ℂ) (M : Matrix I I ℂ),
    (∀ i, Complex.normSq (u i) = 1 / Fintype.card I) →
    (∑ g : Perm I, ∑ h : Perm I, ∏ j, star (u (g j)) * u (h j) * M (g j) (h j)) /
      ((Fintype.card I).factorial : ℂ) = M.permanent / (Fintype.card I : ℂ)^Fintype.card I) :=
  rfl

theorem spec_gate_triad_phase_criterion :
    SpecGate.triad_phase_criterion =
    (∀ (u v w : ℂ), Complex.normSq u = 1 → Complex.normSq v = 1 → Complex.normSq w = 1 →
    ((∀ x y z X Y Z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x ≤ X → y ≤ Y → z ≤ Z →
      X ≤ 1/8 → Y ≤ 1/8 → Z ≤ 1/8 →
      (!![1,x*u,star (z*w); star (x*u),1,y*v; z*w,star (y*v),1]).permanent.re ≤ (!![1,X*u,star (Z*w); star (X*u),1,Y*v; Z*w,star (Y*v),1]).permanent.re) ↔
    0 ≤ (u*v*w).re)) :=
  rfl

theorem spec_gate_path_control :
    SpecGate.path_control =
    ((!![(2:ℝ),1/8,(1/1024); 1/8,2,1/8; (1/1024),1/8,2]).det - (!![(2:ℝ),1/8,0; 1/8,2,1/8; 0,1/8,2]).det = 15/524288 ∧
    (!![(2:ℝ),1/8,(1/1024); 1/8,2,1/8; (1/1024),1/8,2]).det⁻¹ < (!![(2:ℝ),1/8,0; 1/8,2,1/8; 0,1/8,2]).det⁻¹ ∧
    (!![(1:ℝ),1/8,(-1/1024); 1/8,1,1/8; (-1/1024),1/8,1]).permanent <
      (!![(1:ℝ),1/8,0; 1/8,1,1/8; 0,1/8,1]).permanent) :=
  rfl

theorem spec_gate_simultaneous_eighth :
    SpecGate.simultaneous_eighth =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (_j : I × Y) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → a ∈ Set.Ioo (0:ℝ) 1 → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    let c := Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2)
    let d := fun Z : Matrix X X ℂ => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    ∃ R : (Unit ⊕ Y) × (E ⊕ (I × Y)) → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧ ∀ i,
      d ((∑ e, R e * σ i * (R e)ᴴ) - ρ i) ≤ 2 * Real.sqrt (2*c) * ((Fintype.card I).choose 2 : ℝ) ^ (3/8:ℝ) *
        (C.permanent - B.permanent) ^ (1/8:ℝ)) :=
  rfl

theorem spec_gate_directed_immanant_real :
    SpecGate.directed_immanant_real =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (a : ℝ) (c : H → ℂ),
    a ∈ Set.Ioo (0:ℝ) 1 → a ≠ 1/2 →
    ((∀ (X : Type) [Fintype X] [DecidableEq X] (ρ : I → Matrix X X ℂ),
      (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ g : H, c g * ((∏ i, (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)) i (g.val i) : ℝ) : ℂ)).im = 0) ↔ ∀ g, (c g).im = 0)) :=
  rfl

theorem spec_gate_abelian_orbit_test :
    SpecGate.abelian_orbit_test =
    (∀ (I O : Type) [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (H : Subgroup (Perm I)) (l : I → O) (c : H → ℂ), (∀ g h : H, g*h = h*g) →
    (∀ i j, l i = l j ↔ ∃ g : H, g.val i = j) → (∀ k, (univ.filter (fun i => l i = k)).card ≤ 3) →
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
      (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
      let a := (1/2:ℝ)
      let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
      (∑ g : H, c g * ((∏ i, (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)) i (g.val i) : ℝ) : ℂ)).re ≤
      (∑ g : H, c g * ((∏ i, (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)) i (g.val i) : ℝ) : ℂ)).re) ↔ ∀ x y : O → ℝ, (∀ k, x k = 0 ∨ x k = 1) → (∀ k, y k = 0 ∨ y k = 1) →
      (∀ k, x k ≤ y k) → (∑ g : H, (c g).re * ∏ k ∈ univ.filter (fun k => ∃ i, l i = k ∧ g.val i ≠ i), y k) ≤
      (∑ g : H, (c g).re * ∏ k ∈ univ.filter (fun k => ∃ i, l i = k ∧ g.val i ≠ i), x k))) :=
  rfl

theorem spec_gate_normal_degree_test :
    SpecGate.normal_degree_test =
    (∀ (G D : Type) [Group G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]
    (U : G →* unitary (Matrix D D ℂ)), (∀ W : Submodule ℂ (D → ℂ), (∀ g : G, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) → (¬∀ g, U g = 1) →
    ((∀ g, g ≠ 1 → ((U g).val.trace / (Fintype.card D : ℂ)).re ≤ 0) ↔
    ∃ N : Subgroup G, N.Normal ∧ (∃ g ∈ N, U g ≠ 1) ∧ (Fintype.card G : ℝ) * ((Fintype.card N : ℝ)-1) =
      (Fintype.card N : ℝ) * ((if ∀ k, ((U k).val.trace / (Fintype.card D : ℂ)).im = 0 then (1:ℝ) else 2) * (Fintype.card D : ℝ)^2))) :=
  rfl

theorem spec_gate_normal_character_formula :
    SpecGate.normal_character_formula =
    (∀ (G D : Type) [Group G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]
    (U : G →* unitary (Matrix D D ℂ)), (∀ W : Submodule ℂ (D → ℂ), (∀ g : G, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) → ∀ N : Subgroup G, N.Normal →
    (∃ g ∈ N, U g ≠ 1) → (Fintype.card G : ℝ) * ((Fintype.card N : ℝ)-1) =
      (Fintype.card N : ℝ) * ((if ∀ k, ((U k).val.trace / (Fintype.card D : ℂ)).im = 0 then (1:ℝ) else 2) * (Fintype.card D : ℝ)^2) → ∀ g,
    ((U g).val.trace / (Fintype.card D : ℂ)).re = if g = 1 then 1 else if g ∈ N then -1 / ((Fintype.card N : ℝ)-1) else 0) :=
  rfl

theorem spec_gate_four_state_obstruction :
    SpecGate.four_state_obstruction =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (a g C : ℝ), 4 ≤ Fintype.card I → a ∈ Set.Ioo (0:ℝ) 1 →
    1/8 < g → 0 ≤ C →
    ∃ (ρ : I → Matrix (Fin 4) (Fin 4) ℂ) (V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ),
      (∀ i, (ρ i).PosSemidef) ∧ (∀ i, (ρ i).trace = 1) ∧ (∑ e, (V e)ᴴ * V e) = 1 ∧
      ∀ (F : Type) [Fintype F] (R : F → Matrix (Fin 4) (Fin 3) ℂ), (∑ e, (R e)ᴴ * R e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let d := fun Z : Matrix (Fin 4) (Fin 4) ℂ => sSup {r : ℝ | ∃ U : Matrix (Fin 4) (Fin 4) ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    ∃ i, C * ((Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)).permanent -
      (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)).permanent)^g < d ((∑ e, R e * σ i * (R e)ᴴ) - ρ i)) :=
  rfl

theorem spec_gate_three_state_obstruction :
    SpecGate.three_state_obstruction =
    (∀ (a g C : ℝ), a ∈ Set.Ioo (0:ℝ) 1 →
    1/5 < g → 0 ≤ C →
    ∃ (ρ : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ),
      (∀ i, (ρ i).PosSemidef) ∧ (∀ i, (ρ i).trace = 1) ∧ (∑ e, (V e)ᴴ * V e) = 1 ∧
      ∀ (F : Type) [Fintype F] (R : F → Matrix (Fin 4) (Fin 3) ℂ), (∑ e, (R e)ᴴ * R e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let d := fun Z : Matrix (Fin 4) (Fin 4) ℂ => sSup {r : ℝ | ∃ U : Matrix (Fin 4) (Fin 4) ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    ∃ i, C * ((Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)).permanent -
      (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)).permanent)^g < d ((∑ e, R e * σ i * (R e)ᴴ) - ρ i)) :=
  rfl

theorem spec_gate_two_state_obstruction :
    SpecGate.two_state_obstruction =
    (∀ (a g C : ℝ), a ∈ Set.Ioo (0:ℝ) 1 →
    1/4 < g → 0 ≤ C →
    ∃ (ρ : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) (V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ),
      (∀ i, (ρ i).PosSemidef) ∧ (∀ i, (ρ i).trace = 1) ∧ (∑ e, (V e)ᴴ * V e) = 1 ∧
      ∀ (F : Type) [Fintype F] (R : F → Matrix (Fin 4) (Fin 3) ℂ), (∑ e, (R e)ᴴ * R e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let d := fun Z : Matrix (Fin 4) (Fin 4) ℂ => sSup {r : ℝ | ∃ U : Matrix (Fin 4) (Fin 4) ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    ∃ i, C * ((Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)).permanent -
      (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)).permanent)^g < d ((∑ e, R e * σ i * (R e)ᴴ) - ρ i)) :=
  rfl

theorem spec_gate_three_mode_determinant :
    SpecGate.three_mode_determinant =
    (∀ (u v w : ℂ), Complex.normSq u = 1 → Complex.normSq v = 1 → Complex.normSq w = 1 →
    ((∀ a b c x y z X Y Z : ℝ, 0 < a → 0 < b → 0 < c → 0 ≤ x → 0 ≤ y → 0 ≤ z →
      x ≤ X → y ≤ Y → z ≤ Z →
      0 < (!![(a:ℂ),-x*u,-z*star w; -x*star u,(b:ℂ),-y*v; -z*w,-y*star v,(c:ℂ)]).det.re →
      0 < (!![(a:ℂ),-X*u,-Z*star w; -X*star u,(b:ℂ),-Y*v; -Z*w,-Y*star v,(c:ℂ)]).det.re →
      (!![(a:ℂ),-x*u,-z*star w; -x*star u,(b:ℂ),-y*v; -z*w,-y*star v,(c:ℂ)]).det.re⁻¹ ≤ (!![(a:ℂ),-X*u,-Z*star w; -X*star u,(b:ℂ),-Y*v; -Z*w,-Y*star v,(c:ℂ)]).det.re⁻¹) ↔
    0 ≤ (u*v*w).re)) :=
  rfl

theorem spec_gate_canonical_bunching_recovery :
    SpecGate.canonical_bunching_recovery =
    (∀ (I X Y E : Type) [Fintype I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (s : J → I) (_x : X) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (u : J → ℂ),
    Function.Surjective s → (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → 
    (∀ j, Complex.normSq (u j) = 1 / Fintype.card J) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let W := fun M : Matrix J J ℂ =>
      ((∑ g : Perm J, ∑ h : Perm J, ∏ j, star (u (g j)) * u (h j) * M (g j) (h j)) /
        ((Fintype.card J).factorial : ℂ)).re
    let A := Matrix.of (fun i j => ∑ k : X × X,
      star (cfc Real.sqrt (ρ (s i)) k.1 k.2) * cfc Real.sqrt (ρ (s j)) k.1 k.2)
    let B := Matrix.of (fun i j => ∑ k : Y × Y,
      star (cfc Real.sqrt (σ (s i)) k.1 k.2) * cfc Real.sqrt (σ (s j)) k.1 k.2)
    W A ≤ W B ∧ (W A = W B ↔ ∃ R : E ⊕ Y → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧
    ∀ i, (∑ e, R e * σ i * (R e)ᴴ) = ρ i)) :=
  rfl

theorem spec_gate_reciprocal_determinant_recovery :
    SpecGate.reciprocal_determinant_recovery =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ) (z v : I → ℝ),
    (∀ i, (ρ i).PosSemidef) → a ∈ Set.Ioo (0:ℝ) 1 → (∀ i, 0 < z i) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    ((∀ i, 0 < v i) ∧ ∀ i, (∑ j, (Matrix.diagonal z * C) i j * v j) < v i) →
    ((1 - Matrix.diagonal z * B).det⁻¹ = (1 - Matrix.diagonal z * C).det⁻¹ ↔
    ∃ R : E ⊕ Y → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧
    ∀ i, (∑ e, R e * σ i * (R e)ᴴ) = ρ i)) :=
  rfl

theorem spec_gate_finite_rotation_envelope :
    SpecGate.finite_rotation_envelope =
    (∀ (s : ℝ) (n : ℕ),
    let r := ∏ k ∈ range (n+1), (k+1/2:ℝ)^2 / ((k+1/2:ℝ)^2+s^2)
    0 < r ∧ r ≤ 1/(1+4*s^2) ∧ (r = 1 ↔ s = 0)) :=
  rfl

theorem spec_gate_dominated_reference_tail :
    SpecGate.dominated_reference_tail =
    (∀ (X : Type) [Fintype X] (p s : X → ℝ) (v w : ℝ), ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) →
    (∀ i, 0 ≤ s i) → 0 < v → 0 < w → (∀ i, w*p i ≤ s i) →
    v^2 * (∑ i, s i * (p i/(p i+v*s i))^2) ≤ ∑ i, p i^2 / s i ∧
    ∑ i, p i^2/s i ≤ 1/w) :=
  rfl

theorem spec_gate_marked_triangle_bound :
    SpecGate.marked_triangle_bound =
    (∀ a b c d e f A B C D E F : ℝ,
    0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e → 0 ≤ f →
    a ≤ A → b ≤ B → c ≤ C → d ≤ D → e ≤ E → f ≤ F →
    A*B ≤ 1 → C*D ≤ 1 → E*F ≤ 1 →
    let δ := (!![1,A,F;B,1,C;E,D,1]).permanent - (!![1,a,f;b,1,c;e,d,1]).permanent
    (A-a)*(B-b)*max (A*B) (E*F)*max (A*B) (C*D) ≤ δ^2) :=
  rfl

theorem spec_gate_ternary_character_antitone :
    SpecGate.ternary_character_antitone =
    (∀ x y z X Y Z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x ≤ X → y ≤ Y → z ≤ Z →
    X ≤ 1 → Y ≤ 1 → Z ≤ 1 →
    let f := fun x y z : ℝ => ∑ a : Fin 3, ∑ b : Fin 3, (if a = b then (2:ℝ) else -1) *
      (if a = 0 then 1 else x) * (if b = 0 then 1 else y) * (if a+b = 0 then 1 else z)
    f X Y Z ≤ f x y z) :=
  rfl

theorem spec_gate_localization_remainder :
    SpecGate.localization_remainder =
    (∀ t : ℝ, 0 < t → t ≤ 1 →
    let H : Matrix (Fin 2) (Fin 2) ℝ := !![2,1;1,4]
    let L : Matrix (Fin 2) (Fin 2) ℝ := !![1+2*t,t;t,2*t]
    let G := (H+L)*(H+L)-H*H
    0 < H.det ∧ 0 < L.det ∧
    L - t • H = Matrix.diagonal ![1,-2*t] ∧ H * L ≠ L * H ∧
    G 0 0 - ((L 0 0)^2 + 2*L 0 0 * H 0 0) = t^2 + 2*t ∧
    G ≠ L * L ∧ t * (L 0 0 + H 0 0)^2 ≤ 9 * G 0 0) :=
  rfl

theorem spec_gate_unique_minimal_normal :
    SpecGate.unique_minimal_normal =
    (∀ (G D : Type) [Group G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]
    (U : G →* unitary (Matrix D D ℂ)), (∀ W : Submodule ℂ (D → ℂ), (∀ g : G, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) → (¬∀ g, U g = 1) → (∀ g, g ≠ 1 → ((U g).val.trace / (Fintype.card D : ℂ)).re ≤ 0) →
    ∃ N : Subgroup G, N.Normal ∧ (∃ g ∈ N, g ≠ 1) ∧
      (∀ g, g ∈ N ↔ ((U g).val.trace / (Fintype.card D : ℂ)).re ≠ 0) ∧
      ∀ K : Subgroup G, K.Normal → (∃ k ∈ K, k ≠ 1) → N ≤ K) :=
  rfl

theorem spec_gate_exceptional_normal_characters :
    SpecGate.exceptional_normal_characters =
    (∀ (G D : Type) [Group G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]
    (U : G →* unitary (Matrix D D ℂ)), (∀ W : Submodule ℂ (D → ℂ), (∀ g : G, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) → ∀ N : Subgroup G, N.Normal →
    (∃ g ∈ N, U g ≠ 1) → (Fintype.card G : ℝ) * ((Fintype.card N : ℝ)-1) =
      (Fintype.card N : ℝ) * ((if ∀ k, ((U k).val.trace / (Fintype.card D : ℂ)).im = 0 then (1:ℝ) else 2) * (Fintype.card D : ℝ)^2) →
    ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (V : G →* unitary (Matrix J J ℂ)),
    (∀ W : Submodule ℂ (J → ℂ), (∀ g : G, ∀ v ∈ W, (V g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) → ((∃ g ∈ N, V g ≠ 1) ↔
      (∀ g, ((V g).val.trace / (Fintype.card J : ℂ)) = ((U g).val.trace / (Fintype.card D : ℂ))) ∨ (∀ g, ((V g).val.trace / (Fintype.card J : ℂ)) = star (((U g).val.trace / (Fintype.card D : ℂ)))))) :=
  rfl

theorem spec_gate_simultaneous_capped :
    SpecGate.simultaneous_capped =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (_j : I × Y) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a b : ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → a ∈ Set.Ioo (0:ℝ) 1 → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    let c := Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2)
    let d := fun Z : Matrix X X ℂ => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    0 ≤ b → (∀ i k, i ≠ k → C i k - B i k ≤ b) →
    let n := ((Fintype.card I).choose 2 : ℝ)
    let D := C.permanent - B.permanent
    let K := 2 * Real.sqrt (2*c)
    ∃ R : (Unit ⊕ Y) × (E ⊕ (I × Y)) → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧ ∀ i,
      d ((∑ e, R e * σ i * (R e)ᴴ) - ρ i) ≤ min 2 (min (K * Real.sqrt n * b ^ (1/4:ℝ)) (K * n ^ (3/8:ℝ) * D ^ (1/8:ℝ)))) :=
  rfl

theorem spec_gate_faithful_two_obstruction :
    SpecGate.faithful_two_obstruction =
    (∀ (a g C : ℝ), a ∈ Set.Ioo (0:ℝ) 1 →
    1/4 < g → 0 ≤ C →
    ∃ (ρ : (Fin 2) → Matrix (Fin 4) (Fin 4) ℂ) (V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ) (δ : ℝ),
    (∀ i, (ρ i).PosSemidef) ∧ (∀ i, (ρ i).trace = 1) ∧ (∑ e, (V e)ᴴ * V e) = 1 ∧ 0 < δ ∧
    ∀ t : ℝ, 0 < t → t < δ →
    let η := fun i => ((1-t:ℝ):ℂ) • ρ i + (t:ℂ) •
      (Matrix.diagonal (fun _ : Fin 4 => ((1/4:ℝ):ℂ)))
    let σ := fun i => ∑ e, V e * η i * (V e)ᴴ
    (∀ i, (η i).PosDef) ∧ (∀ i, (η i).trace = 1) ∧
    ∀ (F : Type) [Fintype F] (R : F → Matrix (Fin 4) (Fin 3) ℂ), (∑ e, (R e)ᴴ * R e) = 1 → ∃ i,
    let d := fun Z : Matrix (Fin 4) (Fin 4) ℂ => sSup {r : ℝ | ∃ U : Matrix (Fin 4) (Fin 4) ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    C * ((Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)).permanent -
      (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (η i) * cfc (fun v : ℝ => v ^ (1-a)) (η j)).trace.re)).permanent)^g < d ((∑ e, R e * σ i * (R e)ᴴ) - η i)) :=
  rfl

theorem spec_gate_faithful_three_obstruction :
    SpecGate.faithful_three_obstruction =
    (∀ (a g C : ℝ), a ∈ Set.Ioo (0:ℝ) 1 →
    1/5 < g → 0 ≤ C →
    ∃ (ρ : (Fin 3) → Matrix (Fin 4) (Fin 4) ℂ) (V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ) (δ : ℝ),
    (∀ i, (ρ i).PosSemidef) ∧ (∀ i, (ρ i).trace = 1) ∧ (∑ e, (V e)ᴴ * V e) = 1 ∧ 0 < δ ∧
    ∀ t : ℝ, 0 < t → t < δ →
    let η := fun i => ((1-t:ℝ):ℂ) • ρ i + (t:ℂ) •
      (Matrix.diagonal (fun _ : Fin 4 => ((1/4:ℝ):ℂ)))
    let σ := fun i => ∑ e, V e * η i * (V e)ᴴ
    (∀ i, (η i).PosDef) ∧ (∀ i, (η i).trace = 1) ∧
    ∀ (F : Type) [Fintype F] (R : F → Matrix (Fin 4) (Fin 3) ℂ), (∑ e, (R e)ᴴ * R e) = 1 → ∃ i,
    let d := fun Z : Matrix (Fin 4) (Fin 4) ℂ => sSup {r : ℝ | ∃ U : Matrix (Fin 4) (Fin 4) ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    C * ((Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)).permanent -
      (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (η i) * cfc (fun v : ℝ => v ^ (1-a)) (η j)).trace.re)).permanent)^g < d ((∑ e, R e * σ i * (R e)ᴴ) - η i)) :=
  rfl

theorem spec_gate_faithful_many_obstruction :
    SpecGate.faithful_many_obstruction =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (a g C : ℝ), 4 ≤ Fintype.card I → a ∈ Set.Ioo (0:ℝ) 1 →
    1/8 < g → 0 ≤ C →
    ∃ (ρ : I → Matrix (Fin 4) (Fin 4) ℂ) (V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ) (δ : ℝ),
    (∀ i, (ρ i).PosSemidef) ∧ (∀ i, (ρ i).trace = 1) ∧ (∑ e, (V e)ᴴ * V e) = 1 ∧ 0 < δ ∧
    ∀ t : ℝ, 0 < t → t < δ →
    let η := fun i => ((1-t:ℝ):ℂ) • ρ i + (t:ℂ) •
      (Matrix.diagonal (fun _ : Fin 4 => ((1/4:ℝ):ℂ)))
    let σ := fun i => ∑ e, V e * η i * (V e)ᴴ
    (∀ i, (η i).PosDef) ∧ (∀ i, (η i).trace = 1) ∧
    ∀ (F : Type) [Fintype F] (R : F → Matrix (Fin 4) (Fin 3) ℂ), (∑ e, (R e)ᴴ * R e) = 1 → ∃ i,
    let d := fun Z : Matrix (Fin 4) (Fin 4) ℂ => sSup {r : ℝ | ∃ U : Matrix (Fin 4) (Fin 4) ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    C * ((Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)).permanent -
      (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (η i) * cfc (fun v : ℝ => v ^ (1-a)) (η j)).trace.re)).permanent)^g < d ((∑ e, R e * σ i * (R e)ᴴ) - η i)) :=
  rfl

theorem spec_gate_ordered_gap_obstruction :
    SpecGate.ordered_gap_obstruction =
    (∀ a g C : ℝ, a ∈ Set.Ioo (0:ℝ) 1 → 1/4 < g → 0 ≤ C →
    ∃ (η : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) (b : ℝ),
      (∀ i, (η i).PosSemidef) ∧ (∀ i, (η i).trace = 1) ∧ 
      let V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ :=
        ![!![1,0,0,0; 0,0,0,0; 0,1,0,0],!![0,0,0,0; 0,0,1,0; 0,0,0,1]]
      let σ := fun i => ∑ e, V e * η i * (V e)ᴴ
      (∑ e, (V e)ᴴ * V e) = 1 ∧ 0 < b ∧
      (∀ i j, (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)) i j - (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (η i) * cfc (fun v : ℝ => v ^ (1-a)) (η j)).trace.re)) i j ≤ b) ∧
      ∀ (F : Type) [Fintype F] (R : F → Matrix (Fin 4) (Fin 3) ℂ), (∑ e, (R e)ᴴ * R e) = 1 → ∃ i,
      let d := fun Z : Matrix (Fin 4) (Fin 4) ℂ => sSup {r : ℝ | ∃ U : Matrix (Fin 4) (Fin 4) ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
      C * b^g < d ((∑ e, R e * σ i * (R e)ᴴ) - η i)) :=
  rfl

theorem spec_gate_root_fidelity_data_processing :
    SpecGate.root_fidelity_data_processing =
    (∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (A B : Matrix X X ℂ) (V : E → Matrix Y X ℂ),
    A.PosSemidef → B.PosSemidef → (∑ e, (V e)ᴴ * V e) = 1 →
    sSup {r : ℝ | ∃ U : Matrix X X ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (A) * cfc Real.sqrt (B)) * U).trace.re|} ≤
    sSup {r : ℝ | ∃ U : Matrix Y Y ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (∑ e, V e * A * (V e)ᴴ) * cfc Real.sqrt (∑ e, V e * B * (V e)ᴴ)) * U).trace.re|}) :=
  rfl

theorem spec_gate_root_fidelity_increase :
    SpecGate.root_fidelity_increase =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)),
    (∀ W : Submodule ℂ (D → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let F := fun A : Matrix I I ℝ => ∑ g : H, χ g * ((∏ i, A i (g.val i) : ℝ) : ℂ)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (ρ i) * cfc Real.sqrt (ρ j)) * U).trace.re|})
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix Y Y ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (σ i) * cfc Real.sqrt (σ j)) * U).trace.re|})
    (F B).im = 0 ∧ (F C).im = 0 ∧ (F B).re ≤ (F C).re) ↔ ∀ g : H, U g = 1)) :=
  rfl

theorem spec_gate_root_fidelity_corners :
    SpecGate.root_fidelity_corners =
    (∀ (I O : Type) [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (H : Subgroup (Perm I)) (l : I → O) (c : H → ℂ), (∀ g h : H, g*h = h*g) →
    (∀ i j, l i = l j ↔ ∃ g : H, g.val i = j) → (∀ k, (univ.filter (fun i => l i = k)).card ≤ 3) →
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
      (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
      let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
      (∑ g : H, c g * ((∏ i, (Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix Y Y ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (σ i) * cfc Real.sqrt (σ j)) * U).trace.re|})) i (g.val i) : ℝ) : ℂ)).re ≤
      (∑ g : H, c g * ((∏ i, (Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (ρ i) * cfc Real.sqrt (ρ j)) * U).trace.re|})) i (g.val i) : ℝ) : ℂ)).re) ↔ ∀ x y : O → ℝ, (∀ k, x k = 0 ∨ x k = 1) → (∀ k, y k = 0 ∨ y k = 1) →
      (∀ k, x k ≤ y k) → (∑ g : H, (c g).re * ∏ k ∈ univ.filter (fun k => ∃ i, l i = k ∧ g.val i ≠ i), y k) ≤
      (∑ g : H, (c g).re * ∏ k ∈ univ.filter (fun k => ∃ i, l i = k ∧ g.val i ≠ i), x k))) :=
  rfl

theorem spec_gate_classical_arrow_criterion :
    SpecGate.classical_arrow_criterion =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    let L := fun M : Matrix I I ℝ => ∑ g : H, c g * ∏ i, M i (g.val i)
    ((∀ (X Y : Type) [Fintype X] [Fintype Y] (P : Matrix I X ℝ) (T : Matrix X Y ℝ),
      (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
      L (Matrix.of fun i j => ∑ x, (P*T) i x ^ a * (P*T) j x ^ (1-a)) ≤ L (Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a)))) ↔
    ∀ (X : Type) [Fintype X] (P : Matrix I X ℝ), (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) →
    let B := Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a))
    let p := fun i j : I => ∑ g : H,
      if g.val i = j then c g * ∏ k ∈ univ.erase i, B k (g.val k) else 0
    ∀ i j, i ≠ j → if a = 1/2 then p i j + p j i ≤ 0 else p i j ≤ 0)) :=
  rfl

theorem spec_gate_quantum_arrow_criterion :
    SpecGate.quantum_arrow_criterion =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    let L := fun M : Matrix I I ℝ => ∑ g : H, c g * ∏ i, M i (g.val i)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    L (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)) ≤ L (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re))) ↔
    ∀ (X : Type) [Fintype X] [DecidableEq X] (ρ : I → Matrix X X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → 
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let p := fun i j : I => ∑ g : H,
      if g.val i = j then c g * ∏ k ∈ univ.erase i, B k (g.val k) else 0
    ∀ i j, i ≠ j → if a = 1/2 then p i j + p j i ≤ 0 else p i j ≤ 0)) :=
  rfl

theorem spec_gate_fidelity_edge_criterion :
    SpecGate.fidelity_edge_criterion =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ),
    let L := fun M : Matrix I I ℝ => ∑ g : H, c g * ∏ i, M i (g.val i)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    L (Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix Y Y ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (σ i) * cfc Real.sqrt (σ j)) * U).trace.re|})) ≤ L (Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (ρ i) * cfc Real.sqrt (ρ j)) * U).trace.re|}))) ↔
    ∀ (X : Type) [Fintype X] [DecidableEq X] (ρ : I → Matrix X X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → 
    let B := Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (ρ i) * cfc Real.sqrt (ρ j)) * U).trace.re|})
    let p := fun i j : I => ∑ g : H,
      if g.val i = j then c g * ∏ k ∈ univ.erase i, B k (g.val k) else 0
    ∀ i j, i ≠ j → if (1/2:ℝ) = 1/2 then p i j + p j i ≤ 0 else p i j ≤ 0)) :=
  rfl

theorem spec_gate_trace_norm_formula :
    SpecGate.trace_norm_formula =
    (∀ (X : Type) [Fintype X] [DecidableEq X] (Z : Matrix X X ℂ),
    sSup {r : ℝ | ∃ U : Matrix X X ℂ, ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
      r = |(Z*U).trace.re|} = (cfc Real.sqrt (Zᴴ*Z)).trace.re) :=
  rfl

theorem spec_gate_binary_quarter :
    SpecGate.binary_quarter =
    (∀ (X Y E : Type) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (ρ : Fin 2 → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → a ∈ Set.Ioo (0:ℝ) 1 → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    let c := Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2)
    let d := fun Z : Matrix X X ℂ => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    ∃ R : E ⊕ ((E × X) ⊕ Y) → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧ ∀ i,
      d ((∑ e, R e * σ i * (R e)ᴴ) - ρ i) ≤ (10*c+2*Real.sqrt (2*c)) *
        (C.permanent - B.permanent) ^ (1/4:ℝ)) :=
  rfl

theorem spec_gate_phased_permanent_growth :
    SpecGate.phased_permanent_growth =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (A B : Matrix I I ℝ),
    u.IsHermitian → (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ (1:ℝ) ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re) → A.IsSymm → B.IsSymm →
    (∀ i j, 0 ≤ A i j) → (∀ i j, A i j ≤ B i j) →
    let H := fun M : Matrix I I ℝ => Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(M i j : ℂ)
    (H A).permanent.re ≤ (H B).permanent.re ∧
    ∀ i j, i ≠ j → u i j ≠ 0 → A i j < B i j → (H A).permanent.re < (H B).permanent.re) :=
  rfl

theorem spec_gate_phased_bunching_recovery :
    SpecGate.phased_bunching_recovery =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] (_x : X)
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (u : Matrix I I ℂ),
    (∀ i, (ρ i).PosSemidef) → (∑ e, (V e)ᴴ * V e) = 1 → u.IsHermitian → (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ (1:ℝ) ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re) →
    let a := (1/2:ℝ)
    let A := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let H := fun M : Matrix I I ℝ => Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(M i j : ℂ)
    (∀ i j, u i j = 0 → A i j = B i j) →
    (H A).permanent.re ≤ (H B).permanent.re ∧
    ((H A).permanent.re = (H B).permanent.re ↔
    ∃ R : E ⊕ Y → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧
    ∀ i, (∑ e, R e * σ i * (R e)ᴴ) = ρ i)) :=
  rfl

theorem spec_gate_signed_gaussian_growth :
    SpecGate.signed_gaussian_growth =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (A B : Matrix I I ℝ) (b : ℝ) (z : I → ℝ),
    (∀ i, 0 < z i) → b ≠ 0 → u.IsHermitian → (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ b ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re) → A.IsSymm → B.IsSymm →
    (∀ i j, 0 ≤ A i j) → (∀ i j, A i j ≤ B i j) →
    let H := fun M : Matrix I I ℝ => Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(M i j : ℂ)
    let D := Matrix.diagonal (fun i => (Real.sqrt (z i) : ℂ))
    let T := fun M : Matrix I I ℝ => (1 : Matrix I I ℂ) - (b:ℂ) • (D * H M * D)
    (T A).PosDef → (T B).PosDef →
    (T A).det.re⁻¹ ≤ (T B).det.re⁻¹ ∧
    ∀ i j, i ≠ j → u i j ≠ 0 → A i j < B i j → (T A).det.re⁻¹ < (T B).det.re⁻¹) :=
  rfl

theorem spec_gate_gaussian_equality_recovery :
    SpecGate.gaussian_equality_recovery =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] (_x : X)
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (u : Matrix I I ℂ) (b : ℝ) (z : I → ℝ),
    (∀ i, (ρ i).PosSemidef) → (∑ e, (V e)ᴴ * V e) = 1 → u.IsHermitian → b ≠ 0 → (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ b ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re) →
    (∀ i, 0 < z i) →
    let a := (1/2:ℝ)
    let A := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let H := fun M : Matrix I I ℝ => Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(M i j : ℂ)
    let D := Matrix.diagonal (fun i => (Real.sqrt (z i) : ℂ))
    let T := fun M : Matrix I I ℝ => (1 : Matrix I I ℂ) - (b:ℂ) • (D * H M * D)
    (∀ i j, u i j = 0 → A i j = B i j) →
    (T A).PosDef → (T B).PosDef →
    (T A).det.re⁻¹ ≤ (T B).det.re⁻¹ ∧
    ((T A).det.re⁻¹ = (T B).det.re⁻¹ ↔
    ∃ R : E ⊕ Y → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧
    ∀ i, (∑ e, R e * σ i * (R e)ᴴ) = ρ i)) :=
  rfl

theorem spec_gate_permanent_cycle_criterion :
    SpecGate.permanent_cycle_criterion =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ),
    u.IsHermitian → ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let a := (1/2:ℝ)
    let A := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let H := fun M : Matrix I I ℝ => Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(M i j : ℂ)
    (H A).PosSemidef → (H B).PosSemidef →
    (H A).permanent.re ≤ (H B).permanent.re) ↔
    (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ (1:ℝ) ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re))) :=
  rfl

theorem spec_gate_gaussian_cycle_criterion :
    SpecGate.gaussian_cycle_criterion =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (b : ℝ),
    u.IsHermitian → (b = 1 ∨ b = -1) → ((∀ z : I → ℝ, (∀ i, 0 < z i) →
    ∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let a := (1/2:ℝ)
    let A := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let H := fun M : Matrix I I ℝ => Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(M i j : ℂ)
    let D := Matrix.diagonal (fun i => (Real.sqrt (z i) : ℂ))
    let T := fun M : Matrix I I ℝ => (1 : Matrix I I ℂ) - (b:ℂ) • (D * H M * D)
    (H A).PosSemidef → (H B).PosSemidef →
    (T A).PosDef → (T B).PosDef → (T A).det.re⁻¹ ≤ (T B).det.re⁻¹) ↔
    (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ b ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re))) :=
  rfl

theorem spec_gate_classical_rational_rows :
    SpecGate.classical_rational_rows =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    let L := fun M : Matrix I I ℝ => ∑ g : H, c g * ∏ i, M i (g.val i)
    ((∀ (X Y : Type) [Fintype X] [Fintype Y] (P : Matrix I X ℝ) (T : Matrix X Y ℝ),
      (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
      L (Matrix.of fun i j => ∑ x, (P*T) i x ^ a * (P*T) j x ^ (1-a)) ≤ L (Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a)))) ↔
    ∀ (X : Type) [Fintype X] (Z : I → X → ℚ),
    let h := fun i => ∑ x, (Z i x : ℝ)^2
    (∀ i, 1/2 < h i) →
    let P := Matrix.of fun i x => (Z i x : ℝ)^2 / max (1/2:ℝ) (h i)
    let B := Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a))
    let p := fun i j : I => ∑ g : H,
      if g.val i = j then c g * ∏ k ∈ univ.erase i, B k (g.val k) else 0
    ∀ i j, i ≠ j → if a = 1/2 then p i j + p j i ≤ 0 else p i j ≤ 0)) :=
  rfl

theorem spec_gate_quantum_rational_rows :
    SpecGate.quantum_rational_rows =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    let L := fun M : Matrix I I ℝ => ∑ g : H, c g * ∏ i, M i (g.val i)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    L (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)) ≤ L (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re))) ↔
    ∀ (X : Type) [Fintype X] [DecidableEq X] (Z : I → X → X → ℚ × ℚ),
    let W := fun i => Matrix.of fun x y => Complex.equivRealProdCLM.symm
      (((Z i x y).1:ℝ), ((Z i x y).2:ℝ))
    let h := fun i => ((W i)ᴴ * W i).trace.re
    (∀ i, 1/2 < h i) →
    let ρ := fun i => (↑((max (1/2:ℝ) (h i))⁻¹) : ℂ) • ((W i)ᴴ * W i)
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let p := fun i j : I => ∑ g : H,
      if g.val i = j then c g * ∏ k ∈ univ.erase i, B k (g.val k) else 0
    ∀ i j, i ≠ j → if a = 1/2 then p i j + p j i ≤ 0 else p i j ≤ 0)) :=
  rfl

theorem spec_gate_fidelity_rational_rows :
    SpecGate.fidelity_rational_rows =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ),
    let L := fun M : Matrix I I ℝ => ∑ g : H, c g * ∏ i, M i (g.val i)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    L (Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix Y Y ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (σ i) * cfc Real.sqrt (σ j)) * U).trace.re|})) ≤ L (Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (ρ i) * cfc Real.sqrt (ρ j)) * U).trace.re|}))) ↔
    ∀ (X : Type) [Fintype X] [DecidableEq X] (Z : I → X → X → ℚ × ℚ),
    let W := fun i => Matrix.of fun x y => Complex.equivRealProdCLM.symm
      (((Z i x y).1:ℝ), ((Z i x y).2:ℝ))
    let h := fun i => ((W i)ᴴ * W i).trace.re
    (∀ i, 1/2 < h i) →
    let ρ := fun i => (↑((max (1/2:ℝ) (h i))⁻¹) : ℂ) • ((W i)ᴴ * W i)
    let B := Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (ρ i) * cfc Real.sqrt (ρ j)) * U).trace.re|})
    let p := fun i j : I => ∑ g : H,
      if g.val i = j then c g * ∏ k ∈ univ.erase i, B k (g.val k) else 0
    ∀ i j, i ≠ j → if (1/2:ℝ) = 1/2 then p i j + p j i ≤ 0 else p i j ≤ 0)) :=
  rfl

theorem spec_gate_decreasing_immanant_iff :
    SpecGate.decreasing_immanant_iff =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    (H : Subgroup (Perm I)) (U : H →* unitary (Matrix D D ℂ)) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let F := fun A : Matrix I I ℝ => ∑ g : H, χ g * ((∏ i, A i (g.val i) : ℝ) : ℂ)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    (F B).im = 0 ∧ (F C).im = 0 ∧ (F C).re ≤ (F B).re) ↔
    (a ≠ 1/2 → ∀ g, (χ g).im = 0) ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] (Z : I → X → X → ℚ × ℚ),
    let W := fun i => Matrix.of fun x y => Complex.equivRealProdCLM.symm
      (((Z i x y).1:ℝ), ((Z i x y).2:ℝ))
    let h := fun i => ((W i)ᴴ * W i).trace.re
    (∀ i, 1/2 < h i) →
    let ρ := fun i => (↑((max (1/2:ℝ) (h i))⁻¹) : ℂ) • ((W i)ᴴ * W i)
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let p := fun i j : I => ∑ g : H,
      if g.val i = j then (χ g).re * ∏ k ∈ univ.erase i, B k (g.val k) else 0
    ∀ i j, i ≠ j → if a = 1/2 then p i j + p j i ≤ 0 else p i j ≤ 0)) :=
  rfl

theorem spec_gate_unrotated_mixture_rate :
    SpecGate.unrotated_mixture_rate =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (x₀ : X) (_j : I × Y) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (p : I → ℝ) (a : ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 → a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, 0 < p i) → (∑ i, p i) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let D := C.permanent - B.permanent
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    let c := Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2)
    let K := Real.sqrt (6 * Real.sqrt (2*c) * ((Fintype.card I).choose 2 : ℝ) ^ (3/8:ℝ))
    let τ := ∑ i, (p i : ℂ) • ρ i
    let S := ∑ e, V e * τ * (V e)ᴴ
    let L := cfc (fun u : ℝ => (Real.sqrt u)⁻¹) S
    let G : Matrix (E × X) Y ℂ := Matrix.of fun u y => (cfc Real.sqrt τ * (V u.1)ᴴ * L) u.2 y
    let R : E ⊕ Y → Matrix X Y ℂ := Sum.elim (fun e => Matrix.of fun k y => G (e,k) y)
      (fun y => Matrix.single x₀ y (1 : ℂ) * (1-Gᴴ*G))
    let d := fun Z : Matrix X X ℂ => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    (∑ e, (R e)ᴴ * R e) = 1 ∧ ∀ i,
      (∑ e, R e * σ i * (R e)ᴴ) = cfc Real.sqrt τ * (∑ e, (V e)ᴴ * (L * σ i * L) * V e) * cfc Real.sqrt τ ∧
      p i * d ((∑ e, R e * σ i * (R e)ᴴ) - ρ i) ≤ K * D ^ (1/16:ℝ) ∧
      p i * d ((∑ e, R e * σ i * (R e)ᴴ) - ρ i) ≤ max 2 K * D ^ (1/24:ℝ)) :=
  rfl

theorem spec_gate_weighted_observable_contraction :
    SpecGate.weighted_observable_contraction =
    (∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (A : Matrix X X ℂ) (V : E → Matrix Y X ℂ) (U : Matrix Y Y ℂ),
    (∑ e, (V e)ᴴ * V e) = 1 → A.PosSemidef →
    let W := ∑ e, (V e)ᴴ * U * V e
    let B := ∑ e, V e * A * (V e)ᴴ
    (cfc Real.sqrt A * W * cfc Real.sqrt A * Wᴴ).trace.re ≤
      (cfc Real.sqrt B * U * cfc Real.sqrt B * Uᴴ).trace.re) :=
  rfl

theorem spec_gate_rotated_mixture_rate :
    SpecGate.rotated_mixture_rate =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (x₀ : X) (_j : I × Y) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (p : I → ℝ) (a t : ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 → a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, 0 < p i) → (∑ i, p i) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let D := C.permanent - B.permanent
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    let c := Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2)
    let K := Real.sqrt (6 * Real.sqrt (2*c) * ((Fintype.card I).choose 2 : ℝ) ^ (3/8:ℝ))
    let τ := ∑ i, (p i : ℂ) • ρ i
    let S := ∑ e, V e * τ * (V e)ᴴ
    let L := cfc (fun u : ℝ => (Real.sqrt u)⁻¹) S
    let G : Matrix (E × X) Y ℂ := Matrix.of fun u y => (cfc Real.sqrt τ * (V u.1)ᴴ * L) u.2 y
    let R : E ⊕ Y → Matrix X Y ℂ := Sum.elim (fun e => Matrix.of fun k y => G (e,k) y)
      (fun y => Matrix.single x₀ y (1 : ℂ) * (1-Gᴴ*G))
    let d := fun Z : Matrix X X ℂ => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    let u := fun t : ℝ => if h : τ.PosSemidef then
      let W := h.isHermitian.eigenvectorUnitary.val
      W * Matrix.diagonal (fun i => Complex.exp
        ((↑(t * Real.log (h.isHermitian.eigenvalues i)) : ℂ) * Complex.I)) * Wᴴ else 1
    let v := fun t : ℝ => if h : S.PosSemidef then
      let W := h.isHermitian.eigenvectorUnitary.val
      W * Matrix.diagonal (fun i => Complex.exp
        ((↑(t * Real.log (h.isHermitian.eigenvalues i)) : ℂ) * Complex.I)) * Wᴴ else 1
    let P := fun t e => u (-t) * R e * v t
    (∑ e, (P t e)ᴴ * P t e) = 1 ∧ ∀ i,
      p i * d ((∑ e, P t e * σ i * (P t e)ᴴ) - ρ i) ≤
        2 * Real.cosh (Real.pi*t) * (K * D ^ (1/16:ℝ)) ∧
      p i * d ((∑ e, P t e * σ i * (P t e)ᴴ) - ρ i) ≤
        2 * Real.cosh (Real.pi*t) * (max 1 K * D ^ (1/24:ℝ))) :=
  rfl

theorem spec_gate_complex_mellin_normalization :
    SpecGate.complex_mellin_normalization =
    (∀ t : ℝ, 0 < Real.pi / Real.cosh (Real.pi*t) ∧
    (∫ v : ℝ in Set.Ioi 0, Complex.exp ((↑(t * Real.log v) : ℂ) * Complex.I) *
      (↑((1:ℝ) * Real.rpowIntegrand₀₁ (1/2) v (1/1)) : ℂ)) =
        (↑(Real.pi / Real.cosh (Real.pi*t)) : ℂ)) :=
  rfl

theorem spec_gate_averaged_mixture_rate :
    SpecGate.averaged_mixture_rate =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (x₀ : X) (_j : I × Y) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (p : I → ℝ) (a : ℝ) (i : I),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 → a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, 0 < p i) → (∑ i, p i) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let D := C.permanent - B.permanent
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    let c := Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2)
    let K := Real.sqrt (6 * Real.sqrt (2*c) * ((Fintype.card I).choose 2 : ℝ) ^ (3/8:ℝ))
    let τ := ∑ i, (p i : ℂ) • ρ i
    let S := ∑ e, V e * τ * (V e)ᴴ
    let L := cfc (fun u : ℝ => (Real.sqrt u)⁻¹) S
    let G : Matrix (E × X) Y ℂ := Matrix.of fun u y => (cfc Real.sqrt τ * (V u.1)ᴴ * L) u.2 y
    let R : E ⊕ Y → Matrix X Y ℂ := Sum.elim (fun e => Matrix.of fun k y => G (e,k) y)
      (fun y => Matrix.single x₀ y (1 : ℂ) * (1-Gᴴ*G))
    let d := fun Z : Matrix X X ℂ => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    let u := fun t : ℝ => if h : τ.PosSemidef then
      let W := h.isHermitian.eigenvectorUnitary.val
      W * Matrix.diagonal (fun i => Complex.exp
        ((↑(t * Real.log (h.isHermitian.eigenvalues i)) : ℂ) * Complex.I)) * Wᴴ else 1
    let v := fun t : ℝ => if h : S.PosSemidef then
      let W := h.isHermitian.eigenvectorUnitary.val
      W * Matrix.diagonal (fun i => Complex.exp
        ((↑(t * Real.log (h.isHermitian.eigenvalues i)) : ℂ) * Complex.I)) * Wᴴ else 1
    let P := fun t e => u (-t) * R e * v t
    let A := Matrix.of fun k l => ∫ t : ℝ, (((Real.pi / 2 / Real.cosh (Real.pi*t)^2 : ℝ)) : ℂ) *
      (∑ e, P t e * σ i * (P t e)ᴴ) k l
    p i * d (A - ρ i) ≤ Real.pi * (max 1 K * D ^ (1/24:ℝ))) :=
  rfl

theorem spec_gate_rotation_probability :
    SpecGate.rotation_probability =
    ((∀ t : ℝ, 0 < Real.pi / 2 / Real.cosh (Real.pi*t)^2) ∧
    (∫ t : ℝ, Real.pi / 2 / Real.cosh (Real.pi*t)^2) = 1 ∧
    (∫ t : ℝ, (Real.pi / 2 / Real.cosh (Real.pi*t)^2) * Real.cosh (Real.pi*t)) = Real.pi / 2) :=
  rfl

theorem spec_gate_all_moment_cycle_criterion :
    SpecGate.all_moment_cycle_criterion =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ),
    u.IsHermitian → ((∀ (J : Type) [Fintype J] [DecidableEq J] (f : J → I),
    ∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let a := (1/2:ℝ)
    let A := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let H := fun M : Matrix I I ℝ => Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(M i j : ℂ)
    (H A).PosSemidef → (H B).PosSemidef →
    ((H A).submatrix f f).permanent.re ≤ ((H B).submatrix f f).permanent.re) ↔
    (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ (1:ℝ) ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re))) :=
  rfl

theorem spec_gate_repeated_moment_recovery :
    SpecGate.repeated_moment_recovery =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] (_x : X)
    (J : Type) [Fintype J] [DecidableEq J] (f : J → I)
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (u : Matrix I I ℂ),
    (∀ i, (ρ i).PosSemidef) → (∑ e, (V e)ᴴ * V e) = 1 → u.IsHermitian → (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ (1:ℝ) ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re) →
    let a := (1/2:ℝ)
    let A := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let H := fun M : Matrix I I ℝ => Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(M i j : ℂ)
    Function.Surjective f → (∀ i j, u i j = 0 → A i j = B i j) →
    ((H A).submatrix f f).permanent.re ≤ ((H B).submatrix f f).permanent.re ∧
    (((H A).submatrix f f).permanent.re = ((H B).submatrix f f).permanent.re ↔
    ∃ R : E ⊕ Y → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧
    ∀ i, (∑ e, R e * σ i * (R e)ᴴ) = ρ i)) :=
  rfl

theorem spec_gate_inverse_moment_criterion :
    SpecGate.inverse_moment_criterion =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (s : I → ℝ),
    u.IsHermitian → (∀ i, s i ∈ Set.Ioo (0:ℝ) 1) → ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let a := (1/2:ℝ)
    let A := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let H := fun M : Matrix I I ℝ => Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(M i j : ℂ)
    let W := fun M : Matrix I I ℝ =>
      ∫⁻ z in {z : I → ℝ | ∀ i, 0 < z i}, ENNReal.ofReal
        (let D := Matrix.diagonal (fun i => (Real.sqrt (z i) : ℂ))
         let T := (1 : Matrix I I ℂ) - ((-1:ℝ):ℂ) • (D * H M * D)
         T.det.re⁻¹ * ∏ i, z i ^ (s i-1) / Real.Gamma (s i))
    (H A).PosSemidef → (H B).PosSemidef → W A ≤ W B) ↔
    (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ (-1:ℝ) ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re))) :=
  rfl

theorem spec_gate_inverse_moment_recovery :
    SpecGate.inverse_moment_recovery =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] (_x : X)
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (u : Matrix I I ℂ) (s : I → ℝ),
    (∀ i, (ρ i).PosSemidef) → (∑ e, (V e)ᴴ * V e) = 1 → u.IsHermitian → (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ (-1:ℝ) ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re) →
    (∀ i, 0 < s i) →
    let a := (1/2:ℝ)
    let A := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let H := fun M : Matrix I I ℝ => Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(M i j : ℂ)
    let W := fun M : Matrix I I ℝ =>
      ∫⁻ z in {z : I → ℝ | ∀ i, 0 < z i}, ENNReal.ofReal
        (let D := Matrix.diagonal (fun i => (Real.sqrt (z i) : ℂ))
         let T := (1 : Matrix I I ℂ) - ((-1:ℝ):ℂ) • (D * H M * D)
         T.det.re⁻¹ * ∏ i, z i ^ (s i-1) / Real.Gamma (s i))
    (H A).PosSemidef → (H B).PosSemidef →
    (∀ i j, u i j = 0 → A i j = B i j) →
    W A ≠ ⊤ →
    W A ≤ W B ∧
    (W A = W B ↔
    ∃ R : E ⊕ Y → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧
    ∀ i, (∑ e, R e * σ i * (R e)ᴴ) = ρ i)) :=
  rfl

theorem spec_gate_elementary_normal_support :
    SpecGate.elementary_normal_support =
    (∀ (G D : Type) [Group G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]
    (U : G →* unitary (Matrix D D ℂ)), (∀ W : Submodule ℂ (D → ℂ), (∀ g : G, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) → (¬∀ g, U g = 1) → (∀ g, g ≠ 1 → ((U g).val.trace / (Fintype.card D : ℂ)).re ≤ 0) →
    ∃ (N : Subgroup G) (p : ℕ), N.Normal ∧ p.Prime ∧ (∃ g ∈ N, g ≠ 1) ∧
      (∀ g, g ∈ N ↔ ((U g).val.trace / (Fintype.card D : ℂ)).re ≠ 0) ∧
      (∀ x : N, x^p = 1) ∧ (∀ x y : N, x*y = y*x) ∧
      ∀ K : Subgroup G, K.Normal → (∃ k ∈ K, k ≠ 1) → N ≤ K) :=
  rfl

theorem spec_gate_exceptional_character_test :
    SpecGate.exceptional_character_test =
    (∀ (G D : Type) [Group G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]
    (U : G →* unitary (Matrix D D ℂ)), (∀ W : Submodule ℂ (D → ℂ), (∀ g : G, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) → (¬∀ g, U g = 1) →
    ((∀ g, g ≠ 1 → ((U g).val.trace / (Fintype.card D : ℂ)).re ≤ 0) ↔
    ∃ N : Subgroup G, N.Normal ∧ (∃ g ∈ N, g ≠ 1) ∧
    ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (V : G →* unitary (Matrix J J ℂ)),
    (∀ W : Submodule ℂ (J → ℂ), (∀ g : G, ∀ v ∈ W, (V g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) → ((∃ g ∈ N, V g ≠ 1) ↔
      (∀ g, ((V g).val.trace / (Fintype.card J : ℂ)) = ((U g).val.trace / (Fintype.card D : ℂ))) ∨ (∀ g, ((V g).val.trace / (Fintype.card J : ℂ)) = star (((U g).val.trace / (Fintype.card D : ℂ))))))) :=
  rfl

theorem spec_gate_three_column_cancellation :
    SpecGate.three_column_cancellation =
    (∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (A B C : Matrix X X ℂ), A.PosSemidef → B.PosSemidef → C.PosSemidef →
    B.trace.re = 1 → C.trace.re = 1 →
    ∀ t : ℝ, 0 ≤ t → (cfc Real.sqrt A * cfc Real.sqrt B).trace.re ≤ t^5 →
    (cfc Real.sqrt A * cfc Real.sqrt C).trace.re ≤ t^5 →
    ∀ T U V : Matrix X Y ℂ, ((1-Tᴴ*T).PosSemidef ∧ (1-T*Tᴴ).PosSemidef) → ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) → ((1-Vᴴ*V).PosSemidef ∧ (1-V*Vᴴ).PosSemidef) →
    (cfc Real.sqrt ((A*T)ᴴ*(A*T))).trace.re ≤ (cfc Real.sqrt ((A*T+B*U+C*V)ᴴ*(A*T+B*U+C*V))).trace.re + 6*t^2) :=
  rfl

theorem spec_gate_two_sided_residual :
    SpecGate.two_sided_residual =
    (∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (A B : Matrix X X ℂ) (V : E → Matrix Y X ℂ) (U : Matrix Y Y ℂ) (a : ℝ),
    A.PosSemidef → B.PosSemidef → (∑ e, (V e)ᴴ * V e) = 1 → a ∈ Set.Ioo (0:ℝ) 1 →
    let Φ := fun Z : Matrix X X ℂ => ∑ e, V e * Z * (V e)ᴴ
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    let c := Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2)
    ((cfc Real.sqrt (Φ A) * cfc Real.sqrt (Φ B) - Φ (cfc Real.sqrt A * cfc Real.sqrt B)) * U).trace.re^4 ≤
      c^4 * (((cfc (fun u : ℝ => u ^ a) (Φ A) * cfc (fun v : ℝ => v ^ (1-a)) (Φ B)).trace.re - (cfc (fun u : ℝ => u ^ a) (A) * cfc (fun v : ℝ => v ^ (1-a)) (B)).trace.re) *
        ((cfc (fun u : ℝ => u ^ a) (Φ B) * cfc (fun v : ℝ => v ^ (1-a)) (Φ A)).trace.re - (cfc (fun u : ℝ => u ^ a) (B) * cfc (fun v : ℝ => v ^ (1-a)) (A)).trace.re)) *
      ((Φ A * (Uᴴ * U)).trace.re * (Φ B * (Uᴴᴴ * Uᴴ)).trace.re)) :=
  rfl

theorem spec_gate_triple_fifth :
    SpecGate.triple_fifth =
    (∀ (X Y E : Type) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (ρ : Fin 3 → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → a ∈ Set.Ioo (0:ℝ) 1 → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    let c := Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2)
    let C₁ := 432*Real.sqrt c*(2880:ℝ)^(3/8:ℝ)
    let C₂ := 4*C₁/(1-((1:ℝ)/2)^(1/8:ℝ))
    let d := fun Z : Matrix X X ℂ => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    ∃ R : E ⊕ Y → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧ ∀ i,
      d ((∑ e, R e * σ i * (R e)ᴴ) - ρ i) ≤ 4*(2*C₂)^(8/5:ℝ) *
        (C.permanent - B.permanent) ^ (1/5:ℝ)) :=
  rfl

theorem spec_gate_optical_sector_pair :
    SpecGate.optical_sector_pair =
    (∀ (I D X : Type) [Fintype X] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)),
    (∀ W : Submodule ℂ (D → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let κ := (Fintype.card D : ℂ)^2 / (Fintype.card H : ℂ)
    let P := fun (v : I → X → ℂ) (w : I → X) =>
      κ * ∑ g : H, χ g * ∏ i, v i (w (g.val⁻¹ i))
    ∀ u v : I → X → ℂ,
    (∑ w, star (P u w)*P v w) = κ * ∑ g : H, χ g * ∏ i, ∑ x, star (u i x)*v (g.val i) x) :=
  rfl

theorem spec_gate_optical_sector_probability :
    SpecGate.optical_sector_probability =
    (∀ (I D X : Type) [Fintype X] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)),
    (∀ W : Submodule ℂ (D → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let κ := (Fintype.card D : ℂ)^2 / (Fintype.card H : ℂ)
    let P := fun (v : I → X → ℂ) (w : I → X) =>
      κ * ∑ g : H, χ g * ∏ i, v i (w (g.val⁻¹ i))
    ∀ v : I → X → ℂ, (∀ i, ∑ x, Complex.normSq (v i x) = 1) →
    (((∑ w, Complex.normSq (P v w) : ℝ):ℂ) =
      κ * ∑ g : H, χ g * ∏ i, ∑ x, star (v i x)*v (g.val i) x) ∧
    ∑ w, Complex.normSq (P v w) ≤ 1) :=
  rfl

theorem spec_gate_seven_photon_obstruction :
    SpecGate.seven_photon_obstruction =
    (∀ z : ℂ, IsPrimitiveRoot z 5 →
    let s := fun i : Fin 7 => if i.val < 2 then (1:ℂ) else ((Real.sqrt 2 : ℝ):ℂ)⁻¹
    let v := fun i : Fin 7 =>
      ![s i * (![1,0,1,1,1,1,1] : Fin 7 → ℂ) i,
        s i * (![0,1,1,z,z^2,z^3,z^4] : Fin 7 → ℂ) i]
    let w := fun (i : Fin 7) (k : Fin 2 × Fin 2) => v i k.1 * star (v i k.2)
    let A := Matrix.of fun i j => ∑ k, star (v i k)*v j k
    let B := Matrix.of fun i j => ∑ k, star (w i k)*w j k
    A.permanent = 45 ∧ B.permanent = 6185/128 ∧
    ∀ u : Fin 7 → ℂ, (∀ i, Complex.normSq (u i) = 1/7) →
    let p := fun M : Matrix (Fin 7) (Fin 7) ℂ =>
      (∑ g : Perm (Fin 7), ∑ h : Perm (Fin 7), ∏ j, star (u (g j))*u (h j)*M (g j) (h j)) /
        ((Fintype.card (Fin 7)).factorial : ℂ)
    p B - p A = (425:ℂ)/(128*7^7)) :=
  rfl

theorem spec_gate_binary_word_necessity :
    SpecGate.binary_word_necessity =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (a : ℝ),
    (∀ W : Submodule ℂ (D → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    a ∈ Set.Ioo (0:ℝ) 1 →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let L := fun M : Matrix I I ℝ => ∑ g : H, (χ g).re * ∏ i, M i (g.val i)
    (∀ (X Y : Type) [Fintype X] [Fintype Y] (P : Matrix I X ℝ) (T : Matrix X Y ℝ),
      (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
      L (Matrix.of fun i j => ∑ x, (P*T) i x ^ a * (P*T) j x ^ (1-a)) ≤ L (Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a)))) →
    ∃ v : I → I,
      ((Fintype.card D : ℂ)^2 / (Fintype.card H : ℂ) *
        ∑ g : H, χ g * ∏ i, (if v i = v (g.val⁻¹ i) then (1:ℂ) else 0)) ≠ 0 ∧
      (univ.image v).card ≤ 2) :=
  rfl

theorem spec_gate_symmetric_group_classification :
    SpecGate.symmetric_group_classification =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]
    (U : (⊤ : Subgroup (Perm I)) →* unitary (Matrix D D ℂ)) (a : ℝ),
    (∀ W : Submodule ℂ (D → ℂ), (∀ g : (⊤ : Subgroup (Perm I)), ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    a ∈ Set.Ioo (0:ℝ) 1 →
    let χ := fun g : (⊤ : Subgroup (Perm I)) => (U g).val.trace / (Fintype.card D : ℂ)
    let L := fun M : Matrix I I ℝ => ∑ g : (⊤ : Subgroup (Perm I)), (χ g).re * ∏ i, M i (g.val i)
    let F := fun A : Matrix I I ℝ => ∑ g : (⊤ : Subgroup (Perm I)), χ g * ((∏ i, A i (g.val i) : ℝ) : ℂ)
    let table := Fintype.card I ≤ 3 ∧ ∀ g : (⊤ : Subgroup (Perm I)), g ≠ 1 →
      (χ g).re = if Fintype.card I = 2 then -1 else
        if g.val.IsSwap then 0 else -(1/2)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    (F B).im = 0 ∧ (F C).im = 0 ∧ (F C).re ≤ (F B).re) ↔ table) ∧
    ((∀ (X Y : Type) [Fintype X] [Fintype Y] (P : Matrix I X ℝ) (T : Matrix X Y ℝ),
      (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
      L (Matrix.of fun i j => ∑ x, (P*T) i x ^ a * (P*T) j x ^ (1-a)) ≤ L (Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a)))) ↔ table) ∧
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    L (Matrix.of (fun i j => sSup {r : ℝ | ∃ W : Matrix Y Y ℂ,
        ((1-Wᴴ*W).PosSemidef ∧ (1-W*Wᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (σ i) * cfc Real.sqrt (σ j)) * W).trace.re|})) ≤ L (Matrix.of (fun i j => sSup {r : ℝ | ∃ W : Matrix X X ℂ,
        ((1-Wᴴ*W).PosSemidef ∧ (1-W*Wᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (ρ i) * cfc Real.sqrt (ρ j)) * W).trace.re|}))) ↔ table)) :=
  rfl

theorem spec_gate_involution_generators :
    SpecGate.involution_generators =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (g : H),
    g*g = 1 → g ∈ Subgroup.closure {k : H | k*k = 1 ∧ k ≠ 1 ∧
      ∀ b : H, b ≠ 1 → (∀ i, b.val i = i ∨ b.val i = k.val i) → b = k}) :=
  rfl

theorem spec_gate_abelian_matching_necessity :
    SpecGate.abelian_matching_necessity =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (a : ℝ),
    (∀ W : Submodule ℂ (D → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    a ∈ Set.Ioo (0:ℝ) 1 →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let L := fun M : Matrix I I ℝ => ∑ g : H, (χ g).re * ∏ i, M i (g.val i)
    let primitive := fun g : H => g*g = 1 ∧ g ≠ 1 ∧
      ∀ k : H, k ≠ 1 → (∀ i, k.val i = i ∨ k.val i = g.val i) → k = g
    let good := (∀ g, primitive g → χ g = -1) ∧
      ∀ g k : H, primitive g → primitive k → g ≠ k → Disjoint g.val.support k.val.support
    (∀ x y : H, x*y = y*x) → (∀ (X Y : Type) [Fintype X] [Fintype Y] (P : Matrix I X ℝ) (T : Matrix X Y ℝ),
      (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
      L (Matrix.of fun i j => ∑ x, (P*T) i x ^ a * (P*T) j x ^ (1-a)) ≤ L (Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a)))) → good) :=
  rfl

theorem spec_gate_exponent_two_classification :
    SpecGate.exponent_two_classification =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (a : ℝ),
    (∀ W : Submodule ℂ (D → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    a ∈ Set.Ioo (0:ℝ) 1 →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let L := fun M : Matrix I I ℝ => ∑ g : H, (χ g).re * ∏ i, M i (g.val i)
    let F := fun A : Matrix I I ℝ => ∑ g : H, χ g * ((∏ i, A i (g.val i) : ℝ) : ℂ)
    let primitive := fun g : H => g*g = 1 ∧ g ≠ 1 ∧
      ∀ k : H, k ≠ 1 → (∀ i, k.val i = i ∨ k.val i = g.val i) → k = g
    let good := (∀ g, primitive g → χ g = -1) ∧
      ∀ g k : H, primitive g → primitive k → g ≠ k → Disjoint g.val.support k.val.support
    (∀ g : H, g*g = 1) →
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    (F B).im = 0 ∧ (F C).im = 0 ∧ (F C).re ≤ (F B).re) ↔ good) ∧
    ((∀ (X Y : Type) [Fintype X] [Fintype Y] (P : Matrix I X ℝ) (T : Matrix X Y ℝ),
      (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
      L (Matrix.of fun i j => ∑ x, (P*T) i x ^ a * (P*T) j x ^ (1-a)) ≤ L (Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a)))) ↔ good) ∧
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    L (Matrix.of (fun i j => sSup {r : ℝ | ∃ W : Matrix Y Y ℂ,
        ((1-Wᴴ*W).PosSemidef ∧ (1-W*Wᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (σ i) * cfc Real.sqrt (σ j)) * W).trace.re|})) ≤ L (Matrix.of (fun i j => sSup {r : ℝ | ∃ W : Matrix X X ℂ,
        ((1-Wᴴ*W).PosSemidef ∧ (1-W*Wᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (ρ i) * cfc Real.sqrt (ρ j)) * W).trace.re|}))) ↔ good)) :=
  rfl

theorem spec_gate_matching_factorization :
    SpecGate.matching_factorization =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)),
    (∀ W : Submodule ℂ (D → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let primitive := fun g : H => g*g = 1 ∧ g ≠ 1 ∧
      ∀ k : H, k ≠ 1 → (∀ i, k.val i = i ∨ k.val i = g.val i) → k = g
    let good := (∀ g, primitive g → χ g = -1) ∧
      ∀ g k : H, primitive g → primitive k → g ≠ k → Disjoint g.val.support k.val.support
    (∀ x y : H, x*y = y*x) → good → ∀ A : Matrix I I ℝ, (∀ i, A i i = 1) →
    ∑ g ∈ univ.filter (fun g : H => g*g = 1 ∧ g.val.support ⊆ univ), (χ g).re * ∏ i, A i (g.val i) =
      ∏ k ∈ @Finset.filter H (fun k : H => primitive k ∧ k.val.support ⊆ univ) (fun _ => @instDecidableAnd _ _ (Classical.propDecidable _) inferInstance) univ, (1-∏ i, A i (k.val i))) :=
  rfl

theorem spec_gate_abelian_directed_classification :
    SpecGate.abelian_directed_classification =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (a : ℝ),
    (∀ W : Submodule ℂ (D → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    a ∈ Set.Ioo (0:ℝ) 1 →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let F := fun A : Matrix I I ℝ => ∑ g : H, χ g * ((∏ i, A i (g.val i) : ℝ) : ℂ)
    let primitive := fun g : H => g*g = 1 ∧ g ≠ 1 ∧
      ∀ k : H, k ≠ 1 → (∀ i, k.val i = i ∨ k.val i = g.val i) → k = g
    let good := (∀ g, primitive g → χ g = -1) ∧
      ∀ g k : H, primitive g → primitive k → g ≠ k → Disjoint g.val.support k.val.support
    (∀ x y : H, x*y = y*x) → a ≠ 1/2 →
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    (F B).im = 0 ∧ (F C).im = 0 ∧ (F C).re ≤ (F B).re) ↔ (∀ g : H, g*g = 1) ∧ good)) :=
  rfl

theorem spec_gate_abelian_two_group_classification :
    SpecGate.abelian_two_group_classification =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)),
    (∀ W : Submodule ℂ (D → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let L := fun M : Matrix I I ℝ => ∑ g : H, (χ g).re * ∏ i, M i (g.val i)
    let F := fun A : Matrix I I ℝ => ∑ g : H, χ g * ((∏ i, A i (g.val i) : ℝ) : ℂ)
    let primitive := fun g : H => g*g = 1 ∧ g ≠ 1 ∧
      ∀ k : H, k ≠ 1 → (∀ i, k.val i = i ∨ k.val i = g.val i) → k = g
    let pairs := (∀ g, primitive g → χ g = -1) ∧
      ∀ g k : H, primitive g → primitive k → g ≠ k → Disjoint g.val.support k.val.support
    (∀ x y : H, x*y = y*x) → ∀ n : ℕ, Fintype.card H = 2^n →
    let good := pairs ∧ ∀ g : H, g*g ≠ 1 →
      ∑ k ∈ @Finset.filter H (fun k : H => ∀ i, k.val i = g.val i ∨ k.val i = g.val.symm i) (fun _ => Classical.propDecidable _) univ, (χ k).re = 0
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ (1/2:ℝ)) (ρ i) * cfc (fun v : ℝ => v ^ (1-(1/2:ℝ))) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ (1/2:ℝ)) (σ i) * cfc (fun v : ℝ => v ^ (1-(1/2:ℝ))) (σ j)).trace.re)
    (F B).im = 0 ∧ (F C).im = 0 ∧ (F C).re ≤ (F B).re) ↔ good) ∧
    ((∀ (X Y : Type) [Fintype X] [Fintype Y] (P : Matrix I X ℝ) (T : Matrix X Y ℝ),
      (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
      L (Matrix.of fun i j => ∑ x, (P*T) i x ^ (1/2:ℝ) * (P*T) j x ^ (1-(1/2:ℝ))) ≤ L (Matrix.of (fun i j => ∑ x, P i x ^ (1/2:ℝ) * P j x ^ (1-(1/2:ℝ))))) ↔ good) ∧
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    L (Matrix.of (fun i j => sSup {r : ℝ | ∃ W : Matrix Y Y ℂ,
        ((1-Wᴴ*W).PosSemidef ∧ (1-W*Wᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (σ i) * cfc Real.sqrt (σ j)) * W).trace.re|})) ≤ L (Matrix.of (fun i j => sSup {r : ℝ | ∃ W : Matrix X X ℂ,
        ((1-Wᴴ*W).PosSemidef ∧ (1-W*Wᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (ρ i) * cfc Real.sqrt (ρ j)) * W).trace.re|}))) ↔ good)) :=
  rfl

theorem spec_gate_abelian_prime_divisors :
    SpecGate.abelian_prime_divisors =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (a : ℝ),
    (∀ W : Submodule ℂ (D → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    a ∈ Set.Ioo (0:ℝ) 1 →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let L := fun M : Matrix I I ℝ => ∑ g : H, (χ g).re * ∏ i, M i (g.val i)
    (∀ x y : H, x*y = y*x) → (∀ (X Y : Type) [Fintype X] [Fintype Y] (P : Matrix I X ℝ) (T : Matrix X Y ℝ),
      (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
      L (Matrix.of fun i j => ∑ x, (P*T) i x ^ a * (P*T) j x ^ (1-a)) ≤ L (Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a)))) →
    ∀ p : ℕ, p.Prime → p ∣ Fintype.card H → p ≤ 3) :=
  rfl

theorem spec_gate_alphabet_compression :
    SpecGate.alphabet_compression =
    (∀ (I X : Type) [Fintype I] [Fintype X] (P : Matrix I X ℝ) (a : ℝ),
    0 < a → (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → ∃ Q : Matrix I (Fin (if a = 1/2 then (Fintype.card I + 1).choose 2 else Fintype.card I ^ 2)) ℝ,
    (∀ i, (∀ x, 0 ≤ Q i x) ∧ ∑ x, Q i x = 1) ∧ Matrix.of (fun i j => ∑ x, Q i x ^ a * Q j x ^ (1-a)) = Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a))) :=
  rfl

theorem spec_gate_finite_alphabet_rows :
    SpecGate.finite_alphabet_rows =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    let L := fun M : Matrix I I ℝ => ∑ g : H, c g * ∏ i, M i (g.val i)
    ((∀ (X Y : Type) [Fintype X] [Fintype Y] (P : Matrix I X ℝ) (T : Matrix X Y ℝ),
      (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
      L (Matrix.of fun i j => ∑ x, (P*T) i x ^ a * (P*T) j x ^ (1-a)) ≤ L (Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a)))) ↔
    ∀ (Z : I → Fin (if a = 1/2 then (Fintype.card I + 1).choose 2 else Fintype.card I ^ 2) → ℚ),
    let h := fun i => ∑ x, (Z i x : ℝ)^2
    (∀ i, 1/2 < h i) →
    let P := Matrix.of fun i x => (Z i x : ℝ)^2 / max (1/2:ℝ) (h i)
    let B := Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a))
    let p := fun i j : I => ∑ g : H,
      if g.val i = j then c g * ∏ k ∈ univ.erase i, B k (g.val k) else 0
    ∀ i j, i ≠ j → if a = 1/2 then p i j + p j i ≤ 0 else p i j ≤ 0)) :=
  rfl

theorem spec_gate_classical_arithmetic_test :
    SpecGate.classical_arithmetic_test =
    (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (H : Subgroup (Perm I)) (c : H → ℝ) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    let L := fun M : Matrix I I ℝ => ∑ g : H, c g * ∏ i, M i (g.val i)
    ((∀ (X Y : Type) [Fintype X] [Fintype Y] (P : Matrix I X ℝ) (T : Matrix X Y ℝ),
      (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
      L (Matrix.of fun i j => ∑ x, (P*T) i x ^ a * (P*T) j x ^ (1-a)) ≤ L (Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a)))) ↔
    let X := Fin (if a = 1/2 then (Fintype.card I + 1).choose 2 else Fintype.card I ^ 2)
    ∀ l : ℕ, 1 ≤ l →
    ∀ m : ℕ, 1 ≤ m → ∀ (u v : I × X × Bool → ℕ) (i j : I), i ≠ j →
    let S := Set.Icc (fun _ : I × X × Bool => (-1:ℝ)) (fun _ => 1)
    let w := fun x : I × X × Bool → ℝ => ∏ k, (1+x k)^(u k)*(1-x k)^(v k)
    let R := fun (t : ℝ) (n : ℕ) => ∏ k ∈ range n, (1-t/((k:ℝ)+1))
    let P := fun (t : ℝ) (A : Matrix X X ℂ) => ∑ k ∈ range m,
      (↑(R t k*t/((k:ℝ)+1) : ℝ) : ℂ) • (1-(1-A)^(k+1))
    let f := fun x : I × X × Bool → ℝ =>
      let x := fun p : I × X × X × Bool =>
        if p.2.1 = p.2.2.1 then x (p.1,p.2.1,p.2.2.2) else 0
      let W := fun i : I => Matrix.of fun j k : X => (↑((2*(Fintype.card X:ℝ))⁻¹) : ℂ) *
        ((x (i,j,k,false):ℂ) + (x (i,j,k,true):ℂ)*Complex.I)
      let A := fun i => (↑(∑ k ∈ range l, (1-((W i)ᴴ * W i).trace.re)^k : ℝ) : ℂ) • (W i*(W i)ᴴ)
      let B := Matrix.of fun i j => if i = j then (1:ℝ) else
        (P a (A i) * P (1-a) (A j)).trace.re
      let p := fun i j : I => ∑ g : H, if g.val i = j then
        c g * ∏ k ∈ univ.erase i, B k (g.val k) else 0
      if a = 1/2 then p i j + p j i else p i j
    (∫ x in S, w x * f x)/(∫ x in S, w x) ≤
      2*Fintype.card I*(∑ g, |c g|)*(Fintype.card X * (R a m+R (1-a) m)))) :=
  rfl

theorem spec_gate_quantum_arithmetic_test :
    SpecGate.quantum_arithmetic_test =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    let L := fun M : Matrix I I ℝ => ∑ g : H, c g * ∏ i, M i (g.val i)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    L (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)) ≤ L (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re))) ↔
    ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (l : ℕ), 1 ≤ l →
    ∀ m : ℕ, 1 ≤ m → ∀ (u v : I × X × X × Bool → ℕ) (i j : I), i ≠ j →
    let S := Set.Icc (fun _ : I × X × X × Bool => (-1:ℝ)) (fun _ => 1)
    let w := fun x : I × X × X × Bool → ℝ => ∏ k, (1+x k)^(u k)*(1-x k)^(v k)
    let R := fun (t : ℝ) (n : ℕ) => ∏ k ∈ range n, (1-t/((k:ℝ)+1))
    let P := fun (t : ℝ) (A : Matrix X X ℂ) => ∑ k ∈ range m,
      (↑(R t k*t/((k:ℝ)+1) : ℝ) : ℂ) • (1-(1-A)^(k+1))
    let f := fun x : I × X × X × Bool → ℝ =>
      let W := fun i : I => Matrix.of fun j k : X => (↑((2*(Fintype.card X:ℝ))⁻¹) : ℂ) *
        ((x (i,j,k,false):ℂ) + (x (i,j,k,true):ℂ)*Complex.I)
      let A := fun i => (↑(∑ k ∈ range l, (1-((W i)ᴴ * W i).trace.re)^k : ℝ) : ℂ) • (W i*(W i)ᴴ)
      let B := Matrix.of fun i j => if i = j then (1:ℝ) else
        (P a (A i) * P (1-a) (A j)).trace.re
      let p := fun i j : I => ∑ g : H, if g.val i = j then
        c g * ∏ k ∈ univ.erase i, B k (g.val k) else 0
      if a = 1/2 then p i j + p j i else p i j
    (∫ x in S, w x * f x)/(∫ x in S, w x) ≤
      2*Fintype.card I*(∑ g, |c g|)*(Fintype.card X * (R a m+R (1-a) m)))) :=
  rfl

theorem spec_gate_fidelity_arithmetic_test :
    SpecGate.fidelity_arithmetic_test =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ),
    let L := fun M : Matrix I I ℝ => ∑ g : H, c g * ∏ i, M i (g.val i)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    L (Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix Y Y ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (σ i) * cfc Real.sqrt (σ j)) * U).trace.re|})) ≤ L (Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (ρ i) * cfc Real.sqrt (ρ j)) * U).trace.re|}))) ↔
    ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (l : ℕ), 1 ≤ l →
    ∀ m : ℕ, 1 ≤ m → ∀ (u v : I × X × X × Bool → ℕ) (i j : I), i ≠ j →
    let S := Set.Icc (fun _ : I × X × X × Bool => (-1:ℝ)) (fun _ => 1)
    let w := fun x : I × X × X × Bool → ℝ => ∏ k, (1+x k)^(u k)*(1-x k)^(v k)
    let R := fun (t : ℝ) (n : ℕ) => ∏ k ∈ range n, (1-t/((k:ℝ)+1))
    let P := fun (t : ℝ) (A : Matrix X X ℂ) => ∑ k ∈ range m,
      (↑(R t k*t/((k:ℝ)+1) : ℝ) : ℂ) • (1-(1-A)^(k+1))
    let f := fun x : I × X × X × Bool → ℝ =>
      let W := fun i : I => Matrix.of fun j k : X => (↑((2*(Fintype.card X:ℝ))⁻¹) : ℂ) *
        ((x (i,j,k,false):ℂ) + (x (i,j,k,true):ℂ)*Complex.I)
      let A := fun i => (↑(∑ k ∈ range l, (1-((W i)ᴴ * W i).trace.re)^k : ℝ) : ℂ) • (W i*(W i)ᴴ)
      let B := Matrix.of fun i j => if i = j then (1:ℝ) else
        (P (1/2) (A i*A j)).trace.re
      let p := fun i j : I => ∑ g : H, if g.val i = j then
        c g * ∏ k ∈ univ.erase i, B k (g.val k) else 0
      if (1/2:ℝ) = 1/2 then p i j + p j i else p i j
    (∫ x in S, w x * f x)/(∫ x in S, w x) ≤
      2*Fintype.card I*(∑ g, |c g|)*(Fintype.card X * R (1/2) m))) :=
  rfl

theorem spec_gate_character_arithmetic_test :
    SpecGate.character_arithmetic_test =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let F := fun A : Matrix I I ℝ => ∑ g : H, χ g * ((∏ i, A i (g.val i) : ℝ) : ℂ)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    (F B).im = 0 ∧ (F C).im = 0 ∧ (F C).re ≤ (F B).re) ↔ (a ≠ 1/2 → ∀ g, (χ g).im = 0) ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (l : ℕ), 1 ≤ l →
    ∀ m : ℕ, 1 ≤ m → ∀ (u v : I × X × X × Bool → ℕ) (i j : I), i ≠ j →
    let S := Set.Icc (fun _ : I × X × X × Bool => (-1:ℝ)) (fun _ => 1)
    let w := fun x : I × X × X × Bool → ℝ => ∏ k, (1+x k)^(u k)*(1-x k)^(v k)
    let R := fun (t : ℝ) (n : ℕ) => ∏ k ∈ range n, (1-t/((k:ℝ)+1))
    let P := fun (t : ℝ) (A : Matrix X X ℂ) => ∑ k ∈ range m,
      (↑(R t k*t/((k:ℝ)+1) : ℝ) : ℂ) • (1-(1-A)^(k+1))
    let f := fun x : I × X × X × Bool → ℝ =>
      let W := fun i : I => Matrix.of fun j k : X => (↑((2*(Fintype.card X:ℝ))⁻¹) : ℂ) *
        ((x (i,j,k,false):ℂ) + (x (i,j,k,true):ℂ)*Complex.I)
      let A := fun i => (↑(∑ k ∈ range l, (1-((W i)ᴴ * W i).trace.re)^k : ℝ) : ℂ) • (W i*(W i)ᴴ)
      let B := Matrix.of fun i j => if i = j then (1:ℝ) else
        (P a (A i) * P (1-a) (A j)).trace.re
      let p := fun i j : I => ∑ g : H, if g.val i = j then
        (χ g).re * ∏ k ∈ univ.erase i, B k (g.val k) else 0
      if a = 1/2 then p i j + p j i else p i j
    (∫ x in S, w x * f x)/(∫ x in S, w x) ≤
      2*Fintype.card I*(Fintype.card H:ℝ)*(Fintype.card X * (R a m+R (1-a) m)))) :=
  rfl

theorem spec_gate_cube_polynomial_average :
    SpecGate.cube_polynomial_average =
    (∀ (J K : Type) [Fintype J] [Fintype K] (c : K → ℝ) (n : K → J → ℕ),
    (∫ x in Set.Icc (fun _ : J => (-1:ℝ)) (fun _ => 1), ∑ k, c k * ∏ j, (x j)^(n k j)) / 2^(Fintype.card J) =
    ∑ k, c k * ∏ j, (if Even (n k j) then 1/((n k j:ℝ)+1) else 0)) :=
  rfl

theorem spec_gate_power_tail_control :
    SpecGate.power_tail_control =
    (∀ (a x : ℝ) (m : ℕ), a ∈ Set.Ioo (0:ℝ) 1 → x ∈ Set.Icc (0:ℝ) 1 →
    let R := fun n : ℕ => ∏ j ∈ range n, (1-a/((j:ℝ)+1))
    let P := ∑ j ∈ range m, (R j*a/((j:ℝ)+1))*(1-(1-x)^(j+1))
    0 ≤ x^a - P ∧ x^a - P ≤ R m) :=
  rfl

theorem spec_gate_five_letter_classification :
    SpecGate.five_letter_classification =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (a : ℝ),
    (∀ W : Submodule ℂ (D → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    a ∈ Set.Ioo (0:ℝ) 1 → Fintype.card I ≤ 5 →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let L := fun M : Matrix I I ℝ => ∑ g : H, (χ g).re * ∏ i, M i (g.val i)
    let F := fun A : Matrix I I ℝ => ∑ g : H, χ g * ((∏ i, A i (g.val i) : ℝ) : ℂ)
    let r : ℝ := if ∀ g, (χ g).im = 0 then 1 else 2
    let good := (∀ g : H, g = 1) ∨
      (∃ N : Subgroup H, N.Normal ∧ (∃ g ∈ N, U g ≠ 1) ∧
        (Fintype.card H : ℝ)*((Fintype.card N : ℝ)-1) =
          (Fintype.card N : ℝ)*(r*(Fintype.card D : ℝ)^2)) ∨
      (∃ A B : Subgroup H, (∃ x : A, x.val ≠ 1) ∧ (∃ y : B, y.val ≠ 1) ∧
        Function.Bijective (fun p : A × B => p.1.val * p.2.val) ∧
        (∀ x : A, x.val ≠ 1 → (χ x.val).re ≤ 0) ∧
        (∀ y : B, y.val ≠ 1 → (χ y.val).re ≤ 0) ∧
        ∀ (x : A) (y : B), Disjoint x.val.val.support y.val.val.support ∧
          (χ (x.val*y.val)).re = (χ x.val).re * (χ y.val).re)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    (F B).im = 0 ∧ (F C).im = 0 ∧ (F C).re ≤ (F B).re) ↔ (a ≠ 1/2 → ∀ g, (χ g).im = 0) ∧ good) ∧
    ((∀ (X Y : Type) [Fintype X] [Fintype Y] (P : Matrix I X ℝ) (T : Matrix X Y ℝ),
      (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
      L (Matrix.of fun i j => ∑ x, (P*T) i x ^ a * (P*T) j x ^ (1-a)) ≤ L (Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a)))) ↔ good) ∧
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    L (Matrix.of (fun i j => sSup {r : ℝ | ∃ W : Matrix Y Y ℂ,
        ((1-Wᴴ*W).PosSemidef ∧ (1-W*Wᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (σ i) * cfc Real.sqrt (σ j)) * W).trace.re|})) ≤ L (Matrix.of (fun i j => sSup {r : ℝ | ∃ W : Matrix X X ℂ,
        ((1-Wᴴ*W).PosSemidef ∧ (1-W*Wᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (ρ i) * cfc Real.sqrt (ρ j)) * W).trace.re|}))) ↔ good)) :=
  rfl

theorem spec_gate_finite_census_certificates :
    SpecGate.finite_census_certificates =
    (∃ (book : ℕ → ℕ) (table : ℕ → ℕ) (inventory : List ℕ) (joins : ℕ → List (ℕ × ℕ × ℕ × List ℕ)) (sizes : ℕ → ℕ) (clist : ℕ → List ℕ) (colour : ℕ → ℕ) (ctable : ℕ → List ℕ),
    let chunk (w i b : ℕ) : ℕ :=
      (w >>> (i*b)) % (1 <<< b)
    let marked (s i : ℕ) : Bool :=
      chunk s i 1 == 1
    let putBit (s i : ℕ) : ℕ :=
      s ||| (1 <<< i)
    let included (u v : ℕ) : Bool :=
      (u &&& v) == u
    let members (u : ℕ) : List ℕ :=
      (List.range 120).filter (marked u)
    let digit (i j : ℕ) : ℕ :=
      chunk (book i) j 3
    let times (i j : ℕ) : ℕ :=
      chunk (table i) j 7
    let inverseAt (i : ℕ) : ℕ :=
      (book i >>> 15) % 128
    let periodOf (i : ℕ) : ℕ :=
      (book i >>> 22) % 8
    let motion (i : ℕ) : ℕ :=
      (book i >>> 25) % 32
    let byPerm (k i : ℕ) : ℕ :=
      times (times k i) (inverseAt k)
    let bySet (k s : ℕ) : ℕ :=
      (members s).foldl (fun u i => putBit u (byPerm k i)) 0
    let pwr (g i : ℕ) : ℕ :=
      (List.range i).foldl (fun x _ => times x g) 0
    let validateCode (g : ℕ) : Bool :=
      let a := List.range 5
      let f := digit g
      let lower := fun j => ((a.drop (j+1)).filter (fun k => decide (f k < f j))).length
      let p := periodOf g
      (a.all fun i => decide (f i < 5) && (marked (motion g) i == (f i != i))) &&
        decide (a.map f).Nodup &&
        (24*lower 0 + 6*lower 1 + 2*lower 2 + lower 3 == g) &&
        decide (inverseAt g < 120) && (times (inverseAt g) g == 0) &&
        decide (0 < p ∧ p ≤ 6) && (600 % p == 0) && (pwr g p == 0) &&
        ((List.range (p-1)).all fun k => pwr g (k+1) != 0) &&
        ((List.range 120).all fun k => decide (times g k < 120) &&
          a.all fun j => digit (times g k) j == f (digit k j))
    let closedMask (s : ℕ) : Bool :=
      let h := members s
      marked s 0 && decide (s < 1 <<< 120) &&
        h.all fun i => h.all fun j => marked s (times i j)
    let joinClaim (s : ℕ) (w : ℕ × ℕ × ℕ × List ℕ) : Bool :=
      let g := w.1
      let t := w.2.1
      let k := w.2.2.1
      let q := bySet k t
      let step := fun (v i : ℕ) =>
        let a := i / 128
        let b := i % 128
        if decide (a < 120 ∧ b < 120) && marked v a && marked v b
        then putBit v (times a b) else putBit v 120
      let z := w.2.2.2.foldl step (putBit s g)
      decide (g < 120 ∧ k < 120) && inventory.contains t && included s q &&
        (s != q) && !(marked z 120) && included q z
    let extensionSet (s g : ℕ) : ℕ :=
      let h := members s
      h.foldl (fun v a => h.foldl (fun u b =>
        putBit (putBit u (times a (times g b))) (times a (times (inverseAt g) b))) v) 0
    let massAt (s j : ℕ) : ℕ :=
      chunk (sizes s) j 8
    let inventoryRule (s : ℕ) : Bool :=
      let conjugates := (List.range 120).map fun k => bySet k s
      let smaller := fun (j n : ℕ) =>
        let mass := massAt s j
        let orbit := conjugates.take n
        (mass * (orbit.filter (fun t => t == s)).length ==
          (if s < 1 <<< n then n else 0)) &&
        (if n = 120 then true else
          conjugates.all fun t => decide (1 <<< n ≤ t) || orbit.contains t)
      closedMask s && (conjugates.all fun t => decide (s ≤ t)) &&
        (joins s).all (joinClaim s) &&
        ((joins s).foldl (fun v w => v ||| extensionSet s w.1) s == (1 <<< 120)-1) &&
        smaller 0 1 && smaller 1 2 && smaller 2 6 && smaller 3 24 && smaller 4 120
    let degAt (r : ℕ) : ℕ :=
      r % 16
    let realAt (r : ℕ) : Bool :=
      marked r 4
    let kindAt (r : ℕ) : ℕ :=
      (r >>> 5) % 8
    let witnessAt (r : ℕ) : ℕ :=
      (r >>> 8) % (1 <<< 21)
    let eigenAt (r : ℕ) : ℕ :=
      (r >>> 29) % 1024
    let fieldValue (r i : ℕ) : ℕ :=
      chunk (r >>> 39) i 10
    let rationalAt (r i : ℕ) : ℤ :=
      (↑(chunk (r >>> 1239) (2*i) 6) : ℤ) - 32
    let irrationalAt (r i : ℕ) : ℤ :=
      (↑(chunk (r >>> 1239) (2*i+1) 6) : ℤ) - 32
    let classAt (s i : ℕ) : ℕ :=
      chunk (colour s) i 3
    let multAt (r i j : ℕ) : ℕ :=
      chunk (r >>> 2679) (6*i+j) 4
    let bigger (x y : ℤ) : Bool :=
      if 0 < y then decide (0 ≤ x ∨ x*x < 5*y*y)
      else decide (0 < x ∧ 5*y*y < x*x)
    let positiveAt (r g : ℕ) : Bool :=
      bigger (rationalAt r g) (irrationalAt r g)
    let cosFour (n j : ℕ) : ℤ :=
      if j = 0 then 4 else if 2*j = n then -4 else
        if n = 5 then -1 else if n = 4 then 0 else
        if n = 6 ∧ (j = 1 ∨ j = 5) then 2 else -2
    let surdFour (n j : ℕ) : ℤ :=
      if n ≠ 5 ∨ j = 0 then 0 else if j = 1 ∨ j = 4 then 1 else -1
    let liftRule (s r g : ℕ) : Bool :=
      let d := degAt r
      let n := periodOf g
      let js := List.range n
      let m := multAt r (classAt s g)
      let w := (7:ℕ)^(600 / n) % 601
      let coeff := fun j => ((js.map fun k =>
        fieldValue r (pwr g k) * (w ^ ((n - j)*k % n) % 601)).sum % 601)
      ((js.map m).sum == d) &&
        (js.all fun j => (n * m j) % 601 == coeff j) &&
        ((js.map fun j => (m j : ℤ) * cosFour n j).sum == rationalAt r g) &&
        ((js.map fun j => (m j : ℤ) * surdFour n j).sum == irrationalAt r g)
    let reflects (s r g : ℕ) : Bool :=
      let n := periodOf g
      let m := multAt r (classAt s g)
      (List.range n).all fun j => m j == m ((n-j) % n)
    let centralRule (s r g : ℕ) : Bool :=
      let h := members s
      let d := degAt r
      let f := fieldValue r
      let inv := inverseAt
      let square := (h.map fun k => f (inv k) * f (inv (times (inv k) g))).sum
      let applyCenter := (h.map fun k => 2^(classAt s (times g (inv k))) * f (inv k)).sum
      let fibre := fun k =>
        let j := byPerm k g
        (f j == f g) && (rationalAt r j == rationalAt r g) &&
          (irrationalAt r j == irrationalAt r g)
      (h.all fibre) && (d*square % 601 == h.length * f (inv g) % 601) &&
        (applyCenter % 601 == eigenAt r * f (inv g) % 601) && liftRule s r g
    let normalRule (s r : ℕ) : Bool :=
      let h := members s
      let d := degAt r
      let nonzero := fun g => (rationalAt r g != 0) || (irrationalAt r g != 0)
      let supp := (h.filter nonzero).foldl putBit 0
      let m := (members supp).length
      decide (1 < m) && closedMask supp &&
        (h.all fun g => bySet g supp == supp) &&
        (h.length * (m-1) == m * (if realAt r then 1 else 2) * d*d) &&
        (h.all fun g => (g == 0) || ((irrationalAt r g == 0) &&
          (rationalAt r g * (↑(m-1) : ℤ) == if marked supp g then -4*(d:ℤ) else 0)))
    let productRule (s r : ℕ) : Bool :=
      let h := members s
      let v := witnessAt r
      let a := h.filter fun i => included (motion i) v
      let b := h.filter fun i => (motion i &&& v) == 0
      let ok := fun i => (i == 0) || !(positiveAt r i)
      decide (1 < a.length ∧ 1 < b.length) && (a.length*b.length == h.length) &&
        a.all ok && b.all ok && (h.all fun i => irrationalAt r i == 0) &&
        (a.all fun i => b.all fun j => (4 * (degAt r : ℤ) * rationalAt r (times i j) ==
          rationalAt r i * rationalAt r j))
    let oneCycle (g : ℕ) : Bool :=
      let places := (List.range 5).filter (marked (motion g))
      let reach := fun i => ((List.range (periodOf g)).map fun j => digit (pwr g j) i)
      places.any fun i => places.all fun j => (reach i).contains j
    let partRule (s r : ℕ) : Bool :=
      let w := witnessAt r
      let i := (w / 8) % 8
      let j := w % 8
      let f := fun k => chunk (w / 64) k 3
      let h := (members s).filter fun g => (List.range 5).all fun k => f (digit g k) == f k
      let test := fun (p : ℕ → ℤ) => (h.map fun g =>
        (if digit g i = j then p g else 0) + (if digit g j = i then p g else 0)).sum
      decide (i < j ∧ j < 5) && (f i == f j) && bigger (test (rationalAt r)) (test (irrationalAt r))
    let tagRule (s r : ℕ) : Bool :=
      let h := members s
      let k := kindAt r
      let g := witnessAt r
      let bad := fun i => (i != 0) && positiveAt r i
      if s = 1 then k == 0
      else if !(h.any bad) then (k == 1) && normalRule s r
      else if k = 2 then productRule s r
      else if k = 3 then marked s g && bad g && oneCycle g
      else (k == 4) && (h.all fun i => !(bad i && oneCycle i)) && partRule s r
    let rowRule (s r : ℕ) : Bool :=
      let h := members s
      let cls := clist s
      let d := degAt r
      let inner := fun t => (h.map fun i => fieldValue r i * fieldValue t (inverseAt i)).sum % 601
      decide (0 < d ∧ d*d ≤ h.length ∧ eigenAt r < 601) &&
        (fieldValue r 0 == d) && (cls.all (centralRule s r)) &&
        (realAt r == cls.all (reflects s r)) &&
        ((ctable s).all fun t => inner t == if t = r then h.length else 0) && tagRule s r
    let checkClasses (s : ℕ) : Bool :=
      let h := members s
      let cls := clist s
      let orbit := fun g => h.foldl (fun v k => putBit v (byPerm k g)) 0
      let rows := ctable s
      ((cls.zipIdx).all fun p => marked s p.1 &&
        (h.all fun k => classAt s (byPerm k p.1) == p.2)) &&
        (cls.foldl (fun v g => v ||| orbit g) 0 == s) &&
        (rows.length == cls.length) && decide (rows.map eigenAt).Nodup &&
        ((rows.map fun r => degAt r * degAt r).sum == h.length) && rows.all (rowRule s)
    let censusLine (j : ℕ) : List ℕ :=
      let groups := inventory.map fun s => massAt s j
      let count := fun (p : ℕ → Bool) =>
        (inventory.map fun s => massAt s j * ((ctable s).filter p).length).sum
      let howMany := fun i => count (fun r => kindAt r == i)
      [groups.sum,(groups.filter fun k => k != 0).length,count (fun _ => true),
       howMany 0,howMany 1,howMany 2,howMany 3,howMany 4,
       count (fun r => realAt r && decide (kindAt r ≤ 2))]
    Nat.Prime 601 ∧
    (7:ℕ)^600 % 601 = 1 ∧ (7:ℕ)^300 % 601 ≠ 1 ∧
    (7:ℕ)^200 % 601 ≠ 1 ∧ (7:ℕ)^120 % 601 ≠ 1 ∧
    (List.range 120).all validateCode = true ∧
    inventory.Nodup ∧ 1 ∈ inventory ∧
    inventory.all inventoryRule = true ∧ inventory.all checkClasses = true ∧
    (List.range 5).map censusLine =
      [[1,1,1,1,0,0,0,0,1],[2,2,3,1,1,0,1,0,2],[6,4,13,1,6,0,6,0,5],
       [30,11,95,1,31,3,44,16,21],[156,19,617,1,121,45,369,81,97]]) :=
  rfl

theorem spec_gate_sample_sylvester :
    SpecGate.sample_sylvester =
    (let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qAll (n m : ℕ) (P : ℕ → ℕ → Bool) := (List.range n).all fun i => (List.range m).all (P i)
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qEyeSum (n : ℕ) (A : ℕ → ℕ → ℚ) := qSum n fun i => A i i
    let qTranspose (A : ℕ → ℕ → ℚ) (i j : ℕ) := A j i
    let qPlus (A : ℕ → ℕ → ℚ) (r : ℚ) (B : ℕ → ℕ → ℚ) (i j : ℕ) := A i j + r * B i j
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qSquare (n : ℕ) (A : ℕ → ℕ → ℚ) := qSum n fun i => qSum n fun j => (A i j)^2
    let qEq (n m : ℕ) (A B : ℕ → ℕ → ℚ) := qAll n m fun i j => A i j == B i j
    let qOuter (v : List ℚ) (i j : ℕ) := (v.getD i 0) * (v.getD j 0)
    let A := qOuter [1,0]
    let B := qOuter [3/5,4/5]
    let xopt := fun r : ℚ => qPlus A (-(r/(1+r))) (qTimes 2 A B)
    let U := qTable [[1/7,-2/9],[3/4,1/8]]
    let resid := fun (C X : ℕ → ℕ → ℚ) (r : ℚ) => qPlus (qTimes 2 A (qPlus qId (-1) X)) (-r) (qTimes 2 X C)
    let value := fun (X : ℕ → ℕ → ℚ) (r : ℚ) =>
      let Y := qPlus qId (-1) X
      qEyeSum 2 (qTimes 2 (qTranspose Y) (qTimes 2 A Y)) + r * qEyeSum 2 (qTimes 2 (qTimes 2 X B) (qTranspose X))
    let increaseQ := fun r : ℚ => value (qPlus (xopt r) 1 U) r - value (xopt r) r
    let penaltyQ := qSquare 2 (qTimes 2 A U)
    let Z := fun _ _ : ℕ => (0:ℚ)
    let z : ℚ := 7/2
    let baselineQ : List Bool :=
      [(qEq 2 2 (qPlus B 1 (qOuter [4/5,-3/5])) qId),
       (([1/3,1,7/2] : List ℚ).all fun r => qEq 2 2 (resid B (xopt r) r) Z && (increaseQ r == penaltyQ + r * qSquare 2 (qTimes 2 U B)) && (value (xopt r) r == 9*r/(25*(1+r))))]
    let mutationsQ : List Bool :=
      [(qEq 2 2 (resid (qOuter [0,1]) Z 1) Z),
       (qEq 2 2 (resid B (qTranspose (xopt z)) z) Z),
       (increaseQ z == penaltyQ),
       (value (xopt z) z == 9*z/25)]
    baselineQ.all id = true ∧ mutationsQ.length = 4 ∧ mutationsQ.all Bool.not = true) :=
  rfl

theorem spec_gate_sample_whitening :
    SpecGate.sample_whitening =
    (let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qAll (n m : ℕ) (P : ℕ → ℕ → Bool) := (List.range n).all fun i => (List.range m).all (P i)
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qEyeSum (n : ℕ) (A : ℕ → ℕ → ℚ) := qSum n fun i => A i i
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qEq (n m : ℕ) (A B : ℕ → ℕ → ℚ) := qAll n m fun i j => A i j == B i j
    let qOuter (v : List ℚ) (i j : ℕ) := (v.getD i 0) * (v.getD j 0)
    let qTensor (m : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := A (i/m) (j/m) * B (i%m) (j%m)
    let qMarg (m : ℕ) (A : ℕ → ℕ → ℚ) (i j : ℕ) := qSum m fun k => A (m*i+k) (m*j+k)
    let qChannel (n m : ℕ) (A : ℕ → ℕ → ℚ) := (List.range n).all fun i => (qSum m (A i) == 1) && (List.range m).all fun j => decide (0 ≤ A i j)
    let jointQ := qOuter [3/5,0,0,4/5]
    let small := qMarg 2 jointQ
    let invQ := qTable [[5/3,0],[0,5/4]]
    let whitenQ := qTensor 2 qId invQ
    let sourceQ := qTensor 4 qId jointQ
    let liftQ := fun C : ℕ → ℕ → ℚ => qTimes 8 sourceQ (qTimes 8 (qTensor 2 C qId) sourceQ)
    let lastQ := qTensor 4 (qOuter [4/5,-3/5]) jointQ
    let reducedQ := qMarg 2 lastQ
    let W := qOuter [1,0,0,1]
    let T := qTensor 2 small qId
    let baselineQ : List Bool :=
      [(qEq 2 2 (qTimes 2 invQ (qTimes 2 small invQ)) qId),
       (([[1,0],[0,1],[3/5,4/5],[4/5,-3/5]] : List (List ℚ)).all fun v => let A := qTensor 4 (qOuter v) jointQ; qEq 8 8 (liftQ (qTimes 4 whitenQ (qTimes 4 (qMarg 2 A) whitenQ))) A)]
    let mutationsQ : List Bool :=
      [(qEq 8 8 (liftQ reducedQ) lastQ),
       (qEyeSum 4 (qTensor 2 reducedQ qId) == 1),
       (qEq 4 4 (qTimes 4 W T) (qTimes 4 T W)),
       (qChannel 2 2 (qTable [[2,-1],[0,1]])),
       (qChannel 2 2 (qTable [[1/2,0],[0,1]]))]
    baselineQ.all id = true ∧ mutationsQ.length = 5 ∧ mutationsQ.all Bool.not = true) :=
  rfl

theorem spec_gate_sample_collision :
    SpecGate.sample_collision =
    (let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qTranspose (A : ℕ → ℕ → ℚ) (i j : ℕ) := A j i
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qDot (n : ℕ) (A : ℕ → ℕ → ℚ) := qTimes n A (qTranspose A)
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let R := qTable [[3/5,4/5],[4/5,3/5]]
    let h := qDot 2 R 0 1
    let tv := qSum 2 fun i => |R 0 i ^ 2 - R 1 i ^ 2|
    let epsQ : ℚ := 1/17
    let eraseQ := qEdge qId 0 1 epsQ
    let asym := qTable [[1,1/16],[1/4,1]]
    let diff := qPer 2 asym - 1
    let baselineQ : List Bool :=
      [(h == 24/25),
       ((tv/2)^2 == 1-h*h),
       (qPer 2 eraseQ - 1 == epsQ^2),
       (diff == 1/64)]
    let mutationsQ : List Bool :=
      [(tv/2 == (1-h*h)^2),
       (tv/2 == tv),
       (epsQ == qPer 2 eraseQ - 1),
       (asym 0 1 == asym 1 0),
       (diff == (asym 1 0)^2),
       (decide ((asym 1 0)^2 ≤ diff))]
    baselineQ.all id = true ∧ mutationsQ.length = 6 ∧ mutationsQ.all Bool.not = true) :=
  rfl

theorem spec_gate_sample_flag :
    SpecGate.sample_flag =
    (let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qTranspose (A : ℕ → ℕ → ℚ) (i j : ℕ) := A j i
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qDot (n : ℕ) (A : ℕ → ℕ → ℚ) := qTimes n A (qTranspose A)
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let t : ℚ := 20/101
    let c : ℚ := 99/101
    let vectorsQ := qTable [[c,0,t],[c,0,-t],[0,c,t],[0,c,-t]]
    let afterQ := fun i j => (qDot 3 vectorsQ i j)^2
    let beforeQ := fun i j : ℕ => if i/2 = j/2 then afterQ i j else 0
    let gapQ := qPer 4 afterQ - qPer 4 beforeQ
    let baselineQ : List Bool :=
      [(t^2+c^2 == 1),
       (decide (4*t^8 ≤ gapQ ∧ gapQ ≤ 24*t^8)),
       (afterQ 0 1 == (1-2*t*t)^2),
       (afterQ 0 2 == t^4),
       (decide ((2:ℚ) < (3/2)^2))]
    let mutationsQ : List Bool :=
      [(decide ((c*t/2)^4 ≤ gapQ)),
       (gapQ == 4*t^8),
       (32*c*c*t*t == (8*c*t)^2),
       (beforeQ 1 3 == afterQ 1 3)]
    baselineQ.all id = true ∧ mutationsQ.length = 4 ∧ mutationsQ.all Bool.not = true) :=
  rfl

theorem spec_gate_sample_small_state :
    SpecGate.sample_small_state =
    (let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let evenQ := fun k : ℕ => ((List.range (2*k)).map fun j => (1 - 2*((j:ℚ)+1))/(2*((j:ℚ)+1))).prod
    let x : ℚ := 7/25
    let sqQ := (1/(1+x)+1/(1-x)+50/24)/4
    let t : ℚ := 1/16
    let A := qEdge qId 0 1 (1-t*t)
    let B := qEdge A 0 2 (t^2/4)
    let lossQ := qPer 3 B - qPer 3 A
    let baselineQ : List Bool :=
      [(evenQ 1 == 3/8),
       (evenQ 2 == 35/128),
       ([1,2,3,4].all fun i => decide (0 < evenQ i)),
       (sqQ == 1225/1152),
       (lossQ == t^5),
       (decide (2*(t/16)+2*t*t+t/2 < 2*t))]
    let mutationsQ : List Bool :=
      [(evenQ 1 == -1/8),
       (2*evenQ 1 == evenQ 1),
       ((1-x)^2 * sqQ == (1-x)^2),
       (lossQ == t^4),
       (decide (t/16 ≥ t))]
    baselineQ.all id = true ∧ mutationsQ.length = 5 ∧ mutationsQ.all Bool.not = true) :=
  rfl

theorem spec_gate_sample_posterior :
    SpecGate.sample_posterior =
    (let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qEyeSum (n : ℕ) (A : ℕ → ℕ → ℚ) := qSum n fun i => A i i
    let qPlus (A : ℕ → ℕ → ℚ) (r : ℚ) (B : ℕ → ℕ → ℚ) (i j : ℕ) := A i j + r * B i j
    let qOuter (v : List ℚ) (i j : ℕ) := (v.getD i 0) * (v.getD j 0)
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qSign (g : List ℕ) : ℚ := (-1)^(((List.range g.length).map fun i => ((g.drop (i+1)).filter fun j => decide (j < qIdx g i)).length).sum)
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let qDet (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) qSign
    let qScale (c : ℚ) (A : ℕ → ℕ → ℚ) (i j : ℕ) := c * A i j
    let etaQ : ℚ := 1/17
    let pathQ := fun n : ℕ => ((List.range (n-1)).foldl (fun p _ => (p.2,p.2+etaQ^4*p.1)) ((1,1) : ℚ × ℚ)).2
    let pairList := (List.range 9).flatMap fun i => ((List.range 9).filter fun j => decide (i < j)).map fun j => (i,j)
    let entryQ := fun (i : ℕ) (e : ℕ × ℕ) => if i = e.1 ∨ i = e.2 then (1:ℚ)/8 else 0
    let successQ := (pairList.map fun e => ((List.range 9).map fun i => entryQ i e).foldl max 0).sum / 9
    let affQ : ℚ := 9/25
    let fidQ : ℚ := 3/5
    let posteriorQ := qScale (1/34) (qPlus (qScale 25 (qOuter [1,0])) 9 (qOuter [3/5,4/5]))
    let detQ := qDet 2 posteriorQ
    let lowerQ := 2*(1-(1-17/25*detQ)^80)
    let baselineQ : List Bool :=
      [([2,3,4,5,6,7].all fun n => pathQ n == qSum (n/2+1) (fun k => ((n-k).choose k : ℚ)*etaQ^(4*k))),
       ((List.range 9).all fun i => ((pairList.map (entryQ i)).sum == 1) && pairList.all fun e => decide (0 ≤ entryQ i e)),
       (successQ == 1/2),
       (fidQ^2 - affQ^2 == 144/625),
       (detQ == 144/1156),
       (qEyeSum 2 posteriorQ == 1),
       (decide (199/100 < lowerQ))]
    let mutationsQ : List Bool :=
      [(pathQ 7 == 1+6*etaQ^4),
       (successQ == 1),
       (decide ((2-2*successQ)^4 ≤ 1/8)),
       (affQ == fidQ),
       (qPer 2 (qEdge qId 0 1 fidQ) - qPer 2 (qEdge qId 0 1 (3/5)) == 144/625),
       (detQ == 0),
       (decide (lowerQ ≤ 1))]
    baselineQ.all id = true ∧ mutationsQ.length = 7 ∧ mutationsQ.all Bool.not = true) :=
  rfl

theorem spec_gate_sample_three_letters :
    SpecGate.sample_three_letters =
    (let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qTranspose (A : ℕ → ℕ → ℚ) (i j : ℕ) := A j i
    let qPlus (A : ℕ → ℕ → ℚ) (r : ℚ) (B : ℕ → ℕ → ℚ) (i j : ℕ) := A i j + r * B i j
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qDot (n : ℕ) (A : ℕ → ℕ → ℚ) := qTimes n A (qTranspose A)
    let qChannel (n m : ℕ) (A : ℕ → ℕ → ℚ) := (List.range n).all fun i => (qSum m (A i) == 1) && (List.range m).all fun j => decide (0 ≤ A i j)
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qTriangle (a b c : ℚ) := qEdge (qEdge (qEdge qId 0 1 a) 1 2 b) 0 2 c
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qComp (g h : List ℕ) := h.map (qIdx g)
    let qFixed (g : List ℕ) : ℚ := qSum g.length fun i => qId i (qIdx g i)
    let qStd (g : List ℕ) : ℚ := qFixed g - 1
    let qSign (g : List ℕ) : ℚ := (-1)^(((List.range g.length).map fun i => ((g.drop (i+1)).filter fun j => decide (j < qIdx g i)).length).sum)
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let qDet (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) qSign
    let qMoments (G : List (List ℕ)) (f : List ℕ → ℚ) := ((G.map f).sum == 0) && ((G.map fun g => f g ^ 2).sum == (G.length : ℚ)) && (G.all fun t => G.all fun g => f (qComp t g) == f (qComp g t))
    let qScale (c : ℚ) (A : ℕ → ℕ → ℚ) (i j : ℕ) := c * A i j
    let symQ := qPerms 3
    let onesQ := fun _ _ : ℕ => (1:ℚ)
    let mergeQ := qEdge qId 0 1 1
    let pathQ := qTriangle (1/8) (1/8) 0
    let closedQ := qEdge pathQ 0 2 (1/128)
    let affQ := qPlus (qScale (1/100) (qDot 2 (qTable [[7,1],[5,5],[1,7]]))) (1/2) onesQ
    let baselineQ : List Bool :=
      [(qMoments symQ qStd),
       (decide (qDet 3 pathQ < qDet 3 closedQ)),
       (qChannel 2 3 (qTable [[49/100,1/2,1/100],[1/100,1/2,49/100]])),
       (qDet 3 affQ == 9/1250)]
    let mutationsQ : List Bool :=
      [(decide (qPer 3 mergeQ ≤ qPer 3 qId)),
       (decide (qDet 3 onesQ ≥ qDet 3 qId)),
       (decide (qStat onesQ symQ qStd ≥ qStat qId symQ qStd)),
       (decide (qStat mergeQ symQ qStd < 2)),
       (qStat qId symQ qStd == 1),
       (qStat qId symQ (fun _ => 1) == 0),
       (qMoments symQ (fun g => if g = [1,0,2] then 1 else qStd g)),
       (decide (qStat closedQ symQ qSign ≤ qStat pathQ symQ qSign)),
       (qDet 3 affQ == 0)]
    baselineQ.all id = true ∧ mutationsQ.length = 9 ∧ mutationsQ.all Bool.not = true) :=
  rfl

theorem spec_gate_sample_coverage :
    SpecGate.sample_coverage =
    (let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qTriangle (a b c : ℚ) := qEdge (qEdge (qEdge qId 0 1 a) 1 2 b) 0 2 c
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qRot (n k : ℕ) := (List.range n).map fun i => (i+k)%n
    let qSign (g : List ℕ) : ℚ := (-1)^(((List.range g.length).map fun i => ((g.drop (i+1)).filter fun j => decide (j < qIdx g i)).length).sum)
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qDet (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) qSign
    let rotQ := (List.range 3).map (qRot 3)
    let pairQ : List (List ℕ) := [[0,1,2],[1,0,2]]
    let graphQ := fun (G : List (List ℕ)) (m : ℕ) => (List.range 3).filter fun i =>
      G.any fun g => ((qIdx g i == (i+1)%3) || (qIdx g ((i+1)%3) == i)) && (List.range 3).all fun k =>
        let j := qIdx g k
        let e := if j = (k+1)%3 then k else j
        (j == k) || (e == i) || ((m >>> e) % 2 == 1)
    let denseQ := qTriangle 1 (3/5) (3/5)
    let orientedQ := fun i j : ℕ => if i = j then (1:ℚ) else if j = (i+1)%3 then 1/32 else 1/16
    let closedQ := qTriangle (1/8) (1/8) (1/128)
    let directionQ := qMono orientedQ (qRot 3 1) - qMono orientedQ (qRot 3 2)
    let offQ := qTable [[0,1],[1,0]]
    let baselineQ : List Bool :=
      [((graphQ rotQ 0).isEmpty),
       (graphQ rotQ 7 == [0,1,2]),
       (directionQ != 0),
       (qDet 2 offQ == -1)]
    let mutationsQ : List Bool :=
      [(decide (qStat (qEdge qId 0 1 1) rotQ (fun _ => 1) > 1)),
       (graphQ rotQ 7 == graphQ rotQ 0),
       (!((graphQ rotQ 3).contains 2)),
       (graphQ pairQ 7 == [0,1,2]),
       (qStat denseQ pairQ (fun _ => 1) != qStat (fun _ _ => 1) pairQ (fun _ => 1)),
       (directionQ == 0),
       (qMono closedQ (qRot 3 1) == -qMono closedQ (qRot 3 2)),
       (decide (qDet 2 offQ ≥ 0))]
    baselineQ.all id = true ∧ mutationsQ.length = 8 ∧ mutationsQ.all Bool.not = true) :=
  rfl

theorem spec_gate_sample_four_letters :
    SpecGate.sample_four_letters =
    (let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qRot (n k : ℕ) := (List.range n).map fun i => (i+k)%n
    let qComp (g h : List ℕ) := h.map (qIdx g)
    let qFixed (g : List ℕ) : ℚ := qSum g.length fun i => qId i (qIdx g i)
    let qStd (g : List ℕ) : ℚ := qFixed g - 1
    let qSign (g : List ℕ) : ℚ := (-1)^(((List.range g.length).map fun i => ((g.drop (i+1)).filter fun j => decide (j < qIdx g i)).length).sum)
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qMoments (G : List (List ℕ)) (f : List ℕ → ℚ) := ((G.map f).sum == 0) && ((G.map fun g => f g ^ 2).sum == (G.length : ℚ)) && (G.all fun t => G.all fun g => f (qComp t g) == f (qComp g t))
    let qWords (n : ℕ) (l : List ℕ) := (List.range n).map fun i => 2*(i/2)+(i%2 + l.getD (i/2) 0)%2
    let symQ := qPerms 4
    let altQ := symQ.filter fun g => qSign g == 1
    let flipQ := qWords 4 [1,1]
    let bothQ := qEdge (qEdge qId 0 1 1) 2 3 1
    let pairCount := fun g : List ℕ =>
      qSum 4 (fun i => qSum 4 (fun j => if i < j then
        qId (qIdx g i) i * qId (qIdx g j) j + qId (qIdx g i) j * qId (qIdx g j) i else 0)) - qFixed g
    let prodQ := [[0,0],[0,1],[1,0],[1,1]].map (qWords 4)
    let trailQ := qEdge (qEdge qId 0 1 (2/5)) 2 3 (1/3)
    let S := qStat trailQ prodQ qSign
    let dihed := (List.range 4).flatMap fun k => [qRot 4 k,qComp (qRot 4 k) [2,1,0,3]]
    let planeQ := fun g : List ℕ => if g = qRot 4 0 then (2:ℚ) else if g = qRot 4 2 then -2 else 0
    let lineQ := fun g : List ℕ => (-1:ℚ)^((qIdx g 0)+(if qIdx g 1 = (qIdx g 0+1)%4 then 0 else 1))
    let baselineQ : List Bool :=
      [(qMoments altQ qStd),
       (qMoments symQ pairCount),
       (pairCount flipQ == 2),
       (S == (1-4/25)*(1-1/9)),
       (qMoments dihed planeQ),
       (qMoments dihed lineQ)]
    let mutationsQ : List Bool :=
      [(altQ.all fun g => (g == qRot 4 0) || decide (qStd g < 0)),
       (decide (qStat bothQ symQ pairCount ≤ 2)),
       (decide (qStd [0,2,1,3] ≤ 0)),
       (decide (qSign flipQ ≤ 0)),
       (S == (1:ℚ)-4/25-1/9),
       (planeQ (qRot 4 2) == 0),
       (decide (qStat bothQ dihed lineQ ≤ 1))]
    baselineQ.all id = true ∧ mutationsQ.length = 7 ∧ mutationsQ.all Bool.not = true) :=
  rfl

theorem spec_gate_sample_binomial :
    SpecGate.sample_binomial =
    (let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let tailQ := fun (b : ℚ) (n : ℕ) => ((List.range n).map fun j => 1-b/((j:ℚ)+1)).prod
    let massQ := fun (b : ℚ) (n : ℕ) => qSum n fun j => tailQ b j * b / ((j:ℚ)+1)
    let momentQ := fun j : ℕ => if j%2 = 0 then (1:ℚ)/((j:ℚ)+1) else 0
    let weightedQ := 2*(momentQ 1 + momentQ 2)/(momentQ 0 + momentQ 1)
    let baselineQ : List Bool :=
      [(([1/2,1/3,2/3,3/5] : List ℚ).all fun b => (List.range 12).all fun k => (massQ b (k+1) + tailQ b (k+1) == 1) && decide (0 < tailQ b (k+1))),
       (weightedQ == 2/3)]
    let mutationsQ : List Bool :=
      [(tailQ (3/5) 12 == 0),
       (weightedQ == 2*momentQ 1),
       (weightedQ == 1/3)]
    baselineQ.all id = true ∧ mutationsQ.length = 3 ∧ mutationsQ.all Bool.not = true) :=
  rfl

theorem spec_gate_sample_extensions :
    SpecGate.sample_extensions =
    (let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qRot (n k : ℕ) := (List.range n).map fun i => (i+k)%n
    let qComp (g h : List ℕ) := h.map (qIdx g)
    let qBlock (g h : List ℕ) := g ++ h.map (g.length + ·)
    let qFixed (g : List ℕ) : ℚ := qSum g.length fun i => qId i (qIdx g i)
    let qStd (g : List ℕ) : ℚ := qFixed g - 1
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qMoments (G : List (List ℕ)) (f : List ℕ → ℚ) := ((G.map f).sum == 0) && ((G.map fun g => f g ^ 2).sum == (G.length : ℚ)) && (G.all fun t => G.all fun g => f (qComp t g) == f (qComp g t))
    let qWords (n : ℕ) (l : List ℕ) := (List.range n).map fun i => 2*(i/2)+(i%2 + l.getD (i/2) 0)%2
    let affQ := fun p : ℕ => (List.range (p-1)).flatMap fun a =>
      (List.range p).map fun b => (List.range p).map fun x => ((a+1)*x+b)%p
    let triQ := qPerms 3
    let baseQ := triQ.flatMap fun g => triQ.map (qBlock g)
    let diagQ := triQ.map fun g => qBlock g g
    let exchangeQ := qRot 6 3
    let extQ := baseQ ++ baseQ.map (qComp exchangeQ)
    let tensorQ := fun g : List ℕ => qStd (g.take 3) * qStd ((g.drop 3).map fun i => i-3)
    let cQ := qRot 3 1
    let binQ := [[0,0,0],[1,1,0],[0,1,1],[1,0,1]].map (qWords 6)
    let signsQ := fun g : List ℕ => if qIdx g 2 = 2 then (1:ℚ) else -1
    let matchedQ := qEdge (qEdge qId 0 1 1) 4 5 1
    let baselineQ : List Bool :=
      [([2,3,5,7].all fun p => ((affQ p).length == p*(p-1)) && qMoments (affQ p) qStd && (((affQ p).filter fun g => qStd g == -1).length == p-1)),
       (baseQ.length == 36),
       (extQ.length == 72),
       (decide extQ.Nodup),
       (diagQ.length == 6),
       (qMoments baseQ tensorQ),
       (qMoments binQ signsQ)]
    let mutationsQ : List Bool :=
      [(((affQ 7).map qStd).foldl max 0 == 7),
       ((affQ 7).length - 6^2 == 7),
       (baseQ.contains exchangeQ),
       (decide (tensorQ (qBlock cQ cQ) < 0)),
       (diagQ.contains (qBlock cQ (qRot 3 0))),
       (decide (qStat matchedQ binQ signsQ ≤ 1))]
    baselineQ.all id = true ∧ mutationsQ.length = 6 ∧ mutationsQ.all Bool.not = true) :=
  rfl

theorem spec_gate_sample_eight_letters :
    SpecGate.sample_eight_letters =
    (let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qRot (n k : ℕ) := (List.range n).map fun i => (i+k)%n
    let qComp (g h : List ℕ) := h.map (qIdx g)
    let qBlock (g h : List ℕ) := g ++ h.map (g.length + ·)
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qMoments (G : List (List ℕ)) (f : List ℕ → ℚ) := ((G.map f).sum == 0) && ((G.map fun g => f g ^ 2).sum == (G.length : ℚ)) && (G.all fun t => G.all fun g => f (qComp t g) == f (qComp g t))
    let genA : List ℕ := [2,3,1,0,6,7,5,4]
    let genB : List ℕ := [4,5,7,6,1,0,2,3]
    let cenQ := qComp genA genA
    let basisQ := [List.range 8,genA,genB,qComp genA genB]
    let quatQ := basisQ ++ basisQ.map (qComp cenQ)
    let charQ := fun g : List ℕ => if g = List.range 8 then (2:ℚ) else if g = cenQ then -2 else 0
    let subQ := (List.range 4).flatMap fun i =>
      ((List.range 4).filter fun j => i%2 == j%2).map fun j => qBlock (qRot 4 i) (qRot 4 j)
    let subChar := fun g : List ℕ => (-1:ℚ)^((qIdx g 0+qIdx g 4-4)/2)
    let arcQ := fun (x y : ℚ) (i j : ℕ) =>
      if i = j then 1 else if i/4 ≠ j/4 then 0 else
      if (i+(if i < 4 then 1 else 3))%4 = j%4 then x else
      if (j+(if j < 4 then 1 else 3))%4 = i%4 then y else 0
    let foldedQ := qStat (arcQ (1/8) (1/8)) subQ subChar
    let asymQ := qStat (arcQ (1/16) (1/32)) subQ subChar
    let codeQ := (List.range 8).map fun k => (List.range 8).map fun i => i ^^^ k
    let signQ := fun g : List ℕ => (-1:ℚ)^(qIdx g 0 % 2)
    let testQ := qStat (fun i j => qId i j + qId (i ^^^ 2) j) codeQ signQ
    let baselineQ : List Bool :=
      [(decide quatQ.Nodup),
       (quatQ.length == 8),
       (cenQ == qComp genB genB),
       (qComp genB genA == qComp cenQ (qComp genA genB)),
       (qMoments quatQ charQ),
       (qMoments subQ subChar),
       (subQ.length == 8),
       (foldedQ == 1),
       (asymQ == 1+((1/16)^4-(1/32)^4)^2),
       (qMoments codeQ signQ),
       (testQ == 2)]
    let mutationsQ : List Bool :=
      [(qComp genA genB == qComp genB genA),
       (([1,-1] : List ℚ).all fun v => v*v == -1),
       (decide (asymQ ≤ 1)),
       (decide (foldedQ > 1)),
       (subQ.length == 16),
       (decide (testQ ≤ 1))]
    baselineQ.all id = true ∧ mutationsQ.length = 6 ∧ mutationsQ.all Bool.not = true) :=
  rfl

theorem spec_gate_sample_gaussian :
    SpecGate.sample_gaussian =
    (let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qEyeSum (n : ℕ) (A : ℕ → ℕ → ℚ) := qSum n fun i => A i i
    let qPlus (A : ℕ → ℕ → ℚ) (r : ℚ) (B : ℕ → ℕ → ℚ) (i j : ℕ) := A i j + r * B i j
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qOuter (v : List ℚ) (i j : ℕ) := (v.getD i 0) * (v.getD j 0)
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qTriangle (a b c : ℚ) := qEdge (qEdge (qEdge qId 0 1 a) 1 2 b) 0 2 c
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qSign (g : List ℕ) : ℚ := (-1)^(((List.range g.length).map fun i => ((g.drop (i+1)).filter fun j => decide (j < qIdx g i)).length).sum)
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let qDet (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) qSign
    let qReciprocal (n : ℕ) (A : ℕ → ℕ → ℚ) (lab : List ℕ) (i j : ℕ) := if i < n ∧ j < n then A (qIdx lab i) (qIdx lab j) else 0
    let d : ℚ := 1/1024
    let baseQ := qTriangle (1/8) (1/8) 0
    let closedQ := qTriangle (1/8) (1/8) d
    let frustratedQ := qTriangle (1/8) (1/8) (-d)
    let D := fun A : ℕ → ℕ → ℚ => qDet 3 (qPlus qId 1 A)
    let r : ℚ := 1/4
    let pairQ := qEdge qId 0 1 r
    let testQ := fun (v : ℚ) (A : ℕ → ℕ → ℚ) => 1 / qDet 2 (qPlus qId (-(v*r)) A)
    let incQ := fun v => testQ v pairQ - testQ v qId
    let formQ := fun x : ℚ => qEyeSum 2 (qTimes 2 pairQ (qOuter [1,x]))
    let hiddenQ := qEdge qId 0 2 (1/4)
    let baselineQ : List Bool :=
      [(D closedQ - D baseQ == 15/524288),
       (([1,-1] : List ℚ).all fun v => decide (r*r/(1+2*r)^4/16 ≤ incQ v))]
    let mutationsQ : List Bool :=
      [(decide (1/D closedQ ≥ 1/D baseQ)),
       (decide (qPer 3 frustratedQ ≥ qPer 3 baseQ)),
       (qPer 3 closedQ - qPer 3 baseQ == d*d+d/64),
       (D closedQ - D baseQ == d/32),
       (decide (D frustratedQ > D baseQ)),
       (qPer 2 pairQ == 1),
       (decide (incQ (-1) ≤ 0)),
       (decide (formQ (-1) ≥ 2)),
       (decide (formQ 1 ≤ 2)),
       (decide (qPer 2 (qReciprocal 2 hiddenQ [0,1]) > 1)),
       (decide (qDet 3 (qTriangle 1 1 (-1)) ≥ 0)),
       (decide (qDet 2 (qPlus qId (-1/2) (fun _ _ => 1)) > 0))]
    baselineQ.all id = true ∧ mutationsQ.length = 12 ∧ mutationsQ.all Bool.not = true) :=
  rfl

theorem spec_gate_sample_reciprocal :
    SpecGate.sample_reciprocal =
    (let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qTranspose (A : ℕ → ℕ → ℚ) (i j : ℕ) := A j i
    let qPlus (A : ℕ → ℕ → ℚ) (r : ℚ) (B : ℕ → ℕ → ℚ) (i j : ℕ) := A i j + r * B i j
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qTriangle (a b c : ℚ) := qEdge (qEdge (qEdge qId 0 1 a) 1 2 b) 0 2 c
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let qReciprocal (n : ℕ) (A : ℕ → ℕ → ℚ) (lab : List ℕ) (i j : ℕ) := if i < n ∧ j < n then A (qIdx lab i) (qIdx lab j) else 0
    let timesQ := fun (a b : ℚ × ℚ) => (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
    let starQ := fun a : ℚ × ℚ => (a.1,-a.2)
    let prodQ := fun a b c => timesQ (timesQ a b) c
    let u : ℚ × ℚ := (3/5,4/5)
    let v : ℚ × ℚ := (5/13,-12/13)
    let z : ℚ × ℚ := (1,0)
    let w : ℚ × ℚ := (0,1)
    let changedQ := prodQ (prodQ (starQ z) u v) (prodQ (starQ v) u u) (prodQ (starQ u) w z)
    let closedQ := qTriangle (1/8) (1/8) (1/1024)
    let dirQ := qTable [[1,1/8,0],[1/4,1,1/5],[1/10,1/6,1]]
    let seriesQ := fun (A : ℕ → ℕ → ℚ) (v : List ℕ) =>
      let normQ := ((List.range 3).map fun i => Nat.factorial (v.count i)).prod
      qPer v.length (qReciprocal v.length A v) / (normQ:ℚ)
    let secondQ : ℚ := 4/3 - 2 + 1
    let lowerQ := qSum 16 fun k => let d : ℚ := 1/2^(k+2); d/(4*d)
    let baselineQ : List Bool :=
      [(changedQ == prodQ u u w),
       (changedQ == (-24/25,-7/25)),
       (secondQ == 1/3),
       (lowerQ == 4)]
    let mutationsQ : List Bool :=
      [(u == prodQ (starQ z) u v),
       ((prodQ u u w).1 == (prodQ z z z).1),
       ((prodQ z z w).1 == 1),
       (seriesQ closedQ [0,0,1,2] == qPer 4 (qReciprocal 4 closedQ [0,0,1,2])),
       (seriesQ dirQ [0,1,2] == qPer 3 (qPlus dirQ 1 (qTranspose dirQ)) / 8),
       (decide ((2/5:ℚ)+3/5 < 1)),
       (secondQ == 1),
       (decide (lowerQ ≤ 1))]
    baselineQ.all id = true ∧ mutationsQ.length = 8 ∧ mutationsQ.all Bool.not = true) :=
  rfl

theorem spec_gate_sample_mixed_optics :
    SpecGate.sample_mixed_optics =
    (let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qEyeSum (n : ℕ) (A : ℕ → ℕ → ℚ) := qSum n fun i => A i i
    let qTranspose (A : ℕ → ℕ → ℚ) (i j : ℕ) := A j i
    let qPlus (A : ℕ → ℕ → ℚ) (r : ℚ) (B : ℕ → ℕ → ℚ) (i j : ℕ) := A i j + r * B i j
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qDot (n : ℕ) (A : ℕ → ℕ → ℚ) := qTimes n A (qTranspose A)
    let qOuter (v : List ℚ) (i j : ℕ) := (v.getD i 0) * (v.getD j 0)
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qFixed (g : List ℕ) : ℚ := qSum g.length fun i => qId i (qIdx g i)
    let qStd (g : List ℕ) : ℚ := qFixed g - 1
    let qSign (g : List ℕ) : ℚ := (-1)^(((List.range g.length).map fun i => ((g.drop (i+1)).filter fun j => decide (j < qIdx g i)).length).sum)
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let qDet (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) qSign
    let qScale (c : ℚ) (A : ℕ → ℕ → ℚ) (i j : ℕ) := c * A i j
    let A := qOuter [1,0]
    let B := qOuter [3/5,4/5]
    let mixedQ := fun C D : ℕ → ℕ → ℚ => qEyeSum 2 C * qEyeSum 2 D + qEyeSum 2 (qTimes 2 C D)
    let scoreQ := mixedQ A B
    let sameQ := mixedQ (qScale (1/2) qId) (qScale (1/2) qId)
    let purQ := qDot 4 (qTable [[1,0,0,0],[9/25,12/25,12/25,16/25]])
    let exQ := qDot 2 (qTable [[1,0],[3/5,4/5],[4/5,3/5]])
    let symQ := qPer 3 exQ / 6
    let altQ := qDet 3 exQ / 6
    let stdQ := 2 * qStat exQ (qPerms 3) qStd / 6
    let doubleQ := ((qPerms 3).map fun g => ((qPerms 3).map fun h =>
      ((List.range 3).map fun i => exQ (qIdx g i) (qIdx h i)).prod).sum).sum
    let baselineQ : List Bool :=
      [(purQ 0 1 == 9/25),
       (scoreQ == 34/25),
       (sameQ == 3/2),
       (doubleQ == 6*qPer 3 exQ),
       (symQ+altQ+stdQ == 1),
       (altQ == 0),
       (decide (0 < stdQ))]
    let mutationsQ : List Bool :=
      [(decide (scoreQ ≤ qPer 2 purQ)),
       (decide (sameQ ≥ 2)),
       (decide (sameQ ≥ mixedQ A A)),
       (decide (mixedQ A A ≤ 1)),
       (sameQ == 2),
       (scoreQ/4 == scoreQ/2),
       (scoreQ/4 == 1/4),
       (symQ+altQ+stdQ/2 == 1),
       (qPer 3 exQ / 27 == symQ),
       (decide (0 < altQ)),
       (Nat.factorial 2 + Nat.factorial 1 == Nat.factorial 2),
       (1 / qDet 3 (qPlus qId 1 exQ) == 1 / qPer 3 exQ)]
    baselineQ.all id = true ∧ mutationsQ.length = 12 ∧ mutationsQ.all Bool.not = true) :=
  rfl

theorem spec_gate_sample_cut :
    SpecGate.sample_cut =
    (let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qAll (n m : ℕ) (P : ℕ → ℕ → Bool) := (List.range n).all fun i => (List.range m).all (P i)
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qTranspose (A : ℕ → ℕ → ℚ) (i j : ℕ) := A j i
    let qPlus (A : ℕ → ℕ → ℚ) (r : ℚ) (B : ℕ → ℕ → ℚ) (i j : ℕ) := A i j + r * B i j
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qDot (n : ℕ) (A : ℕ → ℕ → ℚ) := qTimes n A (qTranspose A)
    let qEq (n m : ℕ) (A B : ℕ → ℕ → ℚ) := qAll n m fun i j => A i j == B i j
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qTriangle (a b c : ℚ) := qEdge (qEdge (qEdge qId 0 1 a) 1 2 b) 0 2 c
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qSign (g : List ℕ) : ℚ := (-1)^(((List.range g.length).map fun i => ((g.drop (i+1)).filter fun j => decide (j < qIdx g i)).length).sum)
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let qDet (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) qSign
    let H := qTable [[2,1],[1,4]]
    let L := fun e : ℚ => qTable [[1+2*e,e],[e,2*e]]
    let G := fun e => let K := qPlus H 1 (L e); qPlus (qTimes 2 K K) (-1) (qTimes 2 H H)
    let cutQ := fun e => (L e 0 0)^2+2*L e 0 0*H 0 0
    let epsQ : ℚ := 1/16
    let powersQ := fun b : ℚ => (1+(b-1)/2,1/2-(b-1)/2)
    let dualQ := fun b : ℚ => ((2-b)/2,(1+b)/2)
    let d : ℚ := 1/4096
    let rareQ := fun z => qPer 3 (qTriangle (1/8) (1/8) z)
    let firstQ : ℚ := 2/(3*4)
    let U := qTable [[3/5,0],[4/5,0],[0,1]]
    let W := qTable [[1,0,3/5],[0,1,4/5]]
    let Y := qTimes 2 U W
    let wrongQ := fun i j => if i = 0 ∧ j = 2 then -Y i j else Y i j
    let baselineQ : List Bool :=
      [(([1,1/4,1/16] : List ℚ).all fun e => decide (0 < qDet 2 H ∧ 0 < qDet 2 (L e)) && qEq 2 2 (qPlus (L e) (-e) H) (qTable [[1,0],[0,-2*e]]) && (G e 0 0 - cutQ e == (1+2/e)*e^2) && decide (e*(L e 0 0+H 0 0)^2 ≤ 9*G e 0 0) && !(qEq 2 2 (qTimes 2 H (L e)) (qTimes 2 (L e) H))),
       (([1/3,1/2,2/5,4/5] : List ℚ).all fun b => (powersQ b == (1/2+b/2,1-b/2)) && ((powersQ b).1+(dualQ b).1 == 3/2) && ((powersQ b).2+(dualQ b).2 == 3/2)),
       ((1/10:ℚ)*(1/2)+3/20 == 1/5),
       ((1/8:ℚ) == (1/5:ℚ)*(1-3/8)),
       (decide (3^8*2^3 < (4:ℕ)^8 ∧ 12^5 < (24:ℕ)^4)),
       (rareQ d - rareQ 0 == d*d+2*d/64),
       (2*(1/4:ℚ)*firstQ^2 == 1/72),
       (2*(1/2:ℚ)*firstQ^2 == 1/36),
       (qEq 2 2 (qTimes 3 (qTranspose U) U) qId),
       (qEq 3 3 (qTimes 3 (qTranspose Y) Y) (qTimes 2 (qTranspose W) W)),
       (qEq 3 2 (qTimes 3 Y (qTranspose W)) (qTimes 2 U (qDot 3 W))),
       (decide (0 < qDet 2 (qDot 3 W)))]
    let mutationsQ : List Bool :=
      [(G epsQ 0 0 == cutQ epsQ),
       (qEq 2 2 (G epsQ) (qTimes 2 (L epsQ) (L epsQ))),
       (powersQ (4/5) == dualQ (4/5)),
       ((1/8:ℚ) == 1/5),
       (decide (d^4 ≥ d^2*(1/64)^2)),
       ((1/4:ℚ)*firstQ^2 == (1/2:ℚ)*firstQ^2),
       (qEq 3 3 (qTimes 3 (qTranspose wrongQ) wrongQ) (qTimes 2 (qTranspose W) W))]
    baselineQ.all id = true ∧ mutationsQ.length = 7 ∧ mutationsQ.all Bool.not = true) :=
  rfl

theorem spec_gate_sample_prior :
    SpecGate.sample_prior =
    (let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qAll (n m : ℕ) (P : ℕ → ℕ → Bool) := (List.range n).all fun i => (List.range m).all (P i)
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qEq (n m : ℕ) (A B : ℕ → ℕ → ℚ) := qAll n m fun i j => A i j == B i j
    let qChannel (n m : ℕ) (A : ℕ → ℕ → ℚ) := (List.range n).all fun i => (qSum m (A i) == 1) && (List.range m).all fun j => decide (0 ≤ A i j)
    let P := qTable [[1/4,3/4]]
    let t : ℚ := 1/17
    let T := qTable [[1-t,0,t],[0,1-t,t]]
    let O := qTimes 2 P T
    let B := fun j i => P 0 i * T i j / O 0 j
    let errQ := fun i => qSum 2 fun j => |qTimes 3 T B i j - qId i j|
    let tailQ := fun (m : ℕ) (i : ℕ) (R S : ℕ → ℕ → ℚ) =>
      let up := qSum m fun k => (R i k)^2/S 0 k
      decide (up ≤ 1/P 0 i) && (([1/8,1,23] : List ℚ).all fun v =>
        decide (v*v*qSum m (fun k => S 0 k * (R i k/(R i k+v*S 0 k))^2) ≤ up))
    let a : ℚ := 1/8
    let b : ℚ := 8
    let c : ℚ := 4
    let ratioQ := fun (s : ℚ) (m : ℕ) => ((List.range m).map fun j =>
      let z := ((j:ℚ)*2+1)/2; z*z/(z*z+s*s)).prod
    let rare : ℚ := 1/23
    let amp : ℚ := (3/5)^3
    let forwardQ : ℚ := (3/5)^2
    let weakQ : ℚ := 20/101
    let baselineQ : List Bool :=
      [(qChannel 3 2 B),
       (qEq 1 2 (qTimes 3 O B) P),
       (errQ 0 == 3*t/2),
       (errQ 1 == t/2),
       ([0,1].all fun i => tailQ 2 i qId P && tailQ 3 i T O),
       (a*c == b/c^2),
       ((1/4:ℚ)*(1/2)*(1/3) == 1/24),
       (([0,1/3,2] : List ℚ).all fun s => (List.range 8).all fun m => let v := ratioQ s (m+1); decide (0 < v ∧ v ≤ 1/(1+4*s*s)) && ((v == 1) == (s == 0))),
       ((rare*3/5)^2-(rare*9/25)^2 == 144/625*rare^2),
       ((8/5:ℚ)*rare-(32/25:ℚ)*rare == (8/25:ℚ)*rare),
       (forwardQ * (3/5)^4 == amp^2),
       (weakQ^4-weakQ^8 == (weakQ^2-weakQ^4)*(weakQ^2+weakQ^4))]
    let mutationsQ : List Bool :=
      [(max (errQ 0) (errQ 1) == t),
       (decide (1/P 0 0 ≤ 1)),
       (a*c == b/c^4),
       (ratioQ 2 8 == 1),
       (forwardQ == amp)]
    baselineQ.all id = true ∧ mutationsQ.length = 5 ∧ mutationsQ.all Bool.not = true) :=
  rfl

theorem spec_gate_sample_seven_port :
    SpecGate.sample_seven_port =
    (let inputQ : ℚ := (6185/128) / 7^7
    let outputQ : ℚ := 45 / 7^7
    let baselineQ : List Bool :=
      [(inputQ - outputQ == 425/(128*7^7))]
    let mutationsQ : List Bool :=
      [(decide (outputQ ≥ inputQ))]
    baselineQ.all id = true ∧ mutationsQ.length = 1 ∧ mutationsQ.all Bool.not = true) :=
  rfl

theorem spec_gate_grid_series :
    SpecGate.grid_series =
    (let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qTriangle (a b c : ℚ) := qEdge (qEdge (qEdge qId 0 1 a) 1 2 b) 0 2 c
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qSign (g : List ℕ) : ℚ := (-1)^(((List.range g.length).map fun i => ((g.drop (i+1)).filter fun j => decide (j < qIdx g i)).length).sum)
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let qDet (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) qSign
    let qReciprocal (n : ℕ) (A : ℕ → ℕ → ℚ) (lab : List ℕ) (i j : ℕ) := if i < n ∧ j < n then A (qIdx lab i) (qIdx lab j) else 0
    let closedQ := qTriangle (1/8) (1/8) (1/1024)
    let directedQ := qTable [[1,1/8,0],[1/4,1,1/5],[1/10,1/6,1]]
    let listsQ := fun n : ℕ => (List.range n).flatMap fun x => (List.range n).flatMap fun y =>
      (List.range n).map fun z => List.replicate x 0 ++ List.replicate y 1 ++ List.replicate z (2:ℕ)
    let ryserQ := fun (A : ℕ → ℕ → ℚ) (u : List ℕ) =>
      (u.sublists.map fun s => (-1:ℚ)^(u.length-s.length) *
        (u.map fun i => (s.map (A i)).sum).prod).sum
    let coeffQ := fun A (u : List ℕ) =>
      ryserQ A u / (((List.range 3).map fun i => Nat.factorial (u.count i)).prod : ℚ)
    let testQ := fun A (u : List ℕ) =>
      let admissible := (listsQ 2).filter fun s => s.all fun i => u.contains i
      let convolutionQ := (admissible.map fun s =>
        let v := s.foldl (fun l i => l.erase i) u
        (-1:ℚ)^s.length * qDet s.length (qReciprocal s.length A s) * coeffQ A v).sum
      (convolutionQ == if u.isEmpty then 1 else 0) &&
        (ryserQ A u == qPer u.length (qReciprocal u.length A u))
    let checksQ : List Bool :=
      [((listsQ 3).length == 27),
       ((listsQ 3).all (testQ closedQ)),
       ((listsQ 3).all (testQ directedQ))]
    checksQ.all id = true) :=
  rfl

theorem spec_gate_grid_path_coefficients :
    SpecGate.grid_path_coefficients =
    (let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qSign (g : List ℕ) : ℚ := (-1)^(((List.range g.length).map fun i => ((g.drop (i+1)).filter fun j => decide (j < qIdx g i)).length).sum)
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qDet (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) qSign
    let pathsQ := fun n : ℕ => (List.range n).foldl (fun (ps : List (List ℕ)) i =>
      ps.flatMap fun g =>
        let optionsQ := (List.range n).filter fun j =>
          !(g.contains j) && ((i == j) || ((i+1)%n == j) || ((j+1)%n == i))
        optionsQ.map fun j => g ++ [j]) [[]]
    let openQ := fun (n : ℕ) (v : ℚ) (i j : ℕ) =>
      if i = j then v else if i+1 = j ∨ j+1 = i then (v-1)/8 else if i+j+1 = n ∧ (i = 0 ∨ j = 0) then 1 else 0
    let endsQ := fun (n : ℕ) (g : List ℕ) =>
      (if qIdx g 0 = n-1 then 1 else 0) + (if qIdx g (n-1) = 0 then 1 else (0:ℕ))
    let testQ := fun (n : ℕ) (e : ℚ) =>
      let z : ℚ := if e = 1 then 1/3 else 1
      let A := openQ n (1-e*z)
      let co := fun k => qStat A ((pathsQ n).filter fun g => endsQ n g == k) qSign
      let changeQ := fun p : ℚ =>
        let x := -e*z*p/64^n
        co 1 * x + co 2 * x^2
      (co 1 * (-e*z) == -2*(e*z)^n*(1/8)^(n-1)) &&
        (co 2 == -qDet (n-2) (fun i j => A (i+1) (j+1))) &&
        (([-1,1] : List ℚ).all fun p =>
          decide (changeQ p < 0) == decide (p*e^n > 0))
    let permQ := fun n =>
      let A := qEdge (qEdge qId 0 (n-1) 1) 0 1 (1/8)
      let B := fun i j => if i+1 = j ∨ j+1 = i then (1/8:ℚ) else A i j
      qStat B ((pathsQ n).filter fun g => endsQ n g == 1) (fun _ => 1) == 2*(1/8:ℚ)^(n-1)
    let checksQ : List Bool :=
      [([3,4,5,6,7].all fun n => testQ n 1 && testQ n (-1) && permQ n)]
    checksQ.all id = true) :=
  rfl

theorem spec_gate_grid_marked_grid :
    SpecGate.grid_marked_grid =
    (let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let alphabetQ : List ℚ := [1/16,1/8,1/4]
    let gridQ := alphabetQ.flatMap fun a => alphabetQ.flatMap fun b => alphabetQ.map fun c => [a,b,c]
    let testsQ := fun v : List ℚ =>
      let A := fun i j : ℕ =>
        if i = j then (1:ℚ) else if j = (i+1)%3 then v.getD i 0 else v.getD j 0 / 2
      let B := fun i j => if i = j then (1:ℚ) else A i j / 2
      let d := qPer 3 A - qPer 3 B
      let sqQ := fun i j => A i j*A j i
      (List.range 3).all fun i =>
        let j := (i+1)%3
        let k := (i+2)%3
        let gapQ := (A i j - B i j)*(A j i - B j i)
        decide (4*gapQ*sqQ i k*sqQ j k ≤ d^2 ∧
          gapQ*max (sqQ i j) (sqQ i k)*max (sqQ i j) (sqQ j k) ≤ d^2)
    let checksQ : List Bool :=
      [(gridQ.length * 3 == 81),
       (gridQ.all testsQ)]
    checksQ.all id = true) :=
  rfl

theorem spec_gate_grid_port_grid :
    SpecGate.grid_port_grid =
    (let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qTranspose (A : ℕ → ℕ → ℚ) (i j : ℕ) := A j i
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qDot (n : ℕ) (A : ℕ → ℕ → ℚ) := qTimes n A (qTranspose A)
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let cyclesQ := fun g : List ℕ =>
      ((List.range g.length).filter fun i =>
        let orbitQ := (List.range g.length).foldl (fun (j : ℕ × ℕ) _ => let k := qIdx g j.1; (k,min k j.2)) (i,i)
        orbitQ.2 == i).length
    let totalQ := fun n : ℕ => ((qPerms n).map fun g => n^(cyclesQ g)).sum
    let productQ := fun n : ℕ => ((List.range n).map fun k => n+k).prod
    let testQ := fun n : ℕ =>
      let G := qPerms n
      (G.length == Nat.factorial n) && ((G.filter fun g => g == List.range n).length == 1) &&
        (totalQ n == productQ n) &&
        decide (n^n < productQ n ∧ productQ n < Nat.factorial n * n^n) &&
        (if n ≤ 4 then
          (qPer n (qDot n qId) == 1) && (qPer n (fun _ _ => 1) == (Nat.factorial n : ℚ)) &&
          ((G.map fun g => 1/(n:ℚ)^(n-cyclesQ g)).sum == (productQ n : ℚ) / (n:ℚ)^n)
        else true)
    let checksQ : List Bool :=
      [([2,3,4,5,6].all testQ)]
    checksQ.all id = true) :=
  rfl

theorem spec_gate_grid_fold_grid :
    SpecGate.grid_fold_grid =
    (let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let stepQ := fun (k v : ℕ) =>
      let n := 2^k
      let r := n/2
      let u := (v+r)%n
      (u%2 == 1) && ((n-v+r)%n == (n-u)%n)
    let polyQ := fun (x y z : ℚ) =>
      qSum 3 fun a => qSum 3 fun b => (if a = b then (2:ℚ) else -1) *
        (if a = 0 then 1 else x) * (if b = 0 then 1 else y) * (if (a+b)%3 = 0 then 1 else z)
    let cornersQ : List ℚ := [0,1]
    let rowQ := fun x y => decide (polyQ 1 x y ≤ polyQ 0 x y ∧ polyQ x 1 y ≤ polyQ x 0 y ∧
        polyQ x y 1 ≤ polyQ x y 0)
    let checksQ : List Bool :=
      [(cornersQ.all fun x => cornersQ.all (rowQ x)),
       ([2,3,4,5,6,7].all fun k => (List.range (2^(k-1))).all fun v => stepQ k (2*v+1))]
    checksQ.all id = true) :=
  rfl

theorem spec_gate_gaussian_normalization :
    SpecGate.gaussian_normalization =
    (∀ (I : Type) [Fintype I], (∫ x : I → ℂ, Real.exp (-(∑ i, ‖x i‖^2)) / Real.pi ^ Fintype.card I) = 1) :=
  rfl

theorem spec_gate_gaussian_transform_integral :
    SpecGate.gaussian_transform_integral =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (A : Matrix I I ℝ) (b : ℝ) (z : I → ℝ),
    let H := Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(A i j : ℂ)
    let D := Matrix.diagonal (fun i => (Real.sqrt (z i) : ℂ))
    let T := (1 : Matrix I I ℂ) - (b:ℂ) • (D * H * D)
    let y := fun (x : I → ℂ) (i : I) => ‖(cfc Real.sqrt H *ᵥ x) i‖^2
    H.PosSemidef → (∀ i, 0 ≤ z i) → (b = 1 ∨ b = -1) → T.PosDef →
    (∫ x : I → ℂ, (Real.exp (-(∑ i, ‖x i‖^2)) / Real.pi ^ Fintype.card I) *
      Real.exp (b * ∑ i, z i * y x i)) = T.det.re⁻¹) :=
  rfl

theorem spec_gate_gaussian_inverse_integral :
    SpecGate.gaussian_inverse_integral =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (A : Matrix I I ℝ) (s : I → ℝ),
    let H := Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(A i j : ℂ)
    let y := fun (x : I → ℂ) (i : I) => ‖(cfc Real.sqrt H *ᵥ x) i‖^2
    H.PosSemidef → (∀ i, 0 < s i) →
    (∫⁻ x : I → ℂ, ENNReal.ofReal (Real.exp (-(∑ i, ‖x i‖^2)) / Real.pi ^ Fintype.card I) *
      (ENNReal.ofReal (∏ i, y x i ^ s i))⁻¹) =
    ∫⁻ z in {z : I → ℝ | ∀ i, 0 < z i}, ENNReal.ofReal
      (let D := Matrix.diagonal (fun i => (Real.sqrt (z i) : ℂ))
       let T := (1 : Matrix I I ℂ) - ((-1:ℝ):ℂ) • (D * H * D)
       T.det.re⁻¹ * ∏ i, z i ^ (s i-1) / Real.Gamma (s i))) :=
  rfl

theorem spec_gate_gaussian_wick_integral :
    SpecGate.gaussian_wick_integral =
    (∀ (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (f : J → I) (H : Matrix I I ℂ), H.PosSemidef →
    ((∫ x : I → ℂ, (Real.exp (-(∑ i, ‖x i‖^2)) / Real.pi ^ Fintype.card I) *
      ∏ j, ‖(cfc Real.sqrt H *ᵥ x) (f j)‖^2 : ℝ) : ℂ) =
      (H.submatrix f f).permanent) :=
  rfl

theorem spec_gate_prior_deficit_estimate :
    SpecGate.prior_deficit_estimate =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (p : I → ℝ) (a : ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 → a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, 0 < p i) → (∑ i, p i) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    let c := Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2)
    let d₀ := c * ∑ i, ∑ k ∈ univ.erase i, Real.sqrt (p i * p k) *
      Real.sqrt (min (C i k-B i k) (C k i-B k i))
    d₀ ≤ c * (((Fintype.card I).choose 2 : ℝ) ^ (3/4:ℝ) *
      (C.permanent - B.permanent) ^ (1/4:ℝ))) :=
  rfl

theorem spec_gate_prescribed_petz_constant :
    SpecGate.prescribed_petz_constant =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (x₀ : X) (_j : I × Y) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (p : I → ℝ) (a : ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 → a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, 0 < p i) → (∑ i, p i) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    let c := Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2)
    let d₀ := c * ∑ i, ∑ k ∈ univ.erase i, Real.sqrt (p i * p k) *
      Real.sqrt (min (C i k-B i k) (C k i-B k i))
    let τ := ∑ i, (p i : ℂ) • ρ i
    let S := ∑ e, V e * τ * (V e)ᴴ
    let L := cfc (fun u : ℝ => (Real.sqrt u)⁻¹) S
    let G : Matrix (E × X) Y ℂ := Matrix.of fun u y => (cfc Real.sqrt τ * (V u.1)ᴴ * L) u.2 y
    let R : E ⊕ Y → Matrix X Y ℂ := Sum.elim (fun e => Matrix.of fun k y => G (e,k) y)
      (fun y => Matrix.single x₀ y (1 : ℂ) * (1-Gᴴ*G))
    let d := fun Z : Matrix X X ℂ => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    let u := fun t : ℝ => if h : τ.PosSemidef then
      let W := h.isHermitian.eigenvectorUnitary.val
      W * Matrix.diagonal (fun i => Complex.exp
        ((↑(t * Real.log (h.isHermitian.eigenvalues i)) : ℂ) * Complex.I)) * Wᴴ else 1
    let v := fun t : ℝ => if h : S.PosSemidef then
      let W := h.isHermitian.eigenvectorUnitary.val
      W * Matrix.diagonal (fun i => Complex.exp
        ((↑(t * Real.log (h.isHermitian.eigenvalues i)) : ℂ) * Complex.I)) * Wᴴ else 1
    let P := fun t e => u (-t) * R e * v t
    let b := fun i => 4 * (8 * min 1 (Real.sqrt (2*d₀) * (1+(Real.sqrt (p i))⁻¹)) /
      (Real.pi^2*Real.sqrt (p i))) ^ (1/3:ℝ)
    (∀ t, (∑ e, (P t e)ᴴ * P t e) = 1) ∧ ∀ i,
      (∀ t, d ((∑ e, P t e * σ i * (P t e)ᴴ) - ρ i) ≤ Real.cosh (Real.pi*t) * b i) ∧
      d ((Matrix.of fun k l => ∫ t : ℝ, (((Real.pi / 2 / Real.cosh (Real.pi*t)^2 : ℝ)) : ℂ) *
        (∑ e, P t e * σ i * (P t e)ᴴ) k l) - ρ i) ≤ Real.pi / 2 * b i) :=
  rfl

theorem spec_gate_root_fidelity_affinity :
    SpecGate.root_fidelity_affinity =
    (∀ (X : Type) [Fintype X] [DecidableEq X] (A B : Matrix X X ℂ),
    A.PosSemidef → B.PosSemidef → A.trace = 1 → B.trace = 1 →
    let d := fun Z : Matrix X X ℂ => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    d (cfc Real.sqrt A * cfc Real.sqrt B) ^ 2 ≤
      (cfc (fun u : ℝ => u ^ (1/2:ℝ)) A * cfc (fun v : ℝ => v ^ (1-(1/2:ℝ))) B).trace.re) :=
  rfl

theorem spec_gate_negative_unphased_criterion :
    SpecGate.negative_unphased_criterion =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (G : SimpleGraph I),
    (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ (-1:ℝ)^c.support.card *
        (∏ i ∈ c.support, if G.Adj i (c i) then (1:ℂ) else 0).re) ↔ G.IsBipartite) :=
  rfl

theorem spec_gate_mixed_photon_law :
    SpecGate.mixed_photon_law =
    (∀ (I X : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    (ρ : I → Matrix X X ℂ), (∀ i, (ρ i).PosSemidef) → ∀ u : I → ℂ, (∀ i, Complex.normSq (u i) = 1 / Fintype.card I) →
    let m := fun g : Perm I => ∑ w : I → X, ∏ i, ρ i (w (g⁻¹ i)) (w i)
    let V := fun (x : I → X) i y => cfc Real.sqrt (ρ i) y (x i)
    let M := fun (x : I → X) => Matrix.of fun i j => ∑ y, star (V x i y) * V x j y
    let P := fun g : Perm I => Matrix.of fun (x y : I → X) =>
      if (fun i => x (g⁻¹ i)) = y then (1:ℂ) else 0
    let T := Matrix.of fun (x y : I → X) => ∏ i, ρ i (x i) (y i)
    (∑ x, (∑ g : Perm I, ∑ h : Perm I, ∏ j, star (u (g j)) * u (h j) * M x (g j) (h j)) /
      ((Fintype.card I).factorial : ℂ)) = (∑ g, m g) / (Fintype.card I : ℂ)^Fintype.card I ∧
    ∀ g, (P g * T).trace = m g) :=
  rfl

theorem spec_gate_mixed_photon_bounds :
    SpecGate.mixed_photon_bounds =
    (∀ (I X : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    (ρ : I → Matrix X X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) →
    let m := fun g : Perm I => ∑ w : I → X, ∏ i, ρ i (w (g⁻¹ i)) (w i)
    let d := fun Z : Matrix X X ℂ => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    let F := Matrix.of fun i j => d (cfc Real.sqrt (ρ i) * cfc Real.sqrt (ρ j))
    let K := Matrix.of fun i j => Real.sqrt ((cfc (fun u : ℝ => u ^ (1/2:ℝ)) (ρ i) *
      cfc (fun v : ℝ => v ^ (1-(1/2:ℝ))) (ρ j)).trace.re)
    1 ≤ (∑ g, m g).re ∧ (∑ g, m g).re ≤ F.permanent ∧
      F.permanent ≤ K.permanent ∧ K.permanent ≤ (Fintype.card I).factorial) :=
  rfl

theorem spec_gate_entries_iff_common_recovery :
    SpecGate.entries_iff_common_recovery =
    (∀ (I X Y E : Type) [Fintype I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] (_x : X) (ρ : I → Matrix X X ℂ)
    (V : E → Matrix Y X ℂ) (a : ℝ), a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, (ρ i).PosSemidef) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    (B = C ↔ ∃ R : E ⊕ Y → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧
    ∀ i, (∑ e, R e * σ i * (R e)ᴴ) = ρ i)) :=
  rfl

theorem spec_gate_singleton_recovery :
    SpecGate.singleton_recovery =
    (∀ (I X Y E : Type) [Fintype I] [Subsingleton I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] (_x : X) (ρ : I → Matrix X X ℂ)
    (V : E → Matrix Y X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    ∃ R : E ⊕ Y → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧
    ∀ i, (∑ e, R e * σ i * (R e)ᴴ) = ρ i) :=
  rfl

theorem spec_gate_classical_posterior_control :
    SpecGate.classical_posterior_control =
    (∀ (I X Y : Type) [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
    (P : Matrix I X ℝ) (T : Matrix X Y ℝ) (w : I → ℝ) (c : I) (a : ℝ),
    0 < a → a < 1 → (∀ i, 0 < w i) → (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
    let O := P*T
    let R := Matrix.of fun y x => ∑ j,
      (if (∑ k, w k * O k y) = 0 then (@ite _ (j = c) (Classical.propDecidable _) 1 0)
        else w j * O j y / (∑ k, w k * O k y)) *
      (if O j y = 0 then P j x else P j x * T x y / O j y)
    let B := Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a))
    let C := Matrix.of (fun i j => ∑ x, O i x ^ a * O j x ^ (1-a))
    (∀ i, (∀ x, 0 ≤ R i x) ∧ ∑ x, R i x = 1) ∧ (C = B → P*T*R = P) ∧
      ∀ i, w i * min a (1-a) * (∑ x, |P i x - (P*T*R) i x|)^2 ≤
        ((Fintype.card I - 1 : ℕ) : ℝ) *
          ∑ j ∈ univ.erase i, 4*w j * (C i j * C j i - B i j * B j i)) :=
  rfl

theorem spec_gate_complete_support_transitivity :
    SpecGate.complete_support_transitivity =
    (∀ (I : Type) (H : Subgroup (Perm I)),
    (∀ i j : I, (∃ g : H, g.val i = j ∧ ∀ k, k ≠ g.val k →
        ¬((k = i ∧ g.val k = j) ∨ (k = j ∧ g.val k = i)) → k ≠ g.val k)) ↔
      ∀ i j : I, ∃ g : H, g.val i = j) :=
  rfl

theorem spec_gate_group_character_counts :
    SpecGate.group_character_counts =
    (let count := fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))),
    Nat.card (Σ H : Subgroup (Perm (Fin n)), {χ : H → ℂ // ∃ m : ℕ, 0 < m ∧
        ∃ U : H →* unitary (Matrix (Fin m) (Fin m) ℂ),
          (∀ W : Submodule ℂ (Fin m → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
          (fun g => (U g).val.trace / (Fintype.card (Fin m) : ℂ)) = χ}))
    count 1 = (1,1) ∧ count 2 = (2,3) ∧ count 3 = (6,13) ∧
      count 4 = (30,95) ∧ count 5 = (156,617)) :=
  rfl

theorem spec_gate_group_character_totals :
    SpecGate.group_character_totals =
    (let count := fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))),
    Nat.card (Σ H : Subgroup (Perm (Fin n)), {χ : H → ℂ // ∃ m : ℕ, 0 < m ∧
        ∃ U : H →* unitary (Matrix (Fin m) (Fin m) ℂ),
          (∀ W : Submodule ℂ (Fin m → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
          (fun g => (U g).val.trace / (Fintype.card (Fin m) : ℂ)) = χ}))
    ((count 1).1+(count 2).1+(count 3).1+
      (count 4).1+(count 5).1 = 195) ∧
    ((count 1).2+(count 2).2+(count 3).2+
      (count 4).2+(count 5).2 = 729)) :=
  rfl

theorem spec_gate_quantum_orbit_rows :
    SpecGate.quantum_orbit_rows =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ) (D : I → I → Prop) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i j, i ≠ j → ∃ k : H, (∀ g, c (k*g*k⁻¹) = c g) ∧
      (D (k.val i) (k.val j) ∨ (a = 1/2 ∧ D (k.val j) (k.val i)))) →
    let L := fun M : Matrix I I ℝ => ∑ g : H, c g * ∏ i, M i (g.val i)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    L (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)) ≤ L (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re))) ↔
    ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (l : ℕ), 1 ≤ l →
    ∀ m : ℕ, 1 ≤ m → ∀ (u v : I × X × X × Bool → ℕ) (i j : I), i ≠ j → D i j →
    let S := Set.Icc (fun _ : I × X × X × Bool => (-1:ℝ)) (fun _ => 1)
    let w := fun x : I × X × X × Bool → ℝ => ∏ k, (1+x k)^(u k)*(1-x k)^(v k)
    let R := fun (t : ℝ) (n : ℕ) => ∏ k ∈ range n, (1-t/((k:ℝ)+1))
    let P := fun (t : ℝ) (A : Matrix X X ℂ) => ∑ k ∈ range m,
      (↑(R t k*t/((k:ℝ)+1) : ℝ) : ℂ) • (1-(1-A)^(k+1))
    let f := fun x : I × X × X × Bool → ℝ =>
      let W := fun i : I => Matrix.of fun j k : X => (↑((2*(Fintype.card X:ℝ))⁻¹) : ℂ) *
        ((x (i,j,k,false):ℂ) + (x (i,j,k,true):ℂ)*Complex.I)
      let A := fun i => (↑(∑ k ∈ range l, (1-((W i)ᴴ * W i).trace.re)^k : ℝ) : ℂ) • (W i*(W i)ᴴ)
      let B := Matrix.of fun i j => if i = j then (1:ℝ) else
        (P a (A i) * P (1-a) (A j)).trace.re
      let p := fun i j : I => ∑ g : H, if g.val i = j then
        c g * ∏ k ∈ univ.erase i, B k (g.val k) else 0
      if a = 1/2 then p i j + p j i else p i j
    (∫ x in S, w x * f x)/(∫ x in S, w x) ≤
      2*Fintype.card I*(∑ g, |c g|)*(Fintype.card X * (R a m+R (1-a) m)))) :=
  rfl

theorem spec_gate_classical_orbit_rows :
    SpecGate.classical_orbit_rows =
    (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (H : Subgroup (Perm I)) (c : H → ℝ) (D : I → I → Prop) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i j, i ≠ j → ∃ k : H, (∀ g, c (k*g*k⁻¹) = c g) ∧
      (D (k.val i) (k.val j) ∨ (a = 1/2 ∧ D (k.val j) (k.val i)))) →
    let L := fun M : Matrix I I ℝ => ∑ g : H, c g * ∏ i, M i (g.val i)
    ((∀ (X Y : Type) [Fintype X] [Fintype Y] (P : Matrix I X ℝ) (T : Matrix X Y ℝ),
      (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
      L (Matrix.of fun i j => ∑ x, (P*T) i x ^ a * (P*T) j x ^ (1-a)) ≤ L (Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a)))) ↔
    let X := Fin (if a = 1/2 then (Fintype.card I + 1).choose 2 else Fintype.card I ^ 2)
    ∀ l : ℕ, 1 ≤ l →
    ∀ m : ℕ, 1 ≤ m → ∀ (u v : I × X × Bool → ℕ) (i j : I), i ≠ j → D i j →
    let S := Set.Icc (fun _ : I × X × Bool => (-1:ℝ)) (fun _ => 1)
    let w := fun x : I × X × Bool → ℝ => ∏ k, (1+x k)^(u k)*(1-x k)^(v k)
    let R := fun (t : ℝ) (n : ℕ) => ∏ k ∈ range n, (1-t/((k:ℝ)+1))
    let P := fun (t : ℝ) (A : Matrix X X ℂ) => ∑ k ∈ range m,
      (↑(R t k*t/((k:ℝ)+1) : ℝ) : ℂ) • (1-(1-A)^(k+1))
    let f := fun x : I × X × Bool → ℝ =>
      let x := fun p : I × X × X × Bool =>
        if p.2.1 = p.2.2.1 then x (p.1,p.2.1,p.2.2.2) else 0
      let W := fun i : I => Matrix.of fun j k : X => (↑((2*(Fintype.card X:ℝ))⁻¹) : ℂ) *
        ((x (i,j,k,false):ℂ) + (x (i,j,k,true):ℂ)*Complex.I)
      let A := fun i => (↑(∑ k ∈ range l, (1-((W i)ᴴ * W i).trace.re)^k : ℝ) : ℂ) • (W i*(W i)ᴴ)
      let B := Matrix.of fun i j => if i = j then (1:ℝ) else
        (P a (A i) * P (1-a) (A j)).trace.re
      let p := fun i j : I => ∑ g : H, if g.val i = j then
        c g * ∏ k ∈ univ.erase i, B k (g.val k) else 0
      if a = 1/2 then p i j + p j i else p i j
    (∫ x in S, w x * f x)/(∫ x in S, w x) ≤
      2*Fintype.card I*(∑ g, |c g|)*(Fintype.card X * (R a m+R (1-a) m)))) :=
  rfl

theorem spec_gate_fidelity_orbit_rows :
    SpecGate.fidelity_orbit_rows =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ) (D : I → I → Prop),
    (∀ i j, i ≠ j → ∃ k : H, (∀ g, c (k*g*k⁻¹) = c g) ∧
      (D (k.val i) (k.val j) ∨ ((1/2:ℝ) = 1/2 ∧ D (k.val j) (k.val i)))) →
    let L := fun M : Matrix I I ℝ => ∑ g : H, c g * ∏ i, M i (g.val i)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    L (Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix Y Y ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (σ i) * cfc Real.sqrt (σ j)) * U).trace.re|})) ≤ L (Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (ρ i) * cfc Real.sqrt (ρ j)) * U).trace.re|}))) ↔
    ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (l : ℕ), 1 ≤ l →
    ∀ m : ℕ, 1 ≤ m → ∀ (u v : I × X × X × Bool → ℕ) (i j : I), i ≠ j → D i j →
    let S := Set.Icc (fun _ : I × X × X × Bool => (-1:ℝ)) (fun _ => 1)
    let w := fun x : I × X × X × Bool → ℝ => ∏ k, (1+x k)^(u k)*(1-x k)^(v k)
    let R := fun (t : ℝ) (n : ℕ) => ∏ k ∈ range n, (1-t/((k:ℝ)+1))
    let P := fun (t : ℝ) (A : Matrix X X ℂ) => ∑ k ∈ range m,
      (↑(R t k*t/((k:ℝ)+1) : ℝ) : ℂ) • (1-(1-A)^(k+1))
    let f := fun x : I × X × X × Bool → ℝ =>
      let W := fun i : I => Matrix.of fun j k : X => (↑((2*(Fintype.card X:ℝ))⁻¹) : ℂ) *
        ((x (i,j,k,false):ℂ) + (x (i,j,k,true):ℂ)*Complex.I)
      let A := fun i => (↑(∑ k ∈ range l, (1-((W i)ᴴ * W i).trace.re)^k : ℝ) : ℂ) • (W i*(W i)ᴴ)
      let B := Matrix.of fun i j => if i = j then (1:ℝ) else
        (P (1/2) (A i*A j)).trace.re
      let p := fun i j : I => ∑ g : H, if g.val i = j then
        c g * ∏ k ∈ univ.erase i, B k (g.val k) else 0
      if (1/2:ℝ) = 1/2 then p i j + p j i else p i j
    (∫ x in S, w x * f x)/(∫ x in S, w x) ≤
      2*Fintype.card I*(∑ g, |c g|)*(Fintype.card X * R (1/2) m))) :=
  rfl

theorem spec_gate_photon_factorial_moments :
    SpecGate.photon_factorial_moments =
    (∀ (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (f : J → I) (H : Matrix I I ℂ), H.PosSemidef →
    ((∫ x : I → ℂ, (Real.exp (-(∑ i, ‖x i‖^2)) / Real.pi ^ Fintype.card I) *
      (∫ n : I → ℕ, (∏ i, Real.exp (-(‖(cfc Real.sqrt H *ᵥ x) i‖^2)) *
        ((‖(cfc Real.sqrt H *ᵥ x) i‖^2)^(n i) / (Nat.factorial (n i) : ℝ))) *
        (∏ i, ((n i).descFactorial (Fintype.card {j // f j = i}) : ℝ)) ∂MeasureTheory.Measure.pi
          (fun _ : I => (MeasureTheory.Measure.count : MeasureTheory.Measure ℕ))) : ℝ) : ℂ) =
      (H.submatrix f f).permanent) :=
  rfl

theorem spec_gate_photon_generating_function :
    SpecGate.photon_generating_function =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (A : Matrix I I ℝ) (b : ℝ) (z : I → ℝ),
    let H := Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(A i j : ℂ)
    let D := Matrix.diagonal (fun i => (Real.sqrt (z i) : ℂ))
    let T := (1 : Matrix I I ℂ) - (b:ℂ) • (D * H * D)
    let y := fun (x : I → ℂ) (i : I) => ‖(cfc Real.sqrt H *ᵥ x) i‖^2
    H.PosSemidef → (∀ i, 0 ≤ z i) → (b = 1 ∨ b = -1) → T.PosDef →
    (∫ x : I → ℂ, (Real.exp (-(∑ i, ‖x i‖^2)) / Real.pi ^ Fintype.card I) *
      (∫ n : I → ℕ, (∏ i, Real.exp (-(y x i)) *
        ((y x i)^(n i) / (Nat.factorial (n i) : ℝ))) *
        (∏ i, (1+b*z i)^(n i)) ∂MeasureTheory.Measure.pi
          (fun _ : I => (MeasureTheory.Measure.count : MeasureTheory.Measure ℕ)))) = T.det.re⁻¹) :=
  rfl

theorem spec_gate_faithful_ordered_gap :
    SpecGate.faithful_ordered_gap =
    (∀ a g C : ℝ, a ∈ Set.Ioo (0:ℝ) 1 → 1/4 < g → 0 ≤ C →
    ∃ (ρ : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) (b δ : ℝ),
      (∀ i, (ρ i).PosSemidef) ∧ (∀ i, (ρ i).trace = 1) ∧
      let V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ :=
        ![!![1,0,0,0; 0,0,0,0; 0,1,0,0],!![0,0,0,0; 0,0,1,0; 0,0,0,1]]
      (∑ e, (V e)ᴴ * V e) = 1 ∧ 0 < b ∧ 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ →
      let η := fun i => ((1-t:ℝ):ℂ) • ρ i + (t:ℂ) •
      (Matrix.diagonal (fun _ : Fin 4 => ((1/4:ℝ):ℂ)))
    let σ := fun i => ∑ e, V e * η i * (V e)ᴴ
    (∀ i, (η i).PosDef) ∧ (∀ i, (η i).trace = 1) ∧
    (∀ i j, (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)) i j - (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (η i) * cfc (fun v : ℝ => v ^ (1-a)) (η j)).trace.re)) i j ≤ b) ∧
      ∀ (F : Type) [Fintype F] (R : F → Matrix (Fin 4) (Fin 3) ℂ), (∑ e, (R e)ᴴ * R e) = 1 → ∃ i,
      let d := fun Z : Matrix (Fin 4) (Fin 4) ℂ => sSup {r : ℝ | ∃ U : Matrix (Fin 4) (Fin 4) ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
      C * b^g < d ((∑ e, R e * σ i * (R e)ᴴ) - η i)) :=
  rfl

theorem spec_gate_interior_spectral_radius :
    SpecGate.interior_spectral_radius =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (B : Matrix I I ℝ),
    (∀ i j, 0 ≤ B i j) → (spectralRadius ℂ (B.map Complex.ofRealHom) < 1 ↔
      ∃ v : I → ℝ, (∀ i, 0 < v i) ∧ ∀ i, (∑ j, B i j * v j) < v i)) :=
  rfl

theorem spec_gate_one_point_recovery :
    SpecGate.one_point_recovery =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ),
    (∀ i, (ρ i).PosSemidef) → a ∈ Set.Ioo (0:ℝ) 1 → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    ((∃ z : I → ℝ, (∀ i, 0 < z i) ∧
      spectralRadius ℂ ((Matrix.diagonal z * B).map Complex.ofRealHom) < 1 ∧
      spectralRadius ℂ ((Matrix.diagonal z * C).map Complex.ofRealHom) < 1 ∧
      (1 - Matrix.diagonal z * B).det⁻¹ = (1 - Matrix.diagonal z * C).det⁻¹) ↔
    ∃ R : E ⊕ Y → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧
    ∀ i, (∑ e, R e * σ i * (R e)ᴴ) = ρ i)) :=
  rfl

theorem spec_gate_logarithmic_bound :
    SpecGate.logarithmic_bound =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (M N : Matrix I I ℝ),
    (∀ i j, 0 ≤ M i j) → (∀ i, M i i = 1) → (∀ i j, M i j ≤ N i j) → (∀ i j, N i j ≤ 1) →
    let l := Real.log (N.permanent / M.permanent)
    1 ≤ M.permanent ∧ M.permanent ≤ N.permanent ∧
    N.permanent ≤ (Fintype.card I).factorial ∧
    N.permanent - M.permanent ≤ (Fintype.card I).factorial * (1 - Real.exp (-l))) :=
  rfl

theorem spec_gate_simultaneous_weighted_cap :
    SpecGate.simultaneous_weighted_cap =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (_j : I × Y) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ) (p : I → ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, 0 < p i) → (∑ i, p i) = 1 → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    let c := Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2)
    let d := fun Z : Matrix X X ℂ => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    ∃ R : (Unit ⊕ Y) × (E ⊕ (I × Y)) → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧
      ∑ i, p i * d ((∑ e, R e * σ i * (R e)ᴴ) - ρ i)^2 ≤
      min 4 (4 * c * ∑ i, ∑ k ∈ univ.erase i, Real.sqrt (p i * p k) *
        Real.sqrt (min (C i k - B i k) (C k i - B k i)))) :=
  rfl

theorem spec_gate_fidelity_preserving_readout :
    SpecGate.fidelity_preserving_readout =
    (∀ m : ℕ,
    let X := Fin m → Fin 2
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![1,0; 3/5,4/5]
    let u := fun i x : X => ∏ k, W (i k) (x k)
    let ρ : X → Matrix X X ℂ := fun i => Matrix.of fun x y => ((u i x * u i y : ℝ) : ℂ)
    let V := fun x : X => (Matrix.single x x 1 : Matrix X X ℂ)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let d := fun Z : Matrix X X ℂ => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    let F := fun τ : X → Matrix X X ℂ => Matrix.of fun i j => d (cfc Real.sqrt (τ i) * cfc Real.sqrt (τ j))
    (∀ i, (ρ i).PosSemidef) ∧ (∀ i, (ρ i).trace = 1) ∧ (∑ e, (V e)ᴴ * V e) = 1 ∧
    F ρ = F σ ∧ (F ρ).permanent = (F σ).permanent ∧
    ∀ (E : Type) [Fintype E] (R : E → Matrix X X ℂ), (∑ e, (R e)ᴴ * R e) = 1 →
      ∃ i, 2*(1-(1-17/25*(144/1156):ℝ)^m) ≤ d ((∑ e, R e * σ i * (R e)ᴴ) - ρ i)) :=
  rfl

theorem spec_gate_readout_threshold :
    SpecGate.readout_threshold =
    (let r := (1-17/25*(144/1156):ℝ)
    (1.99:ℝ) < 2*(1-r^80) ∧
    Filter.Tendsto (fun m : ℕ => 2*(1-r^m)) Filter.atTop (nhds 2)) :=
  rfl

theorem spec_gate_pure_output_criterion :
    SpecGate.pure_output_criterion =
    (∀ (I X Y : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (_y : Y) (P : I → Matrix X Unit ℂ) (Q : I → Matrix Y Unit ℂ),
    (∀ i, (P i)ᴴ * P i = 1) → (∀ i, (Q i)ᴴ * Q i = 1) →
    let U := Matrix.of fun (x : X) (i : I) => P i x ()
    let W := Matrix.of fun (y : Y) (i : I) => Q i y ()
    let M := Uᴴ * U
    let N := Wᴴ * W
    ((∃ (F : Type) (iF : Fintype F), letI : Fintype F := iF; ∃ V : F → Matrix Y X ℂ, (∑ e, (V e)ᴴ * V e) = 1 ∧
      ∀ i, (∑ e, V e * (P i*(P i)ᴴ) * (V e)ᴴ) = Q i*(Q i)ᴴ) ↔
    (∃ (F : Type) (iF : Fintype F), letI : Fintype F := iF; ∃ w : I → F → ℂ,
      (∀ i, (∑ e, star (w i e) * w i e) = 1) ∧
      ∀ i j, M i j = (∑ e, star (w i e) * w j e) * N i j))) :=
  rfl

theorem spec_gate_nonnegative_output_growth :
    SpecGate.nonnegative_output_growth =
    (∀ (I X Y : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (E : Type) [Fintype E] (P : I → Matrix X Unit ℂ) (Q : I → Matrix Y Unit ℂ) (V : E → Matrix Y X ℂ),
    (∀ i, (P i)ᴴ * P i = 1) → (∀ i, (Q i)ᴴ * Q i = 1) →
    (∑ e, (V e)ᴴ * V e) = 1 → (∀ i, (∑ e, V e * (P i*(P i)ᴴ) * (V e)ᴴ) = Q i*(Q i)ᴴ) →
    let U := Matrix.of fun (x : X) (i : I) => P i x ()
    let W := Matrix.of fun (y : Y) (i : I) => Q i y ()
    let M := Uᴴ * U
    let N := Wᴴ * W
    (∀ g : Perm I, 0 ≤ ∏ i, N i (g i)) →
    ∀ u : I → ℂ,
    let p := fun A : Matrix I I ℂ =>
      (∑ g : Perm I, ∑ h : Perm I, ∏ j, star (u (g j))*u (h j)*A (g j) (h j)) /
        ((Fintype.card I).factorial : ℂ)
    (p M).re ≤ (p N).re) :=
  rfl

theorem spec_gate_seven_state_channel :
    SpecGate.seven_state_channel =
    (∀ z : ℂ, IsPrimitiveRoot z 5 →
    let s := fun i : Fin 7 => if i.val < 2 then (1:ℂ) else ((Real.sqrt 2 : ℝ):ℂ)⁻¹
    let v := fun i : Fin 7 =>
      ![s i * (![1,0,1,1,1,1,1] : Fin 7 → ℂ) i,
        s i * (![0,1,1,z,z^2,z^3,z^4] : Fin 7 → ℂ) i]
    let w := fun (i : Fin 7) (k : Fin 2 × Fin 2) => v i k.1 * star (v i k.2)
    let A := Matrix.of fun i j => ∑ k, star (v i k)*v j k
    let B := Matrix.of fun i j => ∑ k, star (w i k)*w j k
    (∀ i, A i i = 1) ∧ (∀ i, B i i = 1) ∧
    ∃ V : Fin 2 ⊕ (Fin 2 × Fin 2) → Matrix (Fin 2) (Fin 2 × Fin 2) ℂ, (∑ e, (V e)ᴴ * V e) = 1 ∧
      ∀ i,
        let P := Matrix.of fun (k : Fin 2 × Fin 2) (_j : Unit) => w i k
        let Q := Matrix.of fun (k : Fin 2) (_j : Unit) => v i k
        (∑ e, V e * (P * Pᴴ) * (V e)ᴴ) = Q * Qᴴ) :=
  rfl

theorem spec_gate_intensity_transform_criterion :
    SpecGate.intensity_transform_criterion =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (b : ℝ),
    u.IsHermitian → (b = 1 ∨ b = -1) → ((∀ z : I → ℝ, (∀ i, 0 < z i) →
    ∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let a := (1/2:ℝ)
    let A := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let H := fun M : Matrix I I ℝ => Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(M i j : ℂ)
    let D := Matrix.diagonal (fun i => (Real.sqrt (z i) : ℂ))
    let T := fun M : Matrix I I ℝ => (1 : Matrix I I ℂ) - (b:ℂ) • (D * H M * D)
    let L := fun M : Matrix I I ℝ =>
      ∫ x : I → ℂ, (Real.exp (-(∑ i, ‖x i‖^2)) / Real.pi ^ Fintype.card I) *
        Real.exp (b * ∑ i, z i * ‖(cfc Real.sqrt (H M) *ᵥ x) i‖^2)
    (H A).PosSemidef → (H B).PosSemidef →
    (T A).PosDef → (T B).PosDef → L A ≤ L B) ↔
    (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ b ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re))) :=
  rfl

theorem spec_gate_intensity_moment_criterion :
    SpecGate.intensity_moment_criterion =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ),
    u.IsHermitian → ((∀ (J : Type) [Fintype J] [DecidableEq J] (f : J → I),
    ∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let a := (1/2:ℝ)
    let A := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let H := fun M : Matrix I I ℝ => Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(M i j : ℂ)
    let L := fun M : Matrix I I ℝ =>
      ∫ x : I → ℂ, (Real.exp (-(∑ i, ‖x i‖^2)) / Real.pi ^ Fintype.card I) *
        ∏ j, ‖(cfc Real.sqrt (H M) *ᵥ x) (f j)‖^2
    (H A).PosSemidef → (H B).PosSemidef →
    L A ≤ L B) ↔
    (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ (1:ℝ) ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re))) :=
  rfl

theorem spec_gate_intensity_inverse_criterion :
    SpecGate.intensity_inverse_criterion =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (s : I → ℝ),
    u.IsHermitian → (∀ i, s i ∈ Set.Ioo (0:ℝ) 1) → ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let a := (1/2:ℝ)
    let A := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let H := fun M : Matrix I I ℝ => Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(M i j : ℂ)
    let W := fun M : Matrix I I ℝ =>
      ∫⁻ x : I → ℂ, ENNReal.ofReal (Real.exp (-(∑ i, ‖x i‖^2)) / Real.pi ^ Fintype.card I) *
        (ENNReal.ofReal (∏ i, (‖(cfc Real.sqrt (H M) *ᵥ x) i‖^2) ^ s i))⁻¹
    (H A).PosSemidef → (H B).PosSemidef → W A ≤ W B) ↔
    (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ (-1:ℝ) ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re))) :=
  rfl

theorem spec_gate_resolvent_constant :
    SpecGate.resolvent_constant =
    (∀ a : ℝ, a ∈ Set.Ioo (0:ℝ) 1 →
    let c := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), t ^ (-b) / (1+t)
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    0 < c a ∧ c (1/2) = Real.pi ∧ c a = c (1-a) ∧
    Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2) =
      Real.sqrt (c a * (1/a + 1/(1-a))) / c (1/2)) :=
  rfl

theorem verified_bundle :
(((((((    (SpecGate.petz_data_processing ∧ (SpecGate.petz_data_processing =
    (∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (A B : Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ),
    A.PosSemidef → B.PosSemidef → (∑ e, (V e)ᴴ * V e) = 1 → a ∈ Set.Ioo (0:ℝ) 1 →
    let Φ := fun Z : Matrix X X ℂ => ∑ e, V e * Z * (V e)ᴴ
    (cfc (fun u : ℝ => u ^ a) (A) * cfc (fun v : ℝ => v ^ (1-a)) (B)).trace.re ≤
      (cfc (fun u : ℝ => u ^ a) (Φ A) * cfc (fun v : ℝ => v ^ (1-a)) (Φ B)).trace.re))) ∧
    (SpecGate.petz_root_transfer ∧ (SpecGate.petz_root_transfer =
    (∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (A B : Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ),
    A.PosSemidef → B.PosSemidef → (∑ e, (V e)ᴴ * V e) = 1 → a ∈ Set.Ioo (0:ℝ) 1 →
    let Φ := fun Z : Matrix X X ℂ => ∑ e, V e * Z * (V e)ᴴ
    (cfc (fun u : ℝ => u ^ a) (A) * cfc (fun v : ℝ => v ^ (1-a)) (B)).trace.re =
      (cfc (fun u : ℝ => u ^ a) (Φ A) * cfc (fun v : ℝ => v ^ (1-a)) (Φ B)).trace.re →
    cfc Real.sqrt (Φ A) * cfc Real.sqrt (Φ B) = Φ (cfc Real.sqrt A * cfc Real.sqrt B))))) ∧
(    (SpecGate.overlap_permanent_monotone ∧ (SpecGate.overlap_permanent_monotone =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ), a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, (ρ i).PosSemidef) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    B.permanent ≤ C.permanent))) ∧
    (SpecGate.exact_repeated_permanent ∧ (SpecGate.exact_repeated_permanent =
    (∀ (I X Y E : Type) [Fintype I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] (J : Type) [Fintype J] [DecidableEq J]
    (s : J → I) (_x : X) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ),
    Function.Surjective s → a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    ((B.submatrix s s).permanent = (C.submatrix s s).permanent ↔
    ∃ R : E ⊕ Y → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧
    ∀ i, (∑ e, R e * σ i * (R e)ᴴ) = ρ i)))))) ∧
((    (SpecGate.mixture_petz_at_equality ∧ (SpecGate.mixture_petz_at_equality =
    (∀ (I X Y E : Type) [Fintype I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (p : I → ℝ) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 → (∀ i, (ρ i).PosSemidef) → (∀ i, 0 < p i) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let τ := ∑ i, (p i : ℂ) • ρ i
    let S := ∑ e, V e * τ * (V e)ᴴ
    let L := cfc (fun u : ℝ => (Real.sqrt u)⁻¹) S
    B = C → ∀ i, cfc Real.sqrt τ * (∑ e, (V e)ᴴ * (L * σ i * L) * V e) * cfc Real.sqrt τ = ρ i))) ∧
    (SpecGate.classical_sqrt_recovery ∧ (SpecGate.classical_sqrt_recovery =
    (∀ (I X Y : Type) [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] [Nonempty I]
    (P : Matrix I X ℝ) (T : Matrix X Y ℝ) (a : ℝ), 0 < a → a < 1 → 
    (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
    let B := Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a))
    let C := Matrix.of (fun i j => ∑ x, (P*T) i x ^ a * (P*T) j x ^ (1-a))
    ∃ R : Matrix Y X ℝ, (∀ i, (∀ x, 0 ≤ R i x) ∧ ∑ x, R i x = 1) ∧
      ∀ i, (∑ x, |P i x - (P*T*R) i x|) ≤
        2 * Real.sqrt ((Fintype.card I - 1 : ℕ) : ℝ) / Real.sqrt (min a (1-a)) * Real.sqrt (C.permanent - B.permanent))))) ∧
(    (SpecGate.classical_sqrt_optimal ∧ (SpecGate.classical_sqrt_optimal =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (i j : I) (a g C : ℝ),
    i ≠ j → 0 < a → a < 1 → 1/2 < g → 0 ≤ C →
    ∃ (P : Matrix I (Fin 2) ℝ) (T : Matrix (Fin 2) Unit ℝ),
      (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) ∧ (∀ k x, 0 < P k x) ∧
      (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) ∧
      ∀ R : Matrix Unit (Fin 2) ℝ, (∀ i, (∀ x, 0 ≤ R i x) ∧ ∑ x, R i x = 1) →
        ∃ k, C * ((Matrix.of (fun i j => ∑ x, (P*T) i x ^ a * (P*T) j x ^ (1-a))).permanent -
          (Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a))).permanent)^g < (∑ x, |P k x - (P*T*R) k x|)))) ∧
(    (SpecGate.fixed_graph_detection ∧ (SpecGate.fixed_graph_detection =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (G : I → I → Prop)
    (S : Finset I) (a : ℝ), a ∈ Set.Ioo (0:ℝ) 1 → (∀ i j, G i j → G j i) →
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Nonempty X]
      [Fintype Y] [DecidableEq Y] [Fintype E] (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    (∀ i j, i ≠ j → (0 < B i j ↔ G i j)) →
    (∑ g : H, ∏ i, B i (g.val i)) = (∑ g : H, ∏ i, C i (g.val i)) →
    ∃ (d : ℕ) (R : Fin d → Matrix X Y ℂ), (∑ e, (R e)ᴴ * R e) = 1 ∧
      ∀ i ∈ S, (∑ e, R e * σ i * (R e)ᴴ) = ρ i) ↔
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (∃ g : H, g.val i = j ∧ ∀ k, k ≠ g.val k →
        ¬((k = i ∧ g.val k = j) ∨ (k = j ∧ g.val k = i)) → G k (g.val k)))))) ∧
    (SpecGate.unrestricted_coverage ∧ (SpecGate.unrestricted_coverage =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)),
    (∀ i j : I, i ≠ j → (∃ g : H, g.val i = j ∧ ∀ k, k ≠ g.val k →
        ¬((k = i ∧ g.val k = j) ∨ (k = j ∧ g.val k = i)) → False)) ↔ H = ⊤))))))) ∧
(((    (SpecGate.symmetric_immanant_real ∧ (SpecGate.symmetric_immanant_real =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (A : Matrix I I ℝ),
    (∀ i j, A i j = A j i) →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let F := fun A : Matrix I I ℝ => ∑ g : H, χ g * ((∏ i, A i (g.val i) : ℝ) : ℂ)
    (F A).im = 0))) ∧
    (SpecGate.immanant_increase_iff ∧ (SpecGate.immanant_increase_iff =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (a : ℝ), a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ W : Submodule ℂ (D → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let F := fun A : Matrix I I ℝ => ∑ g : H, χ g * ((∏ i, A i (g.val i) : ℝ) : ℂ)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    (F B).im = 0 ∧ (F C).im = 0 ∧ (F B).re ≤ (F C).re) ↔ ∀ g : H, U g = 1))))) ∧
(    (SpecGate.quantum_residual ∧ (SpecGate.quantum_residual =
    (∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (A B : Matrix X X ℂ) (V : E → Matrix Y X ℂ) (U : Matrix Y Y ℂ) (a : ℝ),
    A.PosSemidef → B.PosSemidef → A.trace = 1 → B.trace = 1 → (∑ e, (V e)ᴴ * V e) = 1 →
    ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) → a ∈ Set.Ioo (0:ℝ) 1 →
    let Φ := fun Z : Matrix X X ℂ => ∑ e, V e * Z * (V e)ᴴ
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    let c := Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2)
    |((cfc Real.sqrt (Φ A) * cfc Real.sqrt (Φ B) - Φ (cfc Real.sqrt A * cfc Real.sqrt B)) * U).trace.re| ≤
      c * Real.sqrt ((cfc (fun u : ℝ => u ^ a) (Φ A) * cfc (fun v : ℝ => v ^ (1-a)) (Φ B)).trace.re - (cfc (fun u : ℝ => u ^ a) (A) * cfc (fun v : ℝ => v ^ (1-a)) (B)).trace.re)))) ∧
(    (SpecGate.simultaneous_weighted ∧ (SpecGate.simultaneous_weighted =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (_j : I × Y) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ) (p : I → ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, 0 < p i) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    let c := Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2)
    let d := fun Z : Matrix X X ℂ => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    ∃ R : (Unit ⊕ Y) × (E ⊕ (I × Y)) → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧
      ∑ i, p i * d ((∑ e, R e * σ i * (R e)ᴴ) - ρ i)^2 ≤
      4 * c * ∑ i, ∑ k ∈ univ.erase i, Real.sqrt (p i * p k) *
        Real.sqrt (min (C i k - B i k) (C k i - B k i))))) ∧
    (SpecGate.balanced_port_probability ∧ (SpecGate.balanced_port_probability =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (u : I → ℂ) (M : Matrix I I ℂ),
    (∀ i, Complex.normSq (u i) = 1 / Fintype.card I) →
    (∑ g : Perm I, ∑ h : Perm I, ∏ j, star (u (g j)) * u (h j) * M (g j) (h j)) /
      ((Fintype.card I).factorial : ℂ) = M.permanent / (Fintype.card I : ℂ)^Fintype.card I)))))) ∧
((    (SpecGate.triad_phase_criterion ∧ (SpecGate.triad_phase_criterion =
    (∀ (u v w : ℂ), Complex.normSq u = 1 → Complex.normSq v = 1 → Complex.normSq w = 1 →
    ((∀ x y z X Y Z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x ≤ X → y ≤ Y → z ≤ Z →
      X ≤ 1/8 → Y ≤ 1/8 → Z ≤ 1/8 →
      (!![1,x*u,star (z*w); star (x*u),1,y*v; z*w,star (y*v),1]).permanent.re ≤ (!![1,X*u,star (Z*w); star (X*u),1,Y*v; Z*w,star (Y*v),1]).permanent.re) ↔
    0 ≤ (u*v*w).re)))) ∧
    (SpecGate.path_control ∧ (SpecGate.path_control =
    ((!![(2:ℝ),1/8,(1/1024); 1/8,2,1/8; (1/1024),1/8,2]).det - (!![(2:ℝ),1/8,0; 1/8,2,1/8; 0,1/8,2]).det = 15/524288 ∧
    (!![(2:ℝ),1/8,(1/1024); 1/8,2,1/8; (1/1024),1/8,2]).det⁻¹ < (!![(2:ℝ),1/8,0; 1/8,2,1/8; 0,1/8,2]).det⁻¹ ∧
    (!![(1:ℝ),1/8,(-1/1024); 1/8,1,1/8; (-1/1024),1/8,1]).permanent <
      (!![(1:ℝ),1/8,0; 1/8,1,1/8; 0,1/8,1]).permanent)))) ∧
(    (SpecGate.simultaneous_eighth ∧ (SpecGate.simultaneous_eighth =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (_j : I × Y) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → a ∈ Set.Ioo (0:ℝ) 1 → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    let c := Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2)
    let d := fun Z : Matrix X X ℂ => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    ∃ R : (Unit ⊕ Y) × (E ⊕ (I × Y)) → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧ ∀ i,
      d ((∑ e, R e * σ i * (R e)ᴴ) - ρ i) ≤ 2 * Real.sqrt (2*c) * ((Fintype.card I).choose 2 : ℝ) ^ (3/8:ℝ) *
        (C.permanent - B.permanent) ^ (1/8:ℝ)))) ∧
(    (SpecGate.directed_immanant_real ∧ (SpecGate.directed_immanant_real =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (a : ℝ) (c : H → ℂ),
    a ∈ Set.Ioo (0:ℝ) 1 → a ≠ 1/2 →
    ((∀ (X : Type) [Fintype X] [DecidableEq X] (ρ : I → Matrix X X ℂ),
      (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ g : H, c g * ((∏ i, (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)) i (g.val i) : ℝ) : ℂ)).im = 0) ↔ ∀ g, (c g).im = 0)))) ∧
    (SpecGate.abelian_orbit_test ∧ (SpecGate.abelian_orbit_test =
    (∀ (I O : Type) [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (H : Subgroup (Perm I)) (l : I → O) (c : H → ℂ), (∀ g h : H, g*h = h*g) →
    (∀ i j, l i = l j ↔ ∃ g : H, g.val i = j) → (∀ k, (univ.filter (fun i => l i = k)).card ≤ 3) →
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
      (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
      let a := (1/2:ℝ)
      let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
      (∑ g : H, c g * ((∏ i, (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)) i (g.val i) : ℝ) : ℂ)).re ≤
      (∑ g : H, c g * ((∏ i, (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)) i (g.val i) : ℝ) : ℂ)).re) ↔ ∀ x y : O → ℝ, (∀ k, x k = 0 ∨ x k = 1) → (∀ k, y k = 0 ∨ y k = 1) →
      (∀ k, x k ≤ y k) → (∑ g : H, (c g).re * ∏ k ∈ univ.filter (fun k => ∃ i, l i = k ∧ g.val i ≠ i), y k) ≤
      (∑ g : H, (c g).re * ∏ k ∈ univ.filter (fun k => ∃ i, l i = k ∧ g.val i ≠ i), x k)))))))))) ∧
((((    (SpecGate.normal_degree_test ∧ (SpecGate.normal_degree_test =
    (∀ (G D : Type) [Group G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]
    (U : G →* unitary (Matrix D D ℂ)), (∀ W : Submodule ℂ (D → ℂ), (∀ g : G, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) → (¬∀ g, U g = 1) →
    ((∀ g, g ≠ 1 → ((U g).val.trace / (Fintype.card D : ℂ)).re ≤ 0) ↔
    ∃ N : Subgroup G, N.Normal ∧ (∃ g ∈ N, U g ≠ 1) ∧ (Fintype.card G : ℝ) * ((Fintype.card N : ℝ)-1) =
      (Fintype.card N : ℝ) * ((if ∀ k, ((U k).val.trace / (Fintype.card D : ℂ)).im = 0 then (1:ℝ) else 2) * (Fintype.card D : ℝ)^2))))) ∧
    (SpecGate.normal_character_formula ∧ (SpecGate.normal_character_formula =
    (∀ (G D : Type) [Group G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]
    (U : G →* unitary (Matrix D D ℂ)), (∀ W : Submodule ℂ (D → ℂ), (∀ g : G, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) → ∀ N : Subgroup G, N.Normal →
    (∃ g ∈ N, U g ≠ 1) → (Fintype.card G : ℝ) * ((Fintype.card N : ℝ)-1) =
      (Fintype.card N : ℝ) * ((if ∀ k, ((U k).val.trace / (Fintype.card D : ℂ)).im = 0 then (1:ℝ) else 2) * (Fintype.card D : ℝ)^2) → ∀ g,
    ((U g).val.trace / (Fintype.card D : ℂ)).re = if g = 1 then 1 else if g ∈ N then -1 / ((Fintype.card N : ℝ)-1) else 0)))) ∧
(    (SpecGate.four_state_obstruction ∧ (SpecGate.four_state_obstruction =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (a g C : ℝ), 4 ≤ Fintype.card I → a ∈ Set.Ioo (0:ℝ) 1 →
    1/8 < g → 0 ≤ C →
    ∃ (ρ : I → Matrix (Fin 4) (Fin 4) ℂ) (V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ),
      (∀ i, (ρ i).PosSemidef) ∧ (∀ i, (ρ i).trace = 1) ∧ (∑ e, (V e)ᴴ * V e) = 1 ∧
      ∀ (F : Type) [Fintype F] (R : F → Matrix (Fin 4) (Fin 3) ℂ), (∑ e, (R e)ᴴ * R e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let d := fun Z : Matrix (Fin 4) (Fin 4) ℂ => sSup {r : ℝ | ∃ U : Matrix (Fin 4) (Fin 4) ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    ∃ i, C * ((Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)).permanent -
      (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)).permanent)^g < d ((∑ e, R e * σ i * (R e)ᴴ) - ρ i)))) ∧
    (SpecGate.three_state_obstruction ∧ (SpecGate.three_state_obstruction =
    (∀ (a g C : ℝ), a ∈ Set.Ioo (0:ℝ) 1 →
    1/5 < g → 0 ≤ C →
    ∃ (ρ : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ),
      (∀ i, (ρ i).PosSemidef) ∧ (∀ i, (ρ i).trace = 1) ∧ (∑ e, (V e)ᴴ * V e) = 1 ∧
      ∀ (F : Type) [Fintype F] (R : F → Matrix (Fin 4) (Fin 3) ℂ), (∑ e, (R e)ᴴ * R e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let d := fun Z : Matrix (Fin 4) (Fin 4) ℂ => sSup {r : ℝ | ∃ U : Matrix (Fin 4) (Fin 4) ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    ∃ i, C * ((Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)).permanent -
      (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)).permanent)^g < d ((∑ e, R e * σ i * (R e)ᴴ) - ρ i)))))) ∧
((    (SpecGate.two_state_obstruction ∧ (SpecGate.two_state_obstruction =
    (∀ (a g C : ℝ), a ∈ Set.Ioo (0:ℝ) 1 →
    1/4 < g → 0 ≤ C →
    ∃ (ρ : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) (V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ),
      (∀ i, (ρ i).PosSemidef) ∧ (∀ i, (ρ i).trace = 1) ∧ (∑ e, (V e)ᴴ * V e) = 1 ∧
      ∀ (F : Type) [Fintype F] (R : F → Matrix (Fin 4) (Fin 3) ℂ), (∑ e, (R e)ᴴ * R e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let d := fun Z : Matrix (Fin 4) (Fin 4) ℂ => sSup {r : ℝ | ∃ U : Matrix (Fin 4) (Fin 4) ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    ∃ i, C * ((Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)).permanent -
      (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)).permanent)^g < d ((∑ e, R e * σ i * (R e)ᴴ) - ρ i)))) ∧
    (SpecGate.three_mode_determinant ∧ (SpecGate.three_mode_determinant =
    (∀ (u v w : ℂ), Complex.normSq u = 1 → Complex.normSq v = 1 → Complex.normSq w = 1 →
    ((∀ a b c x y z X Y Z : ℝ, 0 < a → 0 < b → 0 < c → 0 ≤ x → 0 ≤ y → 0 ≤ z →
      x ≤ X → y ≤ Y → z ≤ Z →
      0 < (!![(a:ℂ),-x*u,-z*star w; -x*star u,(b:ℂ),-y*v; -z*w,-y*star v,(c:ℂ)]).det.re →
      0 < (!![(a:ℂ),-X*u,-Z*star w; -X*star u,(b:ℂ),-Y*v; -Z*w,-Y*star v,(c:ℂ)]).det.re →
      (!![(a:ℂ),-x*u,-z*star w; -x*star u,(b:ℂ),-y*v; -z*w,-y*star v,(c:ℂ)]).det.re⁻¹ ≤ (!![(a:ℂ),-X*u,-Z*star w; -X*star u,(b:ℂ),-Y*v; -Z*w,-Y*star v,(c:ℂ)]).det.re⁻¹) ↔
    0 ≤ (u*v*w).re))))) ∧
(    (SpecGate.canonical_bunching_recovery ∧ (SpecGate.canonical_bunching_recovery =
    (∀ (I X Y E : Type) [Fintype I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (s : J → I) (_x : X) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (u : J → ℂ),
    Function.Surjective s → (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → 
    (∀ j, Complex.normSq (u j) = 1 / Fintype.card J) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let W := fun M : Matrix J J ℂ =>
      ((∑ g : Perm J, ∑ h : Perm J, ∏ j, star (u (g j)) * u (h j) * M (g j) (h j)) /
        ((Fintype.card J).factorial : ℂ)).re
    let A := Matrix.of (fun i j => ∑ k : X × X,
      star (cfc Real.sqrt (ρ (s i)) k.1 k.2) * cfc Real.sqrt (ρ (s j)) k.1 k.2)
    let B := Matrix.of (fun i j => ∑ k : Y × Y,
      star (cfc Real.sqrt (σ (s i)) k.1 k.2) * cfc Real.sqrt (σ (s j)) k.1 k.2)
    W A ≤ W B ∧ (W A = W B ↔ ∃ R : E ⊕ Y → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧
    ∀ i, (∑ e, R e * σ i * (R e)ᴴ) = ρ i)))) ∧
(    (SpecGate.reciprocal_determinant_recovery ∧ (SpecGate.reciprocal_determinant_recovery =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ) (z v : I → ℝ),
    (∀ i, (ρ i).PosSemidef) → a ∈ Set.Ioo (0:ℝ) 1 → (∀ i, 0 < z i) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    ((∀ i, 0 < v i) ∧ ∀ i, (∑ j, (Matrix.diagonal z * C) i j * v j) < v i) →
    ((1 - Matrix.diagonal z * B).det⁻¹ = (1 - Matrix.diagonal z * C).det⁻¹ ↔
    ∃ R : E ⊕ Y → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧
    ∀ i, (∑ e, R e * σ i * (R e)ᴴ) = ρ i)))) ∧
    (SpecGate.finite_rotation_envelope ∧ (SpecGate.finite_rotation_envelope =
    (∀ (s : ℝ) (n : ℕ),
    let r := ∏ k ∈ range (n+1), (k+1/2:ℝ)^2 / ((k+1/2:ℝ)^2+s^2)
    0 < r ∧ r ≤ 1/(1+4*s^2) ∧ (r = 1 ↔ s = 0)))))))) ∧
(((    (SpecGate.dominated_reference_tail ∧ (SpecGate.dominated_reference_tail =
    (∀ (X : Type) [Fintype X] (p s : X → ℝ) (v w : ℝ), ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) →
    (∀ i, 0 ≤ s i) → 0 < v → 0 < w → (∀ i, w*p i ≤ s i) →
    v^2 * (∑ i, s i * (p i/(p i+v*s i))^2) ≤ ∑ i, p i^2 / s i ∧
    ∑ i, p i^2/s i ≤ 1/w))) ∧
    (SpecGate.marked_triangle_bound ∧ (SpecGate.marked_triangle_bound =
    (∀ a b c d e f A B C D E F : ℝ,
    0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e → 0 ≤ f →
    a ≤ A → b ≤ B → c ≤ C → d ≤ D → e ≤ E → f ≤ F →
    A*B ≤ 1 → C*D ≤ 1 → E*F ≤ 1 →
    let δ := (!![1,A,F;B,1,C;E,D,1]).permanent - (!![1,a,f;b,1,c;e,d,1]).permanent
    (A-a)*(B-b)*max (A*B) (E*F)*max (A*B) (C*D) ≤ δ^2)))) ∧
(    (SpecGate.ternary_character_antitone ∧ (SpecGate.ternary_character_antitone =
    (∀ x y z X Y Z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x ≤ X → y ≤ Y → z ≤ Z →
    X ≤ 1 → Y ≤ 1 → Z ≤ 1 →
    let f := fun x y z : ℝ => ∑ a : Fin 3, ∑ b : Fin 3, (if a = b then (2:ℝ) else -1) *
      (if a = 0 then 1 else x) * (if b = 0 then 1 else y) * (if a+b = 0 then 1 else z)
    f X Y Z ≤ f x y z))) ∧
(    (SpecGate.localization_remainder ∧ (SpecGate.localization_remainder =
    (∀ t : ℝ, 0 < t → t ≤ 1 →
    let H : Matrix (Fin 2) (Fin 2) ℝ := !![2,1;1,4]
    let L : Matrix (Fin 2) (Fin 2) ℝ := !![1+2*t,t;t,2*t]
    let G := (H+L)*(H+L)-H*H
    0 < H.det ∧ 0 < L.det ∧
    L - t • H = Matrix.diagonal ![1,-2*t] ∧ H * L ≠ L * H ∧
    G 0 0 - ((L 0 0)^2 + 2*L 0 0 * H 0 0) = t^2 + 2*t ∧
    G ≠ L * L ∧ t * (L 0 0 + H 0 0)^2 ≤ 9 * G 0 0))) ∧
    (SpecGate.unique_minimal_normal ∧ (SpecGate.unique_minimal_normal =
    (∀ (G D : Type) [Group G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]
    (U : G →* unitary (Matrix D D ℂ)), (∀ W : Submodule ℂ (D → ℂ), (∀ g : G, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) → (¬∀ g, U g = 1) → (∀ g, g ≠ 1 → ((U g).val.trace / (Fintype.card D : ℂ)).re ≤ 0) →
    ∃ N : Subgroup G, N.Normal ∧ (∃ g ∈ N, g ≠ 1) ∧
      (∀ g, g ∈ N ↔ ((U g).val.trace / (Fintype.card D : ℂ)).re ≠ 0) ∧
      ∀ K : Subgroup G, K.Normal → (∃ k ∈ K, k ≠ 1) → N ≤ K)))))) ∧
((    (SpecGate.exceptional_normal_characters ∧ (SpecGate.exceptional_normal_characters =
    (∀ (G D : Type) [Group G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]
    (U : G →* unitary (Matrix D D ℂ)), (∀ W : Submodule ℂ (D → ℂ), (∀ g : G, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) → ∀ N : Subgroup G, N.Normal →
    (∃ g ∈ N, U g ≠ 1) → (Fintype.card G : ℝ) * ((Fintype.card N : ℝ)-1) =
      (Fintype.card N : ℝ) * ((if ∀ k, ((U k).val.trace / (Fintype.card D : ℂ)).im = 0 then (1:ℝ) else 2) * (Fintype.card D : ℝ)^2) →
    ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (V : G →* unitary (Matrix J J ℂ)),
    (∀ W : Submodule ℂ (J → ℂ), (∀ g : G, ∀ v ∈ W, (V g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) → ((∃ g ∈ N, V g ≠ 1) ↔
      (∀ g, ((V g).val.trace / (Fintype.card J : ℂ)) = ((U g).val.trace / (Fintype.card D : ℂ))) ∨ (∀ g, ((V g).val.trace / (Fintype.card J : ℂ)) = star (((U g).val.trace / (Fintype.card D : ℂ)))))))) ∧
    (SpecGate.simultaneous_capped ∧ (SpecGate.simultaneous_capped =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (_j : I × Y) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a b : ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → a ∈ Set.Ioo (0:ℝ) 1 → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    let c := Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2)
    let d := fun Z : Matrix X X ℂ => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    0 ≤ b → (∀ i k, i ≠ k → C i k - B i k ≤ b) →
    let n := ((Fintype.card I).choose 2 : ℝ)
    let D := C.permanent - B.permanent
    let K := 2 * Real.sqrt (2*c)
    ∃ R : (Unit ⊕ Y) × (E ⊕ (I × Y)) → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧ ∀ i,
      d ((∑ e, R e * σ i * (R e)ᴴ) - ρ i) ≤ min 2 (min (K * Real.sqrt n * b ^ (1/4:ℝ)) (K * n ^ (3/8:ℝ) * D ^ (1/8:ℝ))))))) ∧
(    (SpecGate.faithful_two_obstruction ∧ (SpecGate.faithful_two_obstruction =
    (∀ (a g C : ℝ), a ∈ Set.Ioo (0:ℝ) 1 →
    1/4 < g → 0 ≤ C →
    ∃ (ρ : (Fin 2) → Matrix (Fin 4) (Fin 4) ℂ) (V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ) (δ : ℝ),
    (∀ i, (ρ i).PosSemidef) ∧ (∀ i, (ρ i).trace = 1) ∧ (∑ e, (V e)ᴴ * V e) = 1 ∧ 0 < δ ∧
    ∀ t : ℝ, 0 < t → t < δ →
    let η := fun i => ((1-t:ℝ):ℂ) • ρ i + (t:ℂ) •
      (Matrix.diagonal (fun _ : Fin 4 => ((1/4:ℝ):ℂ)))
    let σ := fun i => ∑ e, V e * η i * (V e)ᴴ
    (∀ i, (η i).PosDef) ∧ (∀ i, (η i).trace = 1) ∧
    ∀ (F : Type) [Fintype F] (R : F → Matrix (Fin 4) (Fin 3) ℂ), (∑ e, (R e)ᴴ * R e) = 1 → ∃ i,
    let d := fun Z : Matrix (Fin 4) (Fin 4) ℂ => sSup {r : ℝ | ∃ U : Matrix (Fin 4) (Fin 4) ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    C * ((Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)).permanent -
      (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (η i) * cfc (fun v : ℝ => v ^ (1-a)) (η j)).trace.re)).permanent)^g < d ((∑ e, R e * σ i * (R e)ᴴ) - η i)))) ∧
(    (SpecGate.faithful_three_obstruction ∧ (SpecGate.faithful_three_obstruction =
    (∀ (a g C : ℝ), a ∈ Set.Ioo (0:ℝ) 1 →
    1/5 < g → 0 ≤ C →
    ∃ (ρ : (Fin 3) → Matrix (Fin 4) (Fin 4) ℂ) (V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ) (δ : ℝ),
    (∀ i, (ρ i).PosSemidef) ∧ (∀ i, (ρ i).trace = 1) ∧ (∑ e, (V e)ᴴ * V e) = 1 ∧ 0 < δ ∧
    ∀ t : ℝ, 0 < t → t < δ →
    let η := fun i => ((1-t:ℝ):ℂ) • ρ i + (t:ℂ) •
      (Matrix.diagonal (fun _ : Fin 4 => ((1/4:ℝ):ℂ)))
    let σ := fun i => ∑ e, V e * η i * (V e)ᴴ
    (∀ i, (η i).PosDef) ∧ (∀ i, (η i).trace = 1) ∧
    ∀ (F : Type) [Fintype F] (R : F → Matrix (Fin 4) (Fin 3) ℂ), (∑ e, (R e)ᴴ * R e) = 1 → ∃ i,
    let d := fun Z : Matrix (Fin 4) (Fin 4) ℂ => sSup {r : ℝ | ∃ U : Matrix (Fin 4) (Fin 4) ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    C * ((Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)).permanent -
      (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (η i) * cfc (fun v : ℝ => v ^ (1-a)) (η j)).trace.re)).permanent)^g < d ((∑ e, R e * σ i * (R e)ᴴ) - η i)))) ∧
    (SpecGate.faithful_many_obstruction ∧ (SpecGate.faithful_many_obstruction =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (a g C : ℝ), 4 ≤ Fintype.card I → a ∈ Set.Ioo (0:ℝ) 1 →
    1/8 < g → 0 ≤ C →
    ∃ (ρ : I → Matrix (Fin 4) (Fin 4) ℂ) (V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ) (δ : ℝ),
    (∀ i, (ρ i).PosSemidef) ∧ (∀ i, (ρ i).trace = 1) ∧ (∑ e, (V e)ᴴ * V e) = 1 ∧ 0 < δ ∧
    ∀ t : ℝ, 0 < t → t < δ →
    let η := fun i => ((1-t:ℝ):ℂ) • ρ i + (t:ℂ) •
      (Matrix.diagonal (fun _ : Fin 4 => ((1/4:ℝ):ℂ)))
    let σ := fun i => ∑ e, V e * η i * (V e)ᴴ
    (∀ i, (η i).PosDef) ∧ (∀ i, (η i).trace = 1) ∧
    ∀ (F : Type) [Fintype F] (R : F → Matrix (Fin 4) (Fin 3) ℂ), (∑ e, (R e)ᴴ * R e) = 1 → ∃ i,
    let d := fun Z : Matrix (Fin 4) (Fin 4) ℂ => sSup {r : ℝ | ∃ U : Matrix (Fin 4) (Fin 4) ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    C * ((Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)).permanent -
      (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (η i) * cfc (fun v : ℝ => v ^ (1-a)) (η j)).trace.re)).permanent)^g < d ((∑ e, R e * σ i * (R e)ᴴ) - η i)))))))))) ∧
(((((    (SpecGate.ordered_gap_obstruction ∧ (SpecGate.ordered_gap_obstruction =
    (∀ a g C : ℝ, a ∈ Set.Ioo (0:ℝ) 1 → 1/4 < g → 0 ≤ C →
    ∃ (η : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) (b : ℝ),
      (∀ i, (η i).PosSemidef) ∧ (∀ i, (η i).trace = 1) ∧ 
      let V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ :=
        ![!![1,0,0,0; 0,0,0,0; 0,1,0,0],!![0,0,0,0; 0,0,1,0; 0,0,0,1]]
      let σ := fun i => ∑ e, V e * η i * (V e)ᴴ
      (∑ e, (V e)ᴴ * V e) = 1 ∧ 0 < b ∧
      (∀ i j, (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)) i j - (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (η i) * cfc (fun v : ℝ => v ^ (1-a)) (η j)).trace.re)) i j ≤ b) ∧
      ∀ (F : Type) [Fintype F] (R : F → Matrix (Fin 4) (Fin 3) ℂ), (∑ e, (R e)ᴴ * R e) = 1 → ∃ i,
      let d := fun Z : Matrix (Fin 4) (Fin 4) ℂ => sSup {r : ℝ | ∃ U : Matrix (Fin 4) (Fin 4) ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
      C * b^g < d ((∑ e, R e * σ i * (R e)ᴴ) - η i)))) ∧
    (SpecGate.root_fidelity_data_processing ∧ (SpecGate.root_fidelity_data_processing =
    (∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (A B : Matrix X X ℂ) (V : E → Matrix Y X ℂ),
    A.PosSemidef → B.PosSemidef → (∑ e, (V e)ᴴ * V e) = 1 →
    sSup {r : ℝ | ∃ U : Matrix X X ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (A) * cfc Real.sqrt (B)) * U).trace.re|} ≤
    sSup {r : ℝ | ∃ U : Matrix Y Y ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (∑ e, V e * A * (V e)ᴴ) * cfc Real.sqrt (∑ e, V e * B * (V e)ᴴ)) * U).trace.re|})))) ∧
(    (SpecGate.root_fidelity_increase ∧ (SpecGate.root_fidelity_increase =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)),
    (∀ W : Submodule ℂ (D → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let F := fun A : Matrix I I ℝ => ∑ g : H, χ g * ((∏ i, A i (g.val i) : ℝ) : ℂ)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (ρ i) * cfc Real.sqrt (ρ j)) * U).trace.re|})
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix Y Y ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (σ i) * cfc Real.sqrt (σ j)) * U).trace.re|})
    (F B).im = 0 ∧ (F C).im = 0 ∧ (F B).re ≤ (F C).re) ↔ ∀ g : H, U g = 1)))) ∧
    (SpecGate.root_fidelity_corners ∧ (SpecGate.root_fidelity_corners =
    (∀ (I O : Type) [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (H : Subgroup (Perm I)) (l : I → O) (c : H → ℂ), (∀ g h : H, g*h = h*g) →
    (∀ i j, l i = l j ↔ ∃ g : H, g.val i = j) → (∀ k, (univ.filter (fun i => l i = k)).card ≤ 3) →
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
      (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
      let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
      (∑ g : H, c g * ((∏ i, (Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix Y Y ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (σ i) * cfc Real.sqrt (σ j)) * U).trace.re|})) i (g.val i) : ℝ) : ℂ)).re ≤
      (∑ g : H, c g * ((∏ i, (Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (ρ i) * cfc Real.sqrt (ρ j)) * U).trace.re|})) i (g.val i) : ℝ) : ℂ)).re) ↔ ∀ x y : O → ℝ, (∀ k, x k = 0 ∨ x k = 1) → (∀ k, y k = 0 ∨ y k = 1) →
      (∀ k, x k ≤ y k) → (∑ g : H, (c g).re * ∏ k ∈ univ.filter (fun k => ∃ i, l i = k ∧ g.val i ≠ i), y k) ≤
      (∑ g : H, (c g).re * ∏ k ∈ univ.filter (fun k => ∃ i, l i = k ∧ g.val i ≠ i), x k))))))) ∧
((    (SpecGate.classical_arrow_criterion ∧ (SpecGate.classical_arrow_criterion =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    let L := fun M : Matrix I I ℝ => ∑ g : H, c g * ∏ i, M i (g.val i)
    ((∀ (X Y : Type) [Fintype X] [Fintype Y] (P : Matrix I X ℝ) (T : Matrix X Y ℝ),
      (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
      L (Matrix.of fun i j => ∑ x, (P*T) i x ^ a * (P*T) j x ^ (1-a)) ≤ L (Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a)))) ↔
    ∀ (X : Type) [Fintype X] (P : Matrix I X ℝ), (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) →
    let B := Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a))
    let p := fun i j : I => ∑ g : H,
      if g.val i = j then c g * ∏ k ∈ univ.erase i, B k (g.val k) else 0
    ∀ i j, i ≠ j → if a = 1/2 then p i j + p j i ≤ 0 else p i j ≤ 0)))) ∧
    (SpecGate.quantum_arrow_criterion ∧ (SpecGate.quantum_arrow_criterion =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    let L := fun M : Matrix I I ℝ => ∑ g : H, c g * ∏ i, M i (g.val i)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    L (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)) ≤ L (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re))) ↔
    ∀ (X : Type) [Fintype X] [DecidableEq X] (ρ : I → Matrix X X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → 
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let p := fun i j : I => ∑ g : H,
      if g.val i = j then c g * ∏ k ∈ univ.erase i, B k (g.val k) else 0
    ∀ i j, i ≠ j → if a = 1/2 then p i j + p j i ≤ 0 else p i j ≤ 0))))) ∧
(    (SpecGate.fidelity_edge_criterion ∧ (SpecGate.fidelity_edge_criterion =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ),
    let L := fun M : Matrix I I ℝ => ∑ g : H, c g * ∏ i, M i (g.val i)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    L (Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix Y Y ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (σ i) * cfc Real.sqrt (σ j)) * U).trace.re|})) ≤ L (Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (ρ i) * cfc Real.sqrt (ρ j)) * U).trace.re|}))) ↔
    ∀ (X : Type) [Fintype X] [DecidableEq X] (ρ : I → Matrix X X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → 
    let B := Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (ρ i) * cfc Real.sqrt (ρ j)) * U).trace.re|})
    let p := fun i j : I => ∑ g : H,
      if g.val i = j then c g * ∏ k ∈ univ.erase i, B k (g.val k) else 0
    ∀ i j, i ≠ j → if (1/2:ℝ) = 1/2 then p i j + p j i ≤ 0 else p i j ≤ 0)))) ∧
(    (SpecGate.trace_norm_formula ∧ (SpecGate.trace_norm_formula =
    (∀ (X : Type) [Fintype X] [DecidableEq X] (Z : Matrix X X ℂ),
    sSup {r : ℝ | ∃ U : Matrix X X ℂ, ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
      r = |(Z*U).trace.re|} = (cfc Real.sqrt (Zᴴ*Z)).trace.re))) ∧
    (SpecGate.binary_quarter ∧ (SpecGate.binary_quarter =
    (∀ (X Y E : Type) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (ρ : Fin 2 → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → a ∈ Set.Ioo (0:ℝ) 1 → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    let c := Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2)
    let d := fun Z : Matrix X X ℂ => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    ∃ R : E ⊕ ((E × X) ⊕ Y) → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧ ∀ i,
      d ((∑ e, R e * σ i * (R e)ᴴ) - ρ i) ≤ (10*c+2*Real.sqrt (2*c)) *
        (C.permanent - B.permanent) ^ (1/4:ℝ)))))))) ∧
(((    (SpecGate.phased_permanent_growth ∧ (SpecGate.phased_permanent_growth =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (A B : Matrix I I ℝ),
    u.IsHermitian → (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ (1:ℝ) ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re) → A.IsSymm → B.IsSymm →
    (∀ i j, 0 ≤ A i j) → (∀ i j, A i j ≤ B i j) →
    let H := fun M : Matrix I I ℝ => Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(M i j : ℂ)
    (H A).permanent.re ≤ (H B).permanent.re ∧
    ∀ i j, i ≠ j → u i j ≠ 0 → A i j < B i j → (H A).permanent.re < (H B).permanent.re))) ∧
    (SpecGate.phased_bunching_recovery ∧ (SpecGate.phased_bunching_recovery =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] (_x : X)
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (u : Matrix I I ℂ),
    (∀ i, (ρ i).PosSemidef) → (∑ e, (V e)ᴴ * V e) = 1 → u.IsHermitian → (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ (1:ℝ) ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re) →
    let a := (1/2:ℝ)
    let A := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let H := fun M : Matrix I I ℝ => Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(M i j : ℂ)
    (∀ i j, u i j = 0 → A i j = B i j) →
    (H A).permanent.re ≤ (H B).permanent.re ∧
    ((H A).permanent.re = (H B).permanent.re ↔
    ∃ R : E ⊕ Y → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧
    ∀ i, (∑ e, R e * σ i * (R e)ᴴ) = ρ i))))) ∧
(    (SpecGate.signed_gaussian_growth ∧ (SpecGate.signed_gaussian_growth =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (A B : Matrix I I ℝ) (b : ℝ) (z : I → ℝ),
    (∀ i, 0 < z i) → b ≠ 0 → u.IsHermitian → (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ b ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re) → A.IsSymm → B.IsSymm →
    (∀ i j, 0 ≤ A i j) → (∀ i j, A i j ≤ B i j) →
    let H := fun M : Matrix I I ℝ => Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(M i j : ℂ)
    let D := Matrix.diagonal (fun i => (Real.sqrt (z i) : ℂ))
    let T := fun M : Matrix I I ℝ => (1 : Matrix I I ℂ) - (b:ℂ) • (D * H M * D)
    (T A).PosDef → (T B).PosDef →
    (T A).det.re⁻¹ ≤ (T B).det.re⁻¹ ∧
    ∀ i j, i ≠ j → u i j ≠ 0 → A i j < B i j → (T A).det.re⁻¹ < (T B).det.re⁻¹))) ∧
(    (SpecGate.gaussian_equality_recovery ∧ (SpecGate.gaussian_equality_recovery =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] (_x : X)
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (u : Matrix I I ℂ) (b : ℝ) (z : I → ℝ),
    (∀ i, (ρ i).PosSemidef) → (∑ e, (V e)ᴴ * V e) = 1 → u.IsHermitian → b ≠ 0 → (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ b ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re) →
    (∀ i, 0 < z i) →
    let a := (1/2:ℝ)
    let A := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let H := fun M : Matrix I I ℝ => Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(M i j : ℂ)
    let D := Matrix.diagonal (fun i => (Real.sqrt (z i) : ℂ))
    let T := fun M : Matrix I I ℝ => (1 : Matrix I I ℂ) - (b:ℂ) • (D * H M * D)
    (∀ i j, u i j = 0 → A i j = B i j) →
    (T A).PosDef → (T B).PosDef →
    (T A).det.re⁻¹ ≤ (T B).det.re⁻¹ ∧
    ((T A).det.re⁻¹ = (T B).det.re⁻¹ ↔
    ∃ R : E ⊕ Y → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧
    ∀ i, (∑ e, R e * σ i * (R e)ᴴ) = ρ i)))) ∧
    (SpecGate.permanent_cycle_criterion ∧ (SpecGate.permanent_cycle_criterion =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ),
    u.IsHermitian → ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let a := (1/2:ℝ)
    let A := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let H := fun M : Matrix I I ℝ => Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(M i j : ℂ)
    (H A).PosSemidef → (H B).PosSemidef →
    (H A).permanent.re ≤ (H B).permanent.re) ↔
    (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ (1:ℝ) ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re)))))))) ∧
((    (SpecGate.gaussian_cycle_criterion ∧ (SpecGate.gaussian_cycle_criterion =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (b : ℝ),
    u.IsHermitian → (b = 1 ∨ b = -1) → ((∀ z : I → ℝ, (∀ i, 0 < z i) →
    ∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let a := (1/2:ℝ)
    let A := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let H := fun M : Matrix I I ℝ => Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(M i j : ℂ)
    let D := Matrix.diagonal (fun i => (Real.sqrt (z i) : ℂ))
    let T := fun M : Matrix I I ℝ => (1 : Matrix I I ℂ) - (b:ℂ) • (D * H M * D)
    (H A).PosSemidef → (H B).PosSemidef →
    (T A).PosDef → (T B).PosDef → (T A).det.re⁻¹ ≤ (T B).det.re⁻¹) ↔
    (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ b ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re))))) ∧
    (SpecGate.classical_rational_rows ∧ (SpecGate.classical_rational_rows =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    let L := fun M : Matrix I I ℝ => ∑ g : H, c g * ∏ i, M i (g.val i)
    ((∀ (X Y : Type) [Fintype X] [Fintype Y] (P : Matrix I X ℝ) (T : Matrix X Y ℝ),
      (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
      L (Matrix.of fun i j => ∑ x, (P*T) i x ^ a * (P*T) j x ^ (1-a)) ≤ L (Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a)))) ↔
    ∀ (X : Type) [Fintype X] (Z : I → X → ℚ),
    let h := fun i => ∑ x, (Z i x : ℝ)^2
    (∀ i, 1/2 < h i) →
    let P := Matrix.of fun i x => (Z i x : ℝ)^2 / max (1/2:ℝ) (h i)
    let B := Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a))
    let p := fun i j : I => ∑ g : H,
      if g.val i = j then c g * ∏ k ∈ univ.erase i, B k (g.val k) else 0
    ∀ i j, i ≠ j → if a = 1/2 then p i j + p j i ≤ 0 else p i j ≤ 0))))) ∧
(    (SpecGate.quantum_rational_rows ∧ (SpecGate.quantum_rational_rows =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    let L := fun M : Matrix I I ℝ => ∑ g : H, c g * ∏ i, M i (g.val i)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    L (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)) ≤ L (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re))) ↔
    ∀ (X : Type) [Fintype X] [DecidableEq X] (Z : I → X → X → ℚ × ℚ),
    let W := fun i => Matrix.of fun x y => Complex.equivRealProdCLM.symm
      (((Z i x y).1:ℝ), ((Z i x y).2:ℝ))
    let h := fun i => ((W i)ᴴ * W i).trace.re
    (∀ i, 1/2 < h i) →
    let ρ := fun i => (↑((max (1/2:ℝ) (h i))⁻¹) : ℂ) • ((W i)ᴴ * W i)
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let p := fun i j : I => ∑ g : H,
      if g.val i = j then c g * ∏ k ∈ univ.erase i, B k (g.val k) else 0
    ∀ i j, i ≠ j → if a = 1/2 then p i j + p j i ≤ 0 else p i j ≤ 0)))) ∧
(    (SpecGate.fidelity_rational_rows ∧ (SpecGate.fidelity_rational_rows =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ),
    let L := fun M : Matrix I I ℝ => ∑ g : H, c g * ∏ i, M i (g.val i)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    L (Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix Y Y ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (σ i) * cfc Real.sqrt (σ j)) * U).trace.re|})) ≤ L (Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (ρ i) * cfc Real.sqrt (ρ j)) * U).trace.re|}))) ↔
    ∀ (X : Type) [Fintype X] [DecidableEq X] (Z : I → X → X → ℚ × ℚ),
    let W := fun i => Matrix.of fun x y => Complex.equivRealProdCLM.symm
      (((Z i x y).1:ℝ), ((Z i x y).2:ℝ))
    let h := fun i => ((W i)ᴴ * W i).trace.re
    (∀ i, 1/2 < h i) →
    let ρ := fun i => (↑((max (1/2:ℝ) (h i))⁻¹) : ℂ) • ((W i)ᴴ * W i)
    let B := Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (ρ i) * cfc Real.sqrt (ρ j)) * U).trace.re|})
    let p := fun i j : I => ∑ g : H,
      if g.val i = j then c g * ∏ k ∈ univ.erase i, B k (g.val k) else 0
    ∀ i j, i ≠ j → if (1/2:ℝ) = 1/2 then p i j + p j i ≤ 0 else p i j ≤ 0)))) ∧
    (SpecGate.decreasing_immanant_iff ∧ (SpecGate.decreasing_immanant_iff =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    (H : Subgroup (Perm I)) (U : H →* unitary (Matrix D D ℂ)) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let F := fun A : Matrix I I ℝ => ∑ g : H, χ g * ((∏ i, A i (g.val i) : ℝ) : ℂ)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    (F B).im = 0 ∧ (F C).im = 0 ∧ (F C).re ≤ (F B).re) ↔
    (a ≠ 1/2 → ∀ g, (χ g).im = 0) ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] (Z : I → X → X → ℚ × ℚ),
    let W := fun i => Matrix.of fun x y => Complex.equivRealProdCLM.symm
      (((Z i x y).1:ℝ), ((Z i x y).2:ℝ))
    let h := fun i => ((W i)ᴴ * W i).trace.re
    (∀ i, 1/2 < h i) →
    let ρ := fun i => (↑((max (1/2:ℝ) (h i))⁻¹) : ℂ) • ((W i)ᴴ * W i)
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let p := fun i j : I => ∑ g : H,
      if g.val i = j then (χ g).re * ∏ k ∈ univ.erase i, B k (g.val k) else 0
    ∀ i j, i ≠ j → if a = 1/2 then p i j + p j i ≤ 0 else p i j ≤ 0))))))))) ∧
((((    (SpecGate.unrotated_mixture_rate ∧ (SpecGate.unrotated_mixture_rate =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (x₀ : X) (_j : I × Y) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (p : I → ℝ) (a : ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 → a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, 0 < p i) → (∑ i, p i) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let D := C.permanent - B.permanent
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    let c := Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2)
    let K := Real.sqrt (6 * Real.sqrt (2*c) * ((Fintype.card I).choose 2 : ℝ) ^ (3/8:ℝ))
    let τ := ∑ i, (p i : ℂ) • ρ i
    let S := ∑ e, V e * τ * (V e)ᴴ
    let L := cfc (fun u : ℝ => (Real.sqrt u)⁻¹) S
    let G : Matrix (E × X) Y ℂ := Matrix.of fun u y => (cfc Real.sqrt τ * (V u.1)ᴴ * L) u.2 y
    let R : E ⊕ Y → Matrix X Y ℂ := Sum.elim (fun e => Matrix.of fun k y => G (e,k) y)
      (fun y => Matrix.single x₀ y (1 : ℂ) * (1-Gᴴ*G))
    let d := fun Z : Matrix X X ℂ => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    (∑ e, (R e)ᴴ * R e) = 1 ∧ ∀ i,
      (∑ e, R e * σ i * (R e)ᴴ) = cfc Real.sqrt τ * (∑ e, (V e)ᴴ * (L * σ i * L) * V e) * cfc Real.sqrt τ ∧
      p i * d ((∑ e, R e * σ i * (R e)ᴴ) - ρ i) ≤ K * D ^ (1/16:ℝ) ∧
      p i * d ((∑ e, R e * σ i * (R e)ᴴ) - ρ i) ≤ max 2 K * D ^ (1/24:ℝ)))) ∧
    (SpecGate.weighted_observable_contraction ∧ (SpecGate.weighted_observable_contraction =
    (∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (A : Matrix X X ℂ) (V : E → Matrix Y X ℂ) (U : Matrix Y Y ℂ),
    (∑ e, (V e)ᴴ * V e) = 1 → A.PosSemidef →
    let W := ∑ e, (V e)ᴴ * U * V e
    let B := ∑ e, V e * A * (V e)ᴴ
    (cfc Real.sqrt A * W * cfc Real.sqrt A * Wᴴ).trace.re ≤
      (cfc Real.sqrt B * U * cfc Real.sqrt B * Uᴴ).trace.re)))) ∧
(    (SpecGate.rotated_mixture_rate ∧ (SpecGate.rotated_mixture_rate =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (x₀ : X) (_j : I × Y) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (p : I → ℝ) (a t : ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 → a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, 0 < p i) → (∑ i, p i) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let D := C.permanent - B.permanent
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    let c := Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2)
    let K := Real.sqrt (6 * Real.sqrt (2*c) * ((Fintype.card I).choose 2 : ℝ) ^ (3/8:ℝ))
    let τ := ∑ i, (p i : ℂ) • ρ i
    let S := ∑ e, V e * τ * (V e)ᴴ
    let L := cfc (fun u : ℝ => (Real.sqrt u)⁻¹) S
    let G : Matrix (E × X) Y ℂ := Matrix.of fun u y => (cfc Real.sqrt τ * (V u.1)ᴴ * L) u.2 y
    let R : E ⊕ Y → Matrix X Y ℂ := Sum.elim (fun e => Matrix.of fun k y => G (e,k) y)
      (fun y => Matrix.single x₀ y (1 : ℂ) * (1-Gᴴ*G))
    let d := fun Z : Matrix X X ℂ => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    let u := fun t : ℝ => if h : τ.PosSemidef then
      let W := h.isHermitian.eigenvectorUnitary.val
      W * Matrix.diagonal (fun i => Complex.exp
        ((↑(t * Real.log (h.isHermitian.eigenvalues i)) : ℂ) * Complex.I)) * Wᴴ else 1
    let v := fun t : ℝ => if h : S.PosSemidef then
      let W := h.isHermitian.eigenvectorUnitary.val
      W * Matrix.diagonal (fun i => Complex.exp
        ((↑(t * Real.log (h.isHermitian.eigenvalues i)) : ℂ) * Complex.I)) * Wᴴ else 1
    let P := fun t e => u (-t) * R e * v t
    (∑ e, (P t e)ᴴ * P t e) = 1 ∧ ∀ i,
      p i * d ((∑ e, P t e * σ i * (P t e)ᴴ) - ρ i) ≤
        2 * Real.cosh (Real.pi*t) * (K * D ^ (1/16:ℝ)) ∧
      p i * d ((∑ e, P t e * σ i * (P t e)ᴴ) - ρ i) ≤
        2 * Real.cosh (Real.pi*t) * (max 1 K * D ^ (1/24:ℝ))))) ∧
    (SpecGate.complex_mellin_normalization ∧ (SpecGate.complex_mellin_normalization =
    (∀ t : ℝ, 0 < Real.pi / Real.cosh (Real.pi*t) ∧
    (∫ v : ℝ in Set.Ioi 0, Complex.exp ((↑(t * Real.log v) : ℂ) * Complex.I) *
      (↑((1:ℝ) * Real.rpowIntegrand₀₁ (1/2) v (1/1)) : ℂ)) =
        (↑(Real.pi / Real.cosh (Real.pi*t)) : ℂ)))))) ∧
((    (SpecGate.averaged_mixture_rate ∧ (SpecGate.averaged_mixture_rate =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (x₀ : X) (_j : I × Y) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (p : I → ℝ) (a : ℝ) (i : I),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 → a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, 0 < p i) → (∑ i, p i) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let D := C.permanent - B.permanent
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    let c := Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2)
    let K := Real.sqrt (6 * Real.sqrt (2*c) * ((Fintype.card I).choose 2 : ℝ) ^ (3/8:ℝ))
    let τ := ∑ i, (p i : ℂ) • ρ i
    let S := ∑ e, V e * τ * (V e)ᴴ
    let L := cfc (fun u : ℝ => (Real.sqrt u)⁻¹) S
    let G : Matrix (E × X) Y ℂ := Matrix.of fun u y => (cfc Real.sqrt τ * (V u.1)ᴴ * L) u.2 y
    let R : E ⊕ Y → Matrix X Y ℂ := Sum.elim (fun e => Matrix.of fun k y => G (e,k) y)
      (fun y => Matrix.single x₀ y (1 : ℂ) * (1-Gᴴ*G))
    let d := fun Z : Matrix X X ℂ => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    let u := fun t : ℝ => if h : τ.PosSemidef then
      let W := h.isHermitian.eigenvectorUnitary.val
      W * Matrix.diagonal (fun i => Complex.exp
        ((↑(t * Real.log (h.isHermitian.eigenvalues i)) : ℂ) * Complex.I)) * Wᴴ else 1
    let v := fun t : ℝ => if h : S.PosSemidef then
      let W := h.isHermitian.eigenvectorUnitary.val
      W * Matrix.diagonal (fun i => Complex.exp
        ((↑(t * Real.log (h.isHermitian.eigenvalues i)) : ℂ) * Complex.I)) * Wᴴ else 1
    let P := fun t e => u (-t) * R e * v t
    let A := Matrix.of fun k l => ∫ t : ℝ, (((Real.pi / 2 / Real.cosh (Real.pi*t)^2 : ℝ)) : ℂ) *
      (∑ e, P t e * σ i * (P t e)ᴴ) k l
    p i * d (A - ρ i) ≤ Real.pi * (max 1 K * D ^ (1/24:ℝ))))) ∧
    (SpecGate.rotation_probability ∧ (SpecGate.rotation_probability =
    ((∀ t : ℝ, 0 < Real.pi / 2 / Real.cosh (Real.pi*t)^2) ∧
    (∫ t : ℝ, Real.pi / 2 / Real.cosh (Real.pi*t)^2) = 1 ∧
    (∫ t : ℝ, (Real.pi / 2 / Real.cosh (Real.pi*t)^2) * Real.cosh (Real.pi*t)) = Real.pi / 2)))) ∧
(    (SpecGate.all_moment_cycle_criterion ∧ (SpecGate.all_moment_cycle_criterion =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ),
    u.IsHermitian → ((∀ (J : Type) [Fintype J] [DecidableEq J] (f : J → I),
    ∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let a := (1/2:ℝ)
    let A := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let H := fun M : Matrix I I ℝ => Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(M i j : ℂ)
    (H A).PosSemidef → (H B).PosSemidef →
    ((H A).submatrix f f).permanent.re ≤ ((H B).submatrix f f).permanent.re) ↔
    (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ (1:ℝ) ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re))))) ∧
(    (SpecGate.repeated_moment_recovery ∧ (SpecGate.repeated_moment_recovery =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] (_x : X)
    (J : Type) [Fintype J] [DecidableEq J] (f : J → I)
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (u : Matrix I I ℂ),
    (∀ i, (ρ i).PosSemidef) → (∑ e, (V e)ᴴ * V e) = 1 → u.IsHermitian → (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ (1:ℝ) ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re) →
    let a := (1/2:ℝ)
    let A := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let H := fun M : Matrix I I ℝ => Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(M i j : ℂ)
    Function.Surjective f → (∀ i j, u i j = 0 → A i j = B i j) →
    ((H A).submatrix f f).permanent.re ≤ ((H B).submatrix f f).permanent.re ∧
    (((H A).submatrix f f).permanent.re = ((H B).submatrix f f).permanent.re ↔
    ∃ R : E ⊕ Y → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧
    ∀ i, (∑ e, R e * σ i * (R e)ᴴ) = ρ i)))) ∧
    (SpecGate.inverse_moment_criterion ∧ (SpecGate.inverse_moment_criterion =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (s : I → ℝ),
    u.IsHermitian → (∀ i, s i ∈ Set.Ioo (0:ℝ) 1) → ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let a := (1/2:ℝ)
    let A := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let H := fun M : Matrix I I ℝ => Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(M i j : ℂ)
    let W := fun M : Matrix I I ℝ =>
      ∫⁻ z in {z : I → ℝ | ∀ i, 0 < z i}, ENNReal.ofReal
        (let D := Matrix.diagonal (fun i => (Real.sqrt (z i) : ℂ))
         let T := (1 : Matrix I I ℂ) - ((-1:ℝ):ℂ) • (D * H M * D)
         T.det.re⁻¹ * ∏ i, z i ^ (s i-1) / Real.Gamma (s i))
    (H A).PosSemidef → (H B).PosSemidef → W A ≤ W B) ↔
    (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ (-1:ℝ) ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re))))))))) ∧
(((    (SpecGate.inverse_moment_recovery ∧ (SpecGate.inverse_moment_recovery =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] (_x : X)
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (u : Matrix I I ℂ) (s : I → ℝ),
    (∀ i, (ρ i).PosSemidef) → (∑ e, (V e)ᴴ * V e) = 1 → u.IsHermitian → (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ (-1:ℝ) ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re) →
    (∀ i, 0 < s i) →
    let a := (1/2:ℝ)
    let A := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let H := fun M : Matrix I I ℝ => Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(M i j : ℂ)
    let W := fun M : Matrix I I ℝ =>
      ∫⁻ z in {z : I → ℝ | ∀ i, 0 < z i}, ENNReal.ofReal
        (let D := Matrix.diagonal (fun i => (Real.sqrt (z i) : ℂ))
         let T := (1 : Matrix I I ℂ) - ((-1:ℝ):ℂ) • (D * H M * D)
         T.det.re⁻¹ * ∏ i, z i ^ (s i-1) / Real.Gamma (s i))
    (H A).PosSemidef → (H B).PosSemidef →
    (∀ i j, u i j = 0 → A i j = B i j) →
    W A ≠ ⊤ →
    W A ≤ W B ∧
    (W A = W B ↔
    ∃ R : E ⊕ Y → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧
    ∀ i, (∑ e, R e * σ i * (R e)ᴴ) = ρ i)))) ∧
    (SpecGate.elementary_normal_support ∧ (SpecGate.elementary_normal_support =
    (∀ (G D : Type) [Group G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]
    (U : G →* unitary (Matrix D D ℂ)), (∀ W : Submodule ℂ (D → ℂ), (∀ g : G, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) → (¬∀ g, U g = 1) → (∀ g, g ≠ 1 → ((U g).val.trace / (Fintype.card D : ℂ)).re ≤ 0) →
    ∃ (N : Subgroup G) (p : ℕ), N.Normal ∧ p.Prime ∧ (∃ g ∈ N, g ≠ 1) ∧
      (∀ g, g ∈ N ↔ ((U g).val.trace / (Fintype.card D : ℂ)).re ≠ 0) ∧
      (∀ x : N, x^p = 1) ∧ (∀ x y : N, x*y = y*x) ∧
      ∀ K : Subgroup G, K.Normal → (∃ k ∈ K, k ≠ 1) → N ≤ K)))) ∧
(    (SpecGate.exceptional_character_test ∧ (SpecGate.exceptional_character_test =
    (∀ (G D : Type) [Group G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]
    (U : G →* unitary (Matrix D D ℂ)), (∀ W : Submodule ℂ (D → ℂ), (∀ g : G, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) → (¬∀ g, U g = 1) →
    ((∀ g, g ≠ 1 → ((U g).val.trace / (Fintype.card D : ℂ)).re ≤ 0) ↔
    ∃ N : Subgroup G, N.Normal ∧ (∃ g ∈ N, g ≠ 1) ∧
    ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (V : G →* unitary (Matrix J J ℂ)),
    (∀ W : Submodule ℂ (J → ℂ), (∀ g : G, ∀ v ∈ W, (V g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) → ((∃ g ∈ N, V g ≠ 1) ↔
      (∀ g, ((V g).val.trace / (Fintype.card J : ℂ)) = ((U g).val.trace / (Fintype.card D : ℂ))) ∨ (∀ g, ((V g).val.trace / (Fintype.card J : ℂ)) = star (((U g).val.trace / (Fintype.card D : ℂ))))))))) ∧
(    (SpecGate.three_column_cancellation ∧ (SpecGate.three_column_cancellation =
    (∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (A B C : Matrix X X ℂ), A.PosSemidef → B.PosSemidef → C.PosSemidef →
    B.trace.re = 1 → C.trace.re = 1 →
    ∀ t : ℝ, 0 ≤ t → (cfc Real.sqrt A * cfc Real.sqrt B).trace.re ≤ t^5 →
    (cfc Real.sqrt A * cfc Real.sqrt C).trace.re ≤ t^5 →
    ∀ T U V : Matrix X Y ℂ, ((1-Tᴴ*T).PosSemidef ∧ (1-T*Tᴴ).PosSemidef) → ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) → ((1-Vᴴ*V).PosSemidef ∧ (1-V*Vᴴ).PosSemidef) →
    (cfc Real.sqrt ((A*T)ᴴ*(A*T))).trace.re ≤ (cfc Real.sqrt ((A*T+B*U+C*V)ᴴ*(A*T+B*U+C*V))).trace.re + 6*t^2))) ∧
    (SpecGate.two_sided_residual ∧ (SpecGate.two_sided_residual =
    (∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (A B : Matrix X X ℂ) (V : E → Matrix Y X ℂ) (U : Matrix Y Y ℂ) (a : ℝ),
    A.PosSemidef → B.PosSemidef → (∑ e, (V e)ᴴ * V e) = 1 → a ∈ Set.Ioo (0:ℝ) 1 →
    let Φ := fun Z : Matrix X X ℂ => ∑ e, V e * Z * (V e)ᴴ
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    let c := Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2)
    ((cfc Real.sqrt (Φ A) * cfc Real.sqrt (Φ B) - Φ (cfc Real.sqrt A * cfc Real.sqrt B)) * U).trace.re^4 ≤
      c^4 * (((cfc (fun u : ℝ => u ^ a) (Φ A) * cfc (fun v : ℝ => v ^ (1-a)) (Φ B)).trace.re - (cfc (fun u : ℝ => u ^ a) (A) * cfc (fun v : ℝ => v ^ (1-a)) (B)).trace.re) *
        ((cfc (fun u : ℝ => u ^ a) (Φ B) * cfc (fun v : ℝ => v ^ (1-a)) (Φ A)).trace.re - (cfc (fun u : ℝ => u ^ a) (B) * cfc (fun v : ℝ => v ^ (1-a)) (A)).trace.re)) *
      ((Φ A * (Uᴴ * U)).trace.re * (Φ B * (Uᴴᴴ * Uᴴ)).trace.re))))))) ∧
((    (SpecGate.triple_fifth ∧ (SpecGate.triple_fifth =
    (∀ (X Y E : Type) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (ρ : Fin 3 → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → a ∈ Set.Ioo (0:ℝ) 1 → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    let c := Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2)
    let C₁ := 432*Real.sqrt c*(2880:ℝ)^(3/8:ℝ)
    let C₂ := 4*C₁/(1-((1:ℝ)/2)^(1/8:ℝ))
    let d := fun Z : Matrix X X ℂ => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    ∃ R : E ⊕ Y → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧ ∀ i,
      d ((∑ e, R e * σ i * (R e)ᴴ) - ρ i) ≤ 4*(2*C₂)^(8/5:ℝ) *
        (C.permanent - B.permanent) ^ (1/5:ℝ)))) ∧
    (SpecGate.optical_sector_pair ∧ (SpecGate.optical_sector_pair =
    (∀ (I D X : Type) [Fintype X] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)),
    (∀ W : Submodule ℂ (D → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let κ := (Fintype.card D : ℂ)^2 / (Fintype.card H : ℂ)
    let P := fun (v : I → X → ℂ) (w : I → X) =>
      κ * ∑ g : H, χ g * ∏ i, v i (w (g.val⁻¹ i))
    ∀ u v : I → X → ℂ,
    (∑ w, star (P u w)*P v w) = κ * ∑ g : H, χ g * ∏ i, ∑ x, star (u i x)*v (g.val i) x)))) ∧
(    (SpecGate.optical_sector_probability ∧ (SpecGate.optical_sector_probability =
    (∀ (I D X : Type) [Fintype X] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)),
    (∀ W : Submodule ℂ (D → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let κ := (Fintype.card D : ℂ)^2 / (Fintype.card H : ℂ)
    let P := fun (v : I → X → ℂ) (w : I → X) =>
      κ * ∑ g : H, χ g * ∏ i, v i (w (g.val⁻¹ i))
    ∀ v : I → X → ℂ, (∀ i, ∑ x, Complex.normSq (v i x) = 1) →
    (((∑ w, Complex.normSq (P v w) : ℝ):ℂ) =
      κ * ∑ g : H, χ g * ∏ i, ∑ x, star (v i x)*v (g.val i) x) ∧
    ∑ w, Complex.normSq (P v w) ≤ 1))) ∧
(    (SpecGate.seven_photon_obstruction ∧ (SpecGate.seven_photon_obstruction =
    (∀ z : ℂ, IsPrimitiveRoot z 5 →
    let s := fun i : Fin 7 => if i.val < 2 then (1:ℂ) else ((Real.sqrt 2 : ℝ):ℂ)⁻¹
    let v := fun i : Fin 7 =>
      ![s i * (![1,0,1,1,1,1,1] : Fin 7 → ℂ) i,
        s i * (![0,1,1,z,z^2,z^3,z^4] : Fin 7 → ℂ) i]
    let w := fun (i : Fin 7) (k : Fin 2 × Fin 2) => v i k.1 * star (v i k.2)
    let A := Matrix.of fun i j => ∑ k, star (v i k)*v j k
    let B := Matrix.of fun i j => ∑ k, star (w i k)*w j k
    A.permanent = 45 ∧ B.permanent = 6185/128 ∧
    ∀ u : Fin 7 → ℂ, (∀ i, Complex.normSq (u i) = 1/7) →
    let p := fun M : Matrix (Fin 7) (Fin 7) ℂ =>
      (∑ g : Perm (Fin 7), ∑ h : Perm (Fin 7), ∏ j, star (u (g j))*u (h j)*M (g j) (h j)) /
        ((Fintype.card (Fin 7)).factorial : ℂ)
    p B - p A = (425:ℂ)/(128*7^7)))) ∧
    (SpecGate.binary_word_necessity ∧ (SpecGate.binary_word_necessity =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (a : ℝ),
    (∀ W : Submodule ℂ (D → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    a ∈ Set.Ioo (0:ℝ) 1 →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let L := fun M : Matrix I I ℝ => ∑ g : H, (χ g).re * ∏ i, M i (g.val i)
    (∀ (X Y : Type) [Fintype X] [Fintype Y] (P : Matrix I X ℝ) (T : Matrix X Y ℝ),
      (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
      L (Matrix.of fun i j => ∑ x, (P*T) i x ^ a * (P*T) j x ^ (1-a)) ≤ L (Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a)))) →
    ∃ v : I → I,
      ((Fintype.card D : ℂ)^2 / (Fintype.card H : ℂ) *
        ∑ g : H, χ g * ∏ i, (if v i = v (g.val⁻¹ i) then (1:ℂ) else 0)) ≠ 0 ∧
      (univ.image v).card ≤ 2)))))))))) ∧
((((((    (SpecGate.symmetric_group_classification ∧ (SpecGate.symmetric_group_classification =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]
    (U : (⊤ : Subgroup (Perm I)) →* unitary (Matrix D D ℂ)) (a : ℝ),
    (∀ W : Submodule ℂ (D → ℂ), (∀ g : (⊤ : Subgroup (Perm I)), ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    a ∈ Set.Ioo (0:ℝ) 1 →
    let χ := fun g : (⊤ : Subgroup (Perm I)) => (U g).val.trace / (Fintype.card D : ℂ)
    let L := fun M : Matrix I I ℝ => ∑ g : (⊤ : Subgroup (Perm I)), (χ g).re * ∏ i, M i (g.val i)
    let F := fun A : Matrix I I ℝ => ∑ g : (⊤ : Subgroup (Perm I)), χ g * ((∏ i, A i (g.val i) : ℝ) : ℂ)
    let table := Fintype.card I ≤ 3 ∧ ∀ g : (⊤ : Subgroup (Perm I)), g ≠ 1 →
      (χ g).re = if Fintype.card I = 2 then -1 else
        if g.val.IsSwap then 0 else -(1/2)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    (F B).im = 0 ∧ (F C).im = 0 ∧ (F C).re ≤ (F B).re) ↔ table) ∧
    ((∀ (X Y : Type) [Fintype X] [Fintype Y] (P : Matrix I X ℝ) (T : Matrix X Y ℝ),
      (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
      L (Matrix.of fun i j => ∑ x, (P*T) i x ^ a * (P*T) j x ^ (1-a)) ≤ L (Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a)))) ↔ table) ∧
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    L (Matrix.of (fun i j => sSup {r : ℝ | ∃ W : Matrix Y Y ℂ,
        ((1-Wᴴ*W).PosSemidef ∧ (1-W*Wᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (σ i) * cfc Real.sqrt (σ j)) * W).trace.re|})) ≤ L (Matrix.of (fun i j => sSup {r : ℝ | ∃ W : Matrix X X ℂ,
        ((1-Wᴴ*W).PosSemidef ∧ (1-W*Wᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (ρ i) * cfc Real.sqrt (ρ j)) * W).trace.re|}))) ↔ table)))) ∧
    (SpecGate.involution_generators ∧ (SpecGate.involution_generators =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (g : H),
    g*g = 1 → g ∈ Subgroup.closure {k : H | k*k = 1 ∧ k ≠ 1 ∧
      ∀ b : H, b ≠ 1 → (∀ i, b.val i = i ∨ b.val i = k.val i) → b = k})))) ∧
(    (SpecGate.abelian_matching_necessity ∧ (SpecGate.abelian_matching_necessity =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (a : ℝ),
    (∀ W : Submodule ℂ (D → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    a ∈ Set.Ioo (0:ℝ) 1 →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let L := fun M : Matrix I I ℝ => ∑ g : H, (χ g).re * ∏ i, M i (g.val i)
    let primitive := fun g : H => g*g = 1 ∧ g ≠ 1 ∧
      ∀ k : H, k ≠ 1 → (∀ i, k.val i = i ∨ k.val i = g.val i) → k = g
    let good := (∀ g, primitive g → χ g = -1) ∧
      ∀ g k : H, primitive g → primitive k → g ≠ k → Disjoint g.val.support k.val.support
    (∀ x y : H, x*y = y*x) → (∀ (X Y : Type) [Fintype X] [Fintype Y] (P : Matrix I X ℝ) (T : Matrix X Y ℝ),
      (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
      L (Matrix.of fun i j => ∑ x, (P*T) i x ^ a * (P*T) j x ^ (1-a)) ≤ L (Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a)))) → good))) ∧
    (SpecGate.exponent_two_classification ∧ (SpecGate.exponent_two_classification =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (a : ℝ),
    (∀ W : Submodule ℂ (D → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    a ∈ Set.Ioo (0:ℝ) 1 →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let L := fun M : Matrix I I ℝ => ∑ g : H, (χ g).re * ∏ i, M i (g.val i)
    let F := fun A : Matrix I I ℝ => ∑ g : H, χ g * ((∏ i, A i (g.val i) : ℝ) : ℂ)
    let primitive := fun g : H => g*g = 1 ∧ g ≠ 1 ∧
      ∀ k : H, k ≠ 1 → (∀ i, k.val i = i ∨ k.val i = g.val i) → k = g
    let good := (∀ g, primitive g → χ g = -1) ∧
      ∀ g k : H, primitive g → primitive k → g ≠ k → Disjoint g.val.support k.val.support
    (∀ g : H, g*g = 1) →
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    (F B).im = 0 ∧ (F C).im = 0 ∧ (F C).re ≤ (F B).re) ↔ good) ∧
    ((∀ (X Y : Type) [Fintype X] [Fintype Y] (P : Matrix I X ℝ) (T : Matrix X Y ℝ),
      (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
      L (Matrix.of fun i j => ∑ x, (P*T) i x ^ a * (P*T) j x ^ (1-a)) ≤ L (Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a)))) ↔ good) ∧
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    L (Matrix.of (fun i j => sSup {r : ℝ | ∃ W : Matrix Y Y ℂ,
        ((1-Wᴴ*W).PosSemidef ∧ (1-W*Wᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (σ i) * cfc Real.sqrt (σ j)) * W).trace.re|})) ≤ L (Matrix.of (fun i j => sSup {r : ℝ | ∃ W : Matrix X X ℂ,
        ((1-Wᴴ*W).PosSemidef ∧ (1-W*Wᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (ρ i) * cfc Real.sqrt (ρ j)) * W).trace.re|}))) ↔ good)))))) ∧
((    (SpecGate.matching_factorization ∧ (SpecGate.matching_factorization =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)),
    (∀ W : Submodule ℂ (D → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let primitive := fun g : H => g*g = 1 ∧ g ≠ 1 ∧
      ∀ k : H, k ≠ 1 → (∀ i, k.val i = i ∨ k.val i = g.val i) → k = g
    let good := (∀ g, primitive g → χ g = -1) ∧
      ∀ g k : H, primitive g → primitive k → g ≠ k → Disjoint g.val.support k.val.support
    (∀ x y : H, x*y = y*x) → good → ∀ A : Matrix I I ℝ, (∀ i, A i i = 1) →
    ∑ g ∈ univ.filter (fun g : H => g*g = 1 ∧ g.val.support ⊆ univ), (χ g).re * ∏ i, A i (g.val i) =
      ∏ k ∈ @Finset.filter H (fun k : H => primitive k ∧ k.val.support ⊆ univ) (fun _ => @instDecidableAnd _ _ (Classical.propDecidable _) inferInstance) univ, (1-∏ i, A i (k.val i))))) ∧
    (SpecGate.abelian_directed_classification ∧ (SpecGate.abelian_directed_classification =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (a : ℝ),
    (∀ W : Submodule ℂ (D → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    a ∈ Set.Ioo (0:ℝ) 1 →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let F := fun A : Matrix I I ℝ => ∑ g : H, χ g * ((∏ i, A i (g.val i) : ℝ) : ℂ)
    let primitive := fun g : H => g*g = 1 ∧ g ≠ 1 ∧
      ∀ k : H, k ≠ 1 → (∀ i, k.val i = i ∨ k.val i = g.val i) → k = g
    let good := (∀ g, primitive g → χ g = -1) ∧
      ∀ g k : H, primitive g → primitive k → g ≠ k → Disjoint g.val.support k.val.support
    (∀ x y : H, x*y = y*x) → a ≠ 1/2 →
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    (F B).im = 0 ∧ (F C).im = 0 ∧ (F C).re ≤ (F B).re) ↔ (∀ g : H, g*g = 1) ∧ good))))) ∧
(    (SpecGate.abelian_two_group_classification ∧ (SpecGate.abelian_two_group_classification =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)),
    (∀ W : Submodule ℂ (D → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let L := fun M : Matrix I I ℝ => ∑ g : H, (χ g).re * ∏ i, M i (g.val i)
    let F := fun A : Matrix I I ℝ => ∑ g : H, χ g * ((∏ i, A i (g.val i) : ℝ) : ℂ)
    let primitive := fun g : H => g*g = 1 ∧ g ≠ 1 ∧
      ∀ k : H, k ≠ 1 → (∀ i, k.val i = i ∨ k.val i = g.val i) → k = g
    let pairs := (∀ g, primitive g → χ g = -1) ∧
      ∀ g k : H, primitive g → primitive k → g ≠ k → Disjoint g.val.support k.val.support
    (∀ x y : H, x*y = y*x) → ∀ n : ℕ, Fintype.card H = 2^n →
    let good := pairs ∧ ∀ g : H, g*g ≠ 1 →
      ∑ k ∈ @Finset.filter H (fun k : H => ∀ i, k.val i = g.val i ∨ k.val i = g.val.symm i) (fun _ => Classical.propDecidable _) univ, (χ k).re = 0
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ (1/2:ℝ)) (ρ i) * cfc (fun v : ℝ => v ^ (1-(1/2:ℝ))) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ (1/2:ℝ)) (σ i) * cfc (fun v : ℝ => v ^ (1-(1/2:ℝ))) (σ j)).trace.re)
    (F B).im = 0 ∧ (F C).im = 0 ∧ (F C).re ≤ (F B).re) ↔ good) ∧
    ((∀ (X Y : Type) [Fintype X] [Fintype Y] (P : Matrix I X ℝ) (T : Matrix X Y ℝ),
      (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
      L (Matrix.of fun i j => ∑ x, (P*T) i x ^ (1/2:ℝ) * (P*T) j x ^ (1-(1/2:ℝ))) ≤ L (Matrix.of (fun i j => ∑ x, P i x ^ (1/2:ℝ) * P j x ^ (1-(1/2:ℝ))))) ↔ good) ∧
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    L (Matrix.of (fun i j => sSup {r : ℝ | ∃ W : Matrix Y Y ℂ,
        ((1-Wᴴ*W).PosSemidef ∧ (1-W*Wᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (σ i) * cfc Real.sqrt (σ j)) * W).trace.re|})) ≤ L (Matrix.of (fun i j => sSup {r : ℝ | ∃ W : Matrix X X ℂ,
        ((1-Wᴴ*W).PosSemidef ∧ (1-W*Wᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (ρ i) * cfc Real.sqrt (ρ j)) * W).trace.re|}))) ↔ good)))) ∧
(    (SpecGate.abelian_prime_divisors ∧ (SpecGate.abelian_prime_divisors =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (a : ℝ),
    (∀ W : Submodule ℂ (D → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    a ∈ Set.Ioo (0:ℝ) 1 →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let L := fun M : Matrix I I ℝ => ∑ g : H, (χ g).re * ∏ i, M i (g.val i)
    (∀ x y : H, x*y = y*x) → (∀ (X Y : Type) [Fintype X] [Fintype Y] (P : Matrix I X ℝ) (T : Matrix X Y ℝ),
      (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
      L (Matrix.of fun i j => ∑ x, (P*T) i x ^ a * (P*T) j x ^ (1-a)) ≤ L (Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a)))) →
    ∀ p : ℕ, p.Prime → p ∣ Fintype.card H → p ≤ 3))) ∧
    (SpecGate.alphabet_compression ∧ (SpecGate.alphabet_compression =
    (∀ (I X : Type) [Fintype I] [Fintype X] (P : Matrix I X ℝ) (a : ℝ),
    0 < a → (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → ∃ Q : Matrix I (Fin (if a = 1/2 then (Fintype.card I + 1).choose 2 else Fintype.card I ^ 2)) ℝ,
    (∀ i, (∀ x, 0 ≤ Q i x) ∧ ∑ x, Q i x = 1) ∧ Matrix.of (fun i j => ∑ x, Q i x ^ a * Q j x ^ (1-a)) = Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a))))))))) ∧
(((    (SpecGate.finite_alphabet_rows ∧ (SpecGate.finite_alphabet_rows =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    let L := fun M : Matrix I I ℝ => ∑ g : H, c g * ∏ i, M i (g.val i)
    ((∀ (X Y : Type) [Fintype X] [Fintype Y] (P : Matrix I X ℝ) (T : Matrix X Y ℝ),
      (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
      L (Matrix.of fun i j => ∑ x, (P*T) i x ^ a * (P*T) j x ^ (1-a)) ≤ L (Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a)))) ↔
    ∀ (Z : I → Fin (if a = 1/2 then (Fintype.card I + 1).choose 2 else Fintype.card I ^ 2) → ℚ),
    let h := fun i => ∑ x, (Z i x : ℝ)^2
    (∀ i, 1/2 < h i) →
    let P := Matrix.of fun i x => (Z i x : ℝ)^2 / max (1/2:ℝ) (h i)
    let B := Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a))
    let p := fun i j : I => ∑ g : H,
      if g.val i = j then c g * ∏ k ∈ univ.erase i, B k (g.val k) else 0
    ∀ i j, i ≠ j → if a = 1/2 then p i j + p j i ≤ 0 else p i j ≤ 0)))) ∧
    (SpecGate.classical_arithmetic_test ∧ (SpecGate.classical_arithmetic_test =
    (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (H : Subgroup (Perm I)) (c : H → ℝ) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    let L := fun M : Matrix I I ℝ => ∑ g : H, c g * ∏ i, M i (g.val i)
    ((∀ (X Y : Type) [Fintype X] [Fintype Y] (P : Matrix I X ℝ) (T : Matrix X Y ℝ),
      (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
      L (Matrix.of fun i j => ∑ x, (P*T) i x ^ a * (P*T) j x ^ (1-a)) ≤ L (Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a)))) ↔
    let X := Fin (if a = 1/2 then (Fintype.card I + 1).choose 2 else Fintype.card I ^ 2)
    ∀ l : ℕ, 1 ≤ l →
    ∀ m : ℕ, 1 ≤ m → ∀ (u v : I × X × Bool → ℕ) (i j : I), i ≠ j →
    let S := Set.Icc (fun _ : I × X × Bool => (-1:ℝ)) (fun _ => 1)
    let w := fun x : I × X × Bool → ℝ => ∏ k, (1+x k)^(u k)*(1-x k)^(v k)
    let R := fun (t : ℝ) (n : ℕ) => ∏ k ∈ range n, (1-t/((k:ℝ)+1))
    let P := fun (t : ℝ) (A : Matrix X X ℂ) => ∑ k ∈ range m,
      (↑(R t k*t/((k:ℝ)+1) : ℝ) : ℂ) • (1-(1-A)^(k+1))
    let f := fun x : I × X × Bool → ℝ =>
      let x := fun p : I × X × X × Bool =>
        if p.2.1 = p.2.2.1 then x (p.1,p.2.1,p.2.2.2) else 0
      let W := fun i : I => Matrix.of fun j k : X => (↑((2*(Fintype.card X:ℝ))⁻¹) : ℂ) *
        ((x (i,j,k,false):ℂ) + (x (i,j,k,true):ℂ)*Complex.I)
      let A := fun i => (↑(∑ k ∈ range l, (1-((W i)ᴴ * W i).trace.re)^k : ℝ) : ℂ) • (W i*(W i)ᴴ)
      let B := Matrix.of fun i j => if i = j then (1:ℝ) else
        (P a (A i) * P (1-a) (A j)).trace.re
      let p := fun i j : I => ∑ g : H, if g.val i = j then
        c g * ∏ k ∈ univ.erase i, B k (g.val k) else 0
      if a = 1/2 then p i j + p j i else p i j
    (∫ x in S, w x * f x)/(∫ x in S, w x) ≤
      2*Fintype.card I*(∑ g, |c g|)*(Fintype.card X * (R a m+R (1-a) m))))))) ∧
(    (SpecGate.quantum_arithmetic_test ∧ (SpecGate.quantum_arithmetic_test =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    let L := fun M : Matrix I I ℝ => ∑ g : H, c g * ∏ i, M i (g.val i)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    L (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)) ≤ L (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re))) ↔
    ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (l : ℕ), 1 ≤ l →
    ∀ m : ℕ, 1 ≤ m → ∀ (u v : I × X × X × Bool → ℕ) (i j : I), i ≠ j →
    let S := Set.Icc (fun _ : I × X × X × Bool => (-1:ℝ)) (fun _ => 1)
    let w := fun x : I × X × X × Bool → ℝ => ∏ k, (1+x k)^(u k)*(1-x k)^(v k)
    let R := fun (t : ℝ) (n : ℕ) => ∏ k ∈ range n, (1-t/((k:ℝ)+1))
    let P := fun (t : ℝ) (A : Matrix X X ℂ) => ∑ k ∈ range m,
      (↑(R t k*t/((k:ℝ)+1) : ℝ) : ℂ) • (1-(1-A)^(k+1))
    let f := fun x : I × X × X × Bool → ℝ =>
      let W := fun i : I => Matrix.of fun j k : X => (↑((2*(Fintype.card X:ℝ))⁻¹) : ℂ) *
        ((x (i,j,k,false):ℂ) + (x (i,j,k,true):ℂ)*Complex.I)
      let A := fun i => (↑(∑ k ∈ range l, (1-((W i)ᴴ * W i).trace.re)^k : ℝ) : ℂ) • (W i*(W i)ᴴ)
      let B := Matrix.of fun i j => if i = j then (1:ℝ) else
        (P a (A i) * P (1-a) (A j)).trace.re
      let p := fun i j : I => ∑ g : H, if g.val i = j then
        c g * ∏ k ∈ univ.erase i, B k (g.val k) else 0
      if a = 1/2 then p i j + p j i else p i j
    (∫ x in S, w x * f x)/(∫ x in S, w x) ≤
      2*Fintype.card I*(∑ g, |c g|)*(Fintype.card X * (R a m+R (1-a) m)))))) ∧
(    (SpecGate.fidelity_arithmetic_test ∧ (SpecGate.fidelity_arithmetic_test =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ),
    let L := fun M : Matrix I I ℝ => ∑ g : H, c g * ∏ i, M i (g.val i)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    L (Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix Y Y ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (σ i) * cfc Real.sqrt (σ j)) * U).trace.re|})) ≤ L (Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (ρ i) * cfc Real.sqrt (ρ j)) * U).trace.re|}))) ↔
    ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (l : ℕ), 1 ≤ l →
    ∀ m : ℕ, 1 ≤ m → ∀ (u v : I × X × X × Bool → ℕ) (i j : I), i ≠ j →
    let S := Set.Icc (fun _ : I × X × X × Bool => (-1:ℝ)) (fun _ => 1)
    let w := fun x : I × X × X × Bool → ℝ => ∏ k, (1+x k)^(u k)*(1-x k)^(v k)
    let R := fun (t : ℝ) (n : ℕ) => ∏ k ∈ range n, (1-t/((k:ℝ)+1))
    let P := fun (t : ℝ) (A : Matrix X X ℂ) => ∑ k ∈ range m,
      (↑(R t k*t/((k:ℝ)+1) : ℝ) : ℂ) • (1-(1-A)^(k+1))
    let f := fun x : I × X × X × Bool → ℝ =>
      let W := fun i : I => Matrix.of fun j k : X => (↑((2*(Fintype.card X:ℝ))⁻¹) : ℂ) *
        ((x (i,j,k,false):ℂ) + (x (i,j,k,true):ℂ)*Complex.I)
      let A := fun i => (↑(∑ k ∈ range l, (1-((W i)ᴴ * W i).trace.re)^k : ℝ) : ℂ) • (W i*(W i)ᴴ)
      let B := Matrix.of fun i j => if i = j then (1:ℝ) else
        (P (1/2) (A i*A j)).trace.re
      let p := fun i j : I => ∑ g : H, if g.val i = j then
        c g * ∏ k ∈ univ.erase i, B k (g.val k) else 0
      if (1/2:ℝ) = 1/2 then p i j + p j i else p i j
    (∫ x in S, w x * f x)/(∫ x in S, w x) ≤
      2*Fintype.card I*(∑ g, |c g|)*(Fintype.card X * R (1/2) m))))) ∧
    (SpecGate.character_arithmetic_test ∧ (SpecGate.character_arithmetic_test =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let F := fun A : Matrix I I ℝ => ∑ g : H, χ g * ((∏ i, A i (g.val i) : ℝ) : ℂ)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    (F B).im = 0 ∧ (F C).im = 0 ∧ (F C).re ≤ (F B).re) ↔ (a ≠ 1/2 → ∀ g, (χ g).im = 0) ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (l : ℕ), 1 ≤ l →
    ∀ m : ℕ, 1 ≤ m → ∀ (u v : I × X × X × Bool → ℕ) (i j : I), i ≠ j →
    let S := Set.Icc (fun _ : I × X × X × Bool => (-1:ℝ)) (fun _ => 1)
    let w := fun x : I × X × X × Bool → ℝ => ∏ k, (1+x k)^(u k)*(1-x k)^(v k)
    let R := fun (t : ℝ) (n : ℕ) => ∏ k ∈ range n, (1-t/((k:ℝ)+1))
    let P := fun (t : ℝ) (A : Matrix X X ℂ) => ∑ k ∈ range m,
      (↑(R t k*t/((k:ℝ)+1) : ℝ) : ℂ) • (1-(1-A)^(k+1))
    let f := fun x : I × X × X × Bool → ℝ =>
      let W := fun i : I => Matrix.of fun j k : X => (↑((2*(Fintype.card X:ℝ))⁻¹) : ℂ) *
        ((x (i,j,k,false):ℂ) + (x (i,j,k,true):ℂ)*Complex.I)
      let A := fun i => (↑(∑ k ∈ range l, (1-((W i)ᴴ * W i).trace.re)^k : ℝ) : ℂ) • (W i*(W i)ᴴ)
      let B := Matrix.of fun i j => if i = j then (1:ℝ) else
        (P a (A i) * P (1-a) (A j)).trace.re
      let p := fun i j : I => ∑ g : H, if g.val i = j then
        (χ g).re * ∏ k ∈ univ.erase i, B k (g.val k) else 0
      if a = 1/2 then p i j + p j i else p i j
    (∫ x in S, w x * f x)/(∫ x in S, w x) ≤
      2*Fintype.card I*(Fintype.card H:ℝ)*(Fintype.card X * (R a m+R (1-a) m))))))))) ∧
((    (SpecGate.cube_polynomial_average ∧ (SpecGate.cube_polynomial_average =
    (∀ (J K : Type) [Fintype J] [Fintype K] (c : K → ℝ) (n : K → J → ℕ),
    (∫ x in Set.Icc (fun _ : J => (-1:ℝ)) (fun _ => 1), ∑ k, c k * ∏ j, (x j)^(n k j)) / 2^(Fintype.card J) =
    ∑ k, c k * ∏ j, (if Even (n k j) then 1/((n k j:ℝ)+1) else 0)))) ∧
    (SpecGate.power_tail_control ∧ (SpecGate.power_tail_control =
    (∀ (a x : ℝ) (m : ℕ), a ∈ Set.Ioo (0:ℝ) 1 → x ∈ Set.Icc (0:ℝ) 1 →
    let R := fun n : ℕ => ∏ j ∈ range n, (1-a/((j:ℝ)+1))
    let P := ∑ j ∈ range m, (R j*a/((j:ℝ)+1))*(1-(1-x)^(j+1))
    0 ≤ x^a - P ∧ x^a - P ≤ R m)))) ∧
(    (SpecGate.five_letter_classification ∧ (SpecGate.five_letter_classification =
    (∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (a : ℝ),
    (∀ W : Submodule ℂ (D → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    a ∈ Set.Ioo (0:ℝ) 1 → Fintype.card I ≤ 5 →
    let χ := fun g : H => (U g).val.trace / (Fintype.card D : ℂ)
    let L := fun M : Matrix I I ℝ => ∑ g : H, (χ g).re * ∏ i, M i (g.val i)
    let F := fun A : Matrix I I ℝ => ∑ g : H, χ g * ((∏ i, A i (g.val i) : ℝ) : ℂ)
    let r : ℝ := if ∀ g, (χ g).im = 0 then 1 else 2
    let good := (∀ g : H, g = 1) ∨
      (∃ N : Subgroup H, N.Normal ∧ (∃ g ∈ N, U g ≠ 1) ∧
        (Fintype.card H : ℝ)*((Fintype.card N : ℝ)-1) =
          (Fintype.card N : ℝ)*(r*(Fintype.card D : ℝ)^2)) ∨
      (∃ A B : Subgroup H, (∃ x : A, x.val ≠ 1) ∧ (∃ y : B, y.val ≠ 1) ∧
        Function.Bijective (fun p : A × B => p.1.val * p.2.val) ∧
        (∀ x : A, x.val ≠ 1 → (χ x.val).re ≤ 0) ∧
        (∀ y : B, y.val ≠ 1 → (χ y.val).re ≤ 0) ∧
        ∀ (x : A) (y : B), Disjoint x.val.val.support y.val.val.support ∧
          (χ (x.val*y.val)).re = (χ x.val).re * (χ y.val).re)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    (F B).im = 0 ∧ (F C).im = 0 ∧ (F C).re ≤ (F B).re) ↔ (a ≠ 1/2 → ∀ g, (χ g).im = 0) ∧ good) ∧
    ((∀ (X Y : Type) [Fintype X] [Fintype Y] (P : Matrix I X ℝ) (T : Matrix X Y ℝ),
      (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
      L (Matrix.of fun i j => ∑ x, (P*T) i x ^ a * (P*T) j x ^ (1-a)) ≤ L (Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a)))) ↔ good) ∧
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    L (Matrix.of (fun i j => sSup {r : ℝ | ∃ W : Matrix Y Y ℂ,
        ((1-Wᴴ*W).PosSemidef ∧ (1-W*Wᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (σ i) * cfc Real.sqrt (σ j)) * W).trace.re|})) ≤ L (Matrix.of (fun i j => sSup {r : ℝ | ∃ W : Matrix X X ℂ,
        ((1-Wᴴ*W).PosSemidef ∧ (1-W*Wᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (ρ i) * cfc Real.sqrt (ρ j)) * W).trace.re|}))) ↔ good)))) ∧
(    (SpecGate.finite_census_certificates ∧ (SpecGate.finite_census_certificates =
    (∃ (book : ℕ → ℕ) (table : ℕ → ℕ) (inventory : List ℕ) (joins : ℕ → List (ℕ × ℕ × ℕ × List ℕ)) (sizes : ℕ → ℕ) (clist : ℕ → List ℕ) (colour : ℕ → ℕ) (ctable : ℕ → List ℕ),
    let chunk (w i b : ℕ) : ℕ :=
      (w >>> (i*b)) % (1 <<< b)
    let marked (s i : ℕ) : Bool :=
      chunk s i 1 == 1
    let putBit (s i : ℕ) : ℕ :=
      s ||| (1 <<< i)
    let included (u v : ℕ) : Bool :=
      (u &&& v) == u
    let members (u : ℕ) : List ℕ :=
      (List.range 120).filter (marked u)
    let digit (i j : ℕ) : ℕ :=
      chunk (book i) j 3
    let times (i j : ℕ) : ℕ :=
      chunk (table i) j 7
    let inverseAt (i : ℕ) : ℕ :=
      (book i >>> 15) % 128
    let periodOf (i : ℕ) : ℕ :=
      (book i >>> 22) % 8
    let motion (i : ℕ) : ℕ :=
      (book i >>> 25) % 32
    let byPerm (k i : ℕ) : ℕ :=
      times (times k i) (inverseAt k)
    let bySet (k s : ℕ) : ℕ :=
      (members s).foldl (fun u i => putBit u (byPerm k i)) 0
    let pwr (g i : ℕ) : ℕ :=
      (List.range i).foldl (fun x _ => times x g) 0
    let validateCode (g : ℕ) : Bool :=
      let a := List.range 5
      let f := digit g
      let lower := fun j => ((a.drop (j+1)).filter (fun k => decide (f k < f j))).length
      let p := periodOf g
      (a.all fun i => decide (f i < 5) && (marked (motion g) i == (f i != i))) &&
        decide (a.map f).Nodup &&
        (24*lower 0 + 6*lower 1 + 2*lower 2 + lower 3 == g) &&
        decide (inverseAt g < 120) && (times (inverseAt g) g == 0) &&
        decide (0 < p ∧ p ≤ 6) && (600 % p == 0) && (pwr g p == 0) &&
        ((List.range (p-1)).all fun k => pwr g (k+1) != 0) &&
        ((List.range 120).all fun k => decide (times g k < 120) &&
          a.all fun j => digit (times g k) j == f (digit k j))
    let closedMask (s : ℕ) : Bool :=
      let h := members s
      marked s 0 && decide (s < 1 <<< 120) &&
        h.all fun i => h.all fun j => marked s (times i j)
    let joinClaim (s : ℕ) (w : ℕ × ℕ × ℕ × List ℕ) : Bool :=
      let g := w.1
      let t := w.2.1
      let k := w.2.2.1
      let q := bySet k t
      let step := fun (v i : ℕ) =>
        let a := i / 128
        let b := i % 128
        if decide (a < 120 ∧ b < 120) && marked v a && marked v b
        then putBit v (times a b) else putBit v 120
      let z := w.2.2.2.foldl step (putBit s g)
      decide (g < 120 ∧ k < 120) && inventory.contains t && included s q &&
        (s != q) && !(marked z 120) && included q z
    let extensionSet (s g : ℕ) : ℕ :=
      let h := members s
      h.foldl (fun v a => h.foldl (fun u b =>
        putBit (putBit u (times a (times g b))) (times a (times (inverseAt g) b))) v) 0
    let massAt (s j : ℕ) : ℕ :=
      chunk (sizes s) j 8
    let inventoryRule (s : ℕ) : Bool :=
      let conjugates := (List.range 120).map fun k => bySet k s
      let smaller := fun (j n : ℕ) =>
        let mass := massAt s j
        let orbit := conjugates.take n
        (mass * (orbit.filter (fun t => t == s)).length ==
          (if s < 1 <<< n then n else 0)) &&
        (if n = 120 then true else
          conjugates.all fun t => decide (1 <<< n ≤ t) || orbit.contains t)
      closedMask s && (conjugates.all fun t => decide (s ≤ t)) &&
        (joins s).all (joinClaim s) &&
        ((joins s).foldl (fun v w => v ||| extensionSet s w.1) s == (1 <<< 120)-1) &&
        smaller 0 1 && smaller 1 2 && smaller 2 6 && smaller 3 24 && smaller 4 120
    let degAt (r : ℕ) : ℕ :=
      r % 16
    let realAt (r : ℕ) : Bool :=
      marked r 4
    let kindAt (r : ℕ) : ℕ :=
      (r >>> 5) % 8
    let witnessAt (r : ℕ) : ℕ :=
      (r >>> 8) % (1 <<< 21)
    let eigenAt (r : ℕ) : ℕ :=
      (r >>> 29) % 1024
    let fieldValue (r i : ℕ) : ℕ :=
      chunk (r >>> 39) i 10
    let rationalAt (r i : ℕ) : ℤ :=
      (↑(chunk (r >>> 1239) (2*i) 6) : ℤ) - 32
    let irrationalAt (r i : ℕ) : ℤ :=
      (↑(chunk (r >>> 1239) (2*i+1) 6) : ℤ) - 32
    let classAt (s i : ℕ) : ℕ :=
      chunk (colour s) i 3
    let multAt (r i j : ℕ) : ℕ :=
      chunk (r >>> 2679) (6*i+j) 4
    let bigger (x y : ℤ) : Bool :=
      if 0 < y then decide (0 ≤ x ∨ x*x < 5*y*y)
      else decide (0 < x ∧ 5*y*y < x*x)
    let positiveAt (r g : ℕ) : Bool :=
      bigger (rationalAt r g) (irrationalAt r g)
    let cosFour (n j : ℕ) : ℤ :=
      if j = 0 then 4 else if 2*j = n then -4 else
        if n = 5 then -1 else if n = 4 then 0 else
        if n = 6 ∧ (j = 1 ∨ j = 5) then 2 else -2
    let surdFour (n j : ℕ) : ℤ :=
      if n ≠ 5 ∨ j = 0 then 0 else if j = 1 ∨ j = 4 then 1 else -1
    let liftRule (s r g : ℕ) : Bool :=
      let d := degAt r
      let n := periodOf g
      let js := List.range n
      let m := multAt r (classAt s g)
      let w := (7:ℕ)^(600 / n) % 601
      let coeff := fun j => ((js.map fun k =>
        fieldValue r (pwr g k) * (w ^ ((n - j)*k % n) % 601)).sum % 601)
      ((js.map m).sum == d) &&
        (js.all fun j => (n * m j) % 601 == coeff j) &&
        ((js.map fun j => (m j : ℤ) * cosFour n j).sum == rationalAt r g) &&
        ((js.map fun j => (m j : ℤ) * surdFour n j).sum == irrationalAt r g)
    let reflects (s r g : ℕ) : Bool :=
      let n := periodOf g
      let m := multAt r (classAt s g)
      (List.range n).all fun j => m j == m ((n-j) % n)
    let centralRule (s r g : ℕ) : Bool :=
      let h := members s
      let d := degAt r
      let f := fieldValue r
      let inv := inverseAt
      let square := (h.map fun k => f (inv k) * f (inv (times (inv k) g))).sum
      let applyCenter := (h.map fun k => 2^(classAt s (times g (inv k))) * f (inv k)).sum
      let fibre := fun k =>
        let j := byPerm k g
        (f j == f g) && (rationalAt r j == rationalAt r g) &&
          (irrationalAt r j == irrationalAt r g)
      (h.all fibre) && (d*square % 601 == h.length * f (inv g) % 601) &&
        (applyCenter % 601 == eigenAt r * f (inv g) % 601) && liftRule s r g
    let normalRule (s r : ℕ) : Bool :=
      let h := members s
      let d := degAt r
      let nonzero := fun g => (rationalAt r g != 0) || (irrationalAt r g != 0)
      let supp := (h.filter nonzero).foldl putBit 0
      let m := (members supp).length
      decide (1 < m) && closedMask supp &&
        (h.all fun g => bySet g supp == supp) &&
        (h.length * (m-1) == m * (if realAt r then 1 else 2) * d*d) &&
        (h.all fun g => (g == 0) || ((irrationalAt r g == 0) &&
          (rationalAt r g * (↑(m-1) : ℤ) == if marked supp g then -4*(d:ℤ) else 0)))
    let productRule (s r : ℕ) : Bool :=
      let h := members s
      let v := witnessAt r
      let a := h.filter fun i => included (motion i) v
      let b := h.filter fun i => (motion i &&& v) == 0
      let ok := fun i => (i == 0) || !(positiveAt r i)
      decide (1 < a.length ∧ 1 < b.length) && (a.length*b.length == h.length) &&
        a.all ok && b.all ok && (h.all fun i => irrationalAt r i == 0) &&
        (a.all fun i => b.all fun j => (4 * (degAt r : ℤ) * rationalAt r (times i j) ==
          rationalAt r i * rationalAt r j))
    let oneCycle (g : ℕ) : Bool :=
      let places := (List.range 5).filter (marked (motion g))
      let reach := fun i => ((List.range (periodOf g)).map fun j => digit (pwr g j) i)
      places.any fun i => places.all fun j => (reach i).contains j
    let partRule (s r : ℕ) : Bool :=
      let w := witnessAt r
      let i := (w / 8) % 8
      let j := w % 8
      let f := fun k => chunk (w / 64) k 3
      let h := (members s).filter fun g => (List.range 5).all fun k => f (digit g k) == f k
      let test := fun (p : ℕ → ℤ) => (h.map fun g =>
        (if digit g i = j then p g else 0) + (if digit g j = i then p g else 0)).sum
      decide (i < j ∧ j < 5) && (f i == f j) && bigger (test (rationalAt r)) (test (irrationalAt r))
    let tagRule (s r : ℕ) : Bool :=
      let h := members s
      let k := kindAt r
      let g := witnessAt r
      let bad := fun i => (i != 0) && positiveAt r i
      if s = 1 then k == 0
      else if !(h.any bad) then (k == 1) && normalRule s r
      else if k = 2 then productRule s r
      else if k = 3 then marked s g && bad g && oneCycle g
      else (k == 4) && (h.all fun i => !(bad i && oneCycle i)) && partRule s r
    let rowRule (s r : ℕ) : Bool :=
      let h := members s
      let cls := clist s
      let d := degAt r
      let inner := fun t => (h.map fun i => fieldValue r i * fieldValue t (inverseAt i)).sum % 601
      decide (0 < d ∧ d*d ≤ h.length ∧ eigenAt r < 601) &&
        (fieldValue r 0 == d) && (cls.all (centralRule s r)) &&
        (realAt r == cls.all (reflects s r)) &&
        ((ctable s).all fun t => inner t == if t = r then h.length else 0) && tagRule s r
    let checkClasses (s : ℕ) : Bool :=
      let h := members s
      let cls := clist s
      let orbit := fun g => h.foldl (fun v k => putBit v (byPerm k g)) 0
      let rows := ctable s
      ((cls.zipIdx).all fun p => marked s p.1 &&
        (h.all fun k => classAt s (byPerm k p.1) == p.2)) &&
        (cls.foldl (fun v g => v ||| orbit g) 0 == s) &&
        (rows.length == cls.length) && decide (rows.map eigenAt).Nodup &&
        ((rows.map fun r => degAt r * degAt r).sum == h.length) && rows.all (rowRule s)
    let censusLine (j : ℕ) : List ℕ :=
      let groups := inventory.map fun s => massAt s j
      let count := fun (p : ℕ → Bool) =>
        (inventory.map fun s => massAt s j * ((ctable s).filter p).length).sum
      let howMany := fun i => count (fun r => kindAt r == i)
      [groups.sum,(groups.filter fun k => k != 0).length,count (fun _ => true),
       howMany 0,howMany 1,howMany 2,howMany 3,howMany 4,
       count (fun r => realAt r && decide (kindAt r ≤ 2))]
    Nat.Prime 601 ∧
    (7:ℕ)^600 % 601 = 1 ∧ (7:ℕ)^300 % 601 ≠ 1 ∧
    (7:ℕ)^200 % 601 ≠ 1 ∧ (7:ℕ)^120 % 601 ≠ 1 ∧
    (List.range 120).all validateCode = true ∧
    inventory.Nodup ∧ 1 ∈ inventory ∧
    inventory.all inventoryRule = true ∧ inventory.all checkClasses = true ∧
    (List.range 5).map censusLine =
      [[1,1,1,1,0,0,0,0,1],[2,2,3,1,1,0,1,0,2],[6,4,13,1,6,0,6,0,5],
       [30,11,95,1,31,3,44,16,21],[156,19,617,1,121,45,369,81,97]]))) ∧
    (SpecGate.sample_sylvester ∧ (SpecGate.sample_sylvester =
    (let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qAll (n m : ℕ) (P : ℕ → ℕ → Bool) := (List.range n).all fun i => (List.range m).all (P i)
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qEyeSum (n : ℕ) (A : ℕ → ℕ → ℚ) := qSum n fun i => A i i
    let qTranspose (A : ℕ → ℕ → ℚ) (i j : ℕ) := A j i
    let qPlus (A : ℕ → ℕ → ℚ) (r : ℚ) (B : ℕ → ℕ → ℚ) (i j : ℕ) := A i j + r * B i j
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qSquare (n : ℕ) (A : ℕ → ℕ → ℚ) := qSum n fun i => qSum n fun j => (A i j)^2
    let qEq (n m : ℕ) (A B : ℕ → ℕ → ℚ) := qAll n m fun i j => A i j == B i j
    let qOuter (v : List ℚ) (i j : ℕ) := (v.getD i 0) * (v.getD j 0)
    let A := qOuter [1,0]
    let B := qOuter [3/5,4/5]
    let xopt := fun r : ℚ => qPlus A (-(r/(1+r))) (qTimes 2 A B)
    let U := qTable [[1/7,-2/9],[3/4,1/8]]
    let resid := fun (C X : ℕ → ℕ → ℚ) (r : ℚ) => qPlus (qTimes 2 A (qPlus qId (-1) X)) (-r) (qTimes 2 X C)
    let value := fun (X : ℕ → ℕ → ℚ) (r : ℚ) =>
      let Y := qPlus qId (-1) X
      qEyeSum 2 (qTimes 2 (qTranspose Y) (qTimes 2 A Y)) + r * qEyeSum 2 (qTimes 2 (qTimes 2 X B) (qTranspose X))
    let increaseQ := fun r : ℚ => value (qPlus (xopt r) 1 U) r - value (xopt r) r
    let penaltyQ := qSquare 2 (qTimes 2 A U)
    let Z := fun _ _ : ℕ => (0:ℚ)
    let z : ℚ := 7/2
    let baselineQ : List Bool :=
      [(qEq 2 2 (qPlus B 1 (qOuter [4/5,-3/5])) qId),
       (([1/3,1,7/2] : List ℚ).all fun r => qEq 2 2 (resid B (xopt r) r) Z && (increaseQ r == penaltyQ + r * qSquare 2 (qTimes 2 U B)) && (value (xopt r) r == 9*r/(25*(1+r))))]
    let mutationsQ : List Bool :=
      [(qEq 2 2 (resid (qOuter [0,1]) Z 1) Z),
       (qEq 2 2 (resid B (qTranspose (xopt z)) z) Z),
       (increaseQ z == penaltyQ),
       (value (xopt z) z == 9*z/25)]
    baselineQ.all id = true ∧ mutationsQ.length = 4 ∧ mutationsQ.all Bool.not = true)))))))) ∧
((((    (SpecGate.sample_whitening ∧ (SpecGate.sample_whitening =
    (let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qAll (n m : ℕ) (P : ℕ → ℕ → Bool) := (List.range n).all fun i => (List.range m).all (P i)
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qEyeSum (n : ℕ) (A : ℕ → ℕ → ℚ) := qSum n fun i => A i i
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qEq (n m : ℕ) (A B : ℕ → ℕ → ℚ) := qAll n m fun i j => A i j == B i j
    let qOuter (v : List ℚ) (i j : ℕ) := (v.getD i 0) * (v.getD j 0)
    let qTensor (m : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := A (i/m) (j/m) * B (i%m) (j%m)
    let qMarg (m : ℕ) (A : ℕ → ℕ → ℚ) (i j : ℕ) := qSum m fun k => A (m*i+k) (m*j+k)
    let qChannel (n m : ℕ) (A : ℕ → ℕ → ℚ) := (List.range n).all fun i => (qSum m (A i) == 1) && (List.range m).all fun j => decide (0 ≤ A i j)
    let jointQ := qOuter [3/5,0,0,4/5]
    let small := qMarg 2 jointQ
    let invQ := qTable [[5/3,0],[0,5/4]]
    let whitenQ := qTensor 2 qId invQ
    let sourceQ := qTensor 4 qId jointQ
    let liftQ := fun C : ℕ → ℕ → ℚ => qTimes 8 sourceQ (qTimes 8 (qTensor 2 C qId) sourceQ)
    let lastQ := qTensor 4 (qOuter [4/5,-3/5]) jointQ
    let reducedQ := qMarg 2 lastQ
    let W := qOuter [1,0,0,1]
    let T := qTensor 2 small qId
    let baselineQ : List Bool :=
      [(qEq 2 2 (qTimes 2 invQ (qTimes 2 small invQ)) qId),
       (([[1,0],[0,1],[3/5,4/5],[4/5,-3/5]] : List (List ℚ)).all fun v => let A := qTensor 4 (qOuter v) jointQ; qEq 8 8 (liftQ (qTimes 4 whitenQ (qTimes 4 (qMarg 2 A) whitenQ))) A)]
    let mutationsQ : List Bool :=
      [(qEq 8 8 (liftQ reducedQ) lastQ),
       (qEyeSum 4 (qTensor 2 reducedQ qId) == 1),
       (qEq 4 4 (qTimes 4 W T) (qTimes 4 T W)),
       (qChannel 2 2 (qTable [[2,-1],[0,1]])),
       (qChannel 2 2 (qTable [[1/2,0],[0,1]]))]
    baselineQ.all id = true ∧ mutationsQ.length = 5 ∧ mutationsQ.all Bool.not = true))) ∧
    (SpecGate.sample_collision ∧ (SpecGate.sample_collision =
    (let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qTranspose (A : ℕ → ℕ → ℚ) (i j : ℕ) := A j i
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qDot (n : ℕ) (A : ℕ → ℕ → ℚ) := qTimes n A (qTranspose A)
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let R := qTable [[3/5,4/5],[4/5,3/5]]
    let h := qDot 2 R 0 1
    let tv := qSum 2 fun i => |R 0 i ^ 2 - R 1 i ^ 2|
    let epsQ : ℚ := 1/17
    let eraseQ := qEdge qId 0 1 epsQ
    let asym := qTable [[1,1/16],[1/4,1]]
    let diff := qPer 2 asym - 1
    let baselineQ : List Bool :=
      [(h == 24/25),
       ((tv/2)^2 == 1-h*h),
       (qPer 2 eraseQ - 1 == epsQ^2),
       (diff == 1/64)]
    let mutationsQ : List Bool :=
      [(tv/2 == (1-h*h)^2),
       (tv/2 == tv),
       (epsQ == qPer 2 eraseQ - 1),
       (asym 0 1 == asym 1 0),
       (diff == (asym 1 0)^2),
       (decide ((asym 1 0)^2 ≤ diff))]
    baselineQ.all id = true ∧ mutationsQ.length = 6 ∧ mutationsQ.all Bool.not = true)))) ∧
(    (SpecGate.sample_flag ∧ (SpecGate.sample_flag =
    (let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qTranspose (A : ℕ → ℕ → ℚ) (i j : ℕ) := A j i
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qDot (n : ℕ) (A : ℕ → ℕ → ℚ) := qTimes n A (qTranspose A)
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let t : ℚ := 20/101
    let c : ℚ := 99/101
    let vectorsQ := qTable [[c,0,t],[c,0,-t],[0,c,t],[0,c,-t]]
    let afterQ := fun i j => (qDot 3 vectorsQ i j)^2
    let beforeQ := fun i j : ℕ => if i/2 = j/2 then afterQ i j else 0
    let gapQ := qPer 4 afterQ - qPer 4 beforeQ
    let baselineQ : List Bool :=
      [(t^2+c^2 == 1),
       (decide (4*t^8 ≤ gapQ ∧ gapQ ≤ 24*t^8)),
       (afterQ 0 1 == (1-2*t*t)^2),
       (afterQ 0 2 == t^4),
       (decide ((2:ℚ) < (3/2)^2))]
    let mutationsQ : List Bool :=
      [(decide ((c*t/2)^4 ≤ gapQ)),
       (gapQ == 4*t^8),
       (32*c*c*t*t == (8*c*t)^2),
       (beforeQ 1 3 == afterQ 1 3)]
    baselineQ.all id = true ∧ mutationsQ.length = 4 ∧ mutationsQ.all Bool.not = true))) ∧
    (SpecGate.sample_small_state ∧ (SpecGate.sample_small_state =
    (let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let evenQ := fun k : ℕ => ((List.range (2*k)).map fun j => (1 - 2*((j:ℚ)+1))/(2*((j:ℚ)+1))).prod
    let x : ℚ := 7/25
    let sqQ := (1/(1+x)+1/(1-x)+50/24)/4
    let t : ℚ := 1/16
    let A := qEdge qId 0 1 (1-t*t)
    let B := qEdge A 0 2 (t^2/4)
    let lossQ := qPer 3 B - qPer 3 A
    let baselineQ : List Bool :=
      [(evenQ 1 == 3/8),
       (evenQ 2 == 35/128),
       ([1,2,3,4].all fun i => decide (0 < evenQ i)),
       (sqQ == 1225/1152),
       (lossQ == t^5),
       (decide (2*(t/16)+2*t*t+t/2 < 2*t))]
    let mutationsQ : List Bool :=
      [(evenQ 1 == -1/8),
       (2*evenQ 1 == evenQ 1),
       ((1-x)^2 * sqQ == (1-x)^2),
       (lossQ == t^4),
       (decide (t/16 ≥ t))]
    baselineQ.all id = true ∧ mutationsQ.length = 5 ∧ mutationsQ.all Bool.not = true))))) ∧
((    (SpecGate.sample_posterior ∧ (SpecGate.sample_posterior =
    (let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qEyeSum (n : ℕ) (A : ℕ → ℕ → ℚ) := qSum n fun i => A i i
    let qPlus (A : ℕ → ℕ → ℚ) (r : ℚ) (B : ℕ → ℕ → ℚ) (i j : ℕ) := A i j + r * B i j
    let qOuter (v : List ℚ) (i j : ℕ) := (v.getD i 0) * (v.getD j 0)
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qSign (g : List ℕ) : ℚ := (-1)^(((List.range g.length).map fun i => ((g.drop (i+1)).filter fun j => decide (j < qIdx g i)).length).sum)
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let qDet (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) qSign
    let qScale (c : ℚ) (A : ℕ → ℕ → ℚ) (i j : ℕ) := c * A i j
    let etaQ : ℚ := 1/17
    let pathQ := fun n : ℕ => ((List.range (n-1)).foldl (fun p _ => (p.2,p.2+etaQ^4*p.1)) ((1,1) : ℚ × ℚ)).2
    let pairList := (List.range 9).flatMap fun i => ((List.range 9).filter fun j => decide (i < j)).map fun j => (i,j)
    let entryQ := fun (i : ℕ) (e : ℕ × ℕ) => if i = e.1 ∨ i = e.2 then (1:ℚ)/8 else 0
    let successQ := (pairList.map fun e => ((List.range 9).map fun i => entryQ i e).foldl max 0).sum / 9
    let affQ : ℚ := 9/25
    let fidQ : ℚ := 3/5
    let posteriorQ := qScale (1/34) (qPlus (qScale 25 (qOuter [1,0])) 9 (qOuter [3/5,4/5]))
    let detQ := qDet 2 posteriorQ
    let lowerQ := 2*(1-(1-17/25*detQ)^80)
    let baselineQ : List Bool :=
      [([2,3,4,5,6,7].all fun n => pathQ n == qSum (n/2+1) (fun k => ((n-k).choose k : ℚ)*etaQ^(4*k))),
       ((List.range 9).all fun i => ((pairList.map (entryQ i)).sum == 1) && pairList.all fun e => decide (0 ≤ entryQ i e)),
       (successQ == 1/2),
       (fidQ^2 - affQ^2 == 144/625),
       (detQ == 144/1156),
       (qEyeSum 2 posteriorQ == 1),
       (decide (199/100 < lowerQ))]
    let mutationsQ : List Bool :=
      [(pathQ 7 == 1+6*etaQ^4),
       (successQ == 1),
       (decide ((2-2*successQ)^4 ≤ 1/8)),
       (affQ == fidQ),
       (qPer 2 (qEdge qId 0 1 fidQ) - qPer 2 (qEdge qId 0 1 (3/5)) == 144/625),
       (detQ == 0),
       (decide (lowerQ ≤ 1))]
    baselineQ.all id = true ∧ mutationsQ.length = 7 ∧ mutationsQ.all Bool.not = true))) ∧
    (SpecGate.sample_three_letters ∧ (SpecGate.sample_three_letters =
    (let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qTranspose (A : ℕ → ℕ → ℚ) (i j : ℕ) := A j i
    let qPlus (A : ℕ → ℕ → ℚ) (r : ℚ) (B : ℕ → ℕ → ℚ) (i j : ℕ) := A i j + r * B i j
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qDot (n : ℕ) (A : ℕ → ℕ → ℚ) := qTimes n A (qTranspose A)
    let qChannel (n m : ℕ) (A : ℕ → ℕ → ℚ) := (List.range n).all fun i => (qSum m (A i) == 1) && (List.range m).all fun j => decide (0 ≤ A i j)
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qTriangle (a b c : ℚ) := qEdge (qEdge (qEdge qId 0 1 a) 1 2 b) 0 2 c
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qComp (g h : List ℕ) := h.map (qIdx g)
    let qFixed (g : List ℕ) : ℚ := qSum g.length fun i => qId i (qIdx g i)
    let qStd (g : List ℕ) : ℚ := qFixed g - 1
    let qSign (g : List ℕ) : ℚ := (-1)^(((List.range g.length).map fun i => ((g.drop (i+1)).filter fun j => decide (j < qIdx g i)).length).sum)
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let qDet (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) qSign
    let qMoments (G : List (List ℕ)) (f : List ℕ → ℚ) := ((G.map f).sum == 0) && ((G.map fun g => f g ^ 2).sum == (G.length : ℚ)) && (G.all fun t => G.all fun g => f (qComp t g) == f (qComp g t))
    let qScale (c : ℚ) (A : ℕ → ℕ → ℚ) (i j : ℕ) := c * A i j
    let symQ := qPerms 3
    let onesQ := fun _ _ : ℕ => (1:ℚ)
    let mergeQ := qEdge qId 0 1 1
    let pathQ := qTriangle (1/8) (1/8) 0
    let closedQ := qEdge pathQ 0 2 (1/128)
    let affQ := qPlus (qScale (1/100) (qDot 2 (qTable [[7,1],[5,5],[1,7]]))) (1/2) onesQ
    let baselineQ : List Bool :=
      [(qMoments symQ qStd),
       (decide (qDet 3 pathQ < qDet 3 closedQ)),
       (qChannel 2 3 (qTable [[49/100,1/2,1/100],[1/100,1/2,49/100]])),
       (qDet 3 affQ == 9/1250)]
    let mutationsQ : List Bool :=
      [(decide (qPer 3 mergeQ ≤ qPer 3 qId)),
       (decide (qDet 3 onesQ ≥ qDet 3 qId)),
       (decide (qStat onesQ symQ qStd ≥ qStat qId symQ qStd)),
       (decide (qStat mergeQ symQ qStd < 2)),
       (qStat qId symQ qStd == 1),
       (qStat qId symQ (fun _ => 1) == 0),
       (qMoments symQ (fun g => if g = [1,0,2] then 1 else qStd g)),
       (decide (qStat closedQ symQ qSign ≤ qStat pathQ symQ qSign)),
       (qDet 3 affQ == 0)]
    baselineQ.all id = true ∧ mutationsQ.length = 9 ∧ mutationsQ.all Bool.not = true)))) ∧
(    (SpecGate.sample_coverage ∧ (SpecGate.sample_coverage =
    (let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qTriangle (a b c : ℚ) := qEdge (qEdge (qEdge qId 0 1 a) 1 2 b) 0 2 c
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qRot (n k : ℕ) := (List.range n).map fun i => (i+k)%n
    let qSign (g : List ℕ) : ℚ := (-1)^(((List.range g.length).map fun i => ((g.drop (i+1)).filter fun j => decide (j < qIdx g i)).length).sum)
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qDet (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) qSign
    let rotQ := (List.range 3).map (qRot 3)
    let pairQ : List (List ℕ) := [[0,1,2],[1,0,2]]
    let graphQ := fun (G : List (List ℕ)) (m : ℕ) => (List.range 3).filter fun i =>
      G.any fun g => ((qIdx g i == (i+1)%3) || (qIdx g ((i+1)%3) == i)) && (List.range 3).all fun k =>
        let j := qIdx g k
        let e := if j = (k+1)%3 then k else j
        (j == k) || (e == i) || ((m >>> e) % 2 == 1)
    let denseQ := qTriangle 1 (3/5) (3/5)
    let orientedQ := fun i j : ℕ => if i = j then (1:ℚ) else if j = (i+1)%3 then 1/32 else 1/16
    let closedQ := qTriangle (1/8) (1/8) (1/128)
    let directionQ := qMono orientedQ (qRot 3 1) - qMono orientedQ (qRot 3 2)
    let offQ := qTable [[0,1],[1,0]]
    let baselineQ : List Bool :=
      [((graphQ rotQ 0).isEmpty),
       (graphQ rotQ 7 == [0,1,2]),
       (directionQ != 0),
       (qDet 2 offQ == -1)]
    let mutationsQ : List Bool :=
      [(decide (qStat (qEdge qId 0 1 1) rotQ (fun _ => 1) > 1)),
       (graphQ rotQ 7 == graphQ rotQ 0),
       (!((graphQ rotQ 3).contains 2)),
       (graphQ pairQ 7 == [0,1,2]),
       (qStat denseQ pairQ (fun _ => 1) != qStat (fun _ _ => 1) pairQ (fun _ => 1)),
       (directionQ == 0),
       (qMono closedQ (qRot 3 1) == -qMono closedQ (qRot 3 2)),
       (decide (qDet 2 offQ ≥ 0))]
    baselineQ.all id = true ∧ mutationsQ.length = 8 ∧ mutationsQ.all Bool.not = true))) ∧
(    (SpecGate.sample_four_letters ∧ (SpecGate.sample_four_letters =
    (let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qRot (n k : ℕ) := (List.range n).map fun i => (i+k)%n
    let qComp (g h : List ℕ) := h.map (qIdx g)
    let qFixed (g : List ℕ) : ℚ := qSum g.length fun i => qId i (qIdx g i)
    let qStd (g : List ℕ) : ℚ := qFixed g - 1
    let qSign (g : List ℕ) : ℚ := (-1)^(((List.range g.length).map fun i => ((g.drop (i+1)).filter fun j => decide (j < qIdx g i)).length).sum)
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qMoments (G : List (List ℕ)) (f : List ℕ → ℚ) := ((G.map f).sum == 0) && ((G.map fun g => f g ^ 2).sum == (G.length : ℚ)) && (G.all fun t => G.all fun g => f (qComp t g) == f (qComp g t))
    let qWords (n : ℕ) (l : List ℕ) := (List.range n).map fun i => 2*(i/2)+(i%2 + l.getD (i/2) 0)%2
    let symQ := qPerms 4
    let altQ := symQ.filter fun g => qSign g == 1
    let flipQ := qWords 4 [1,1]
    let bothQ := qEdge (qEdge qId 0 1 1) 2 3 1
    let pairCount := fun g : List ℕ =>
      qSum 4 (fun i => qSum 4 (fun j => if i < j then
        qId (qIdx g i) i * qId (qIdx g j) j + qId (qIdx g i) j * qId (qIdx g j) i else 0)) - qFixed g
    let prodQ := [[0,0],[0,1],[1,0],[1,1]].map (qWords 4)
    let trailQ := qEdge (qEdge qId 0 1 (2/5)) 2 3 (1/3)
    let S := qStat trailQ prodQ qSign
    let dihed := (List.range 4).flatMap fun k => [qRot 4 k,qComp (qRot 4 k) [2,1,0,3]]
    let planeQ := fun g : List ℕ => if g = qRot 4 0 then (2:ℚ) else if g = qRot 4 2 then -2 else 0
    let lineQ := fun g : List ℕ => (-1:ℚ)^((qIdx g 0)+(if qIdx g 1 = (qIdx g 0+1)%4 then 0 else 1))
    let baselineQ : List Bool :=
      [(qMoments altQ qStd),
       (qMoments symQ pairCount),
       (pairCount flipQ == 2),
       (S == (1-4/25)*(1-1/9)),
       (qMoments dihed planeQ),
       (qMoments dihed lineQ)]
    let mutationsQ : List Bool :=
      [(altQ.all fun g => (g == qRot 4 0) || decide (qStd g < 0)),
       (decide (qStat bothQ symQ pairCount ≤ 2)),
       (decide (qStd [0,2,1,3] ≤ 0)),
       (decide (qSign flipQ ≤ 0)),
       (S == (1:ℚ)-4/25-1/9),
       (planeQ (qRot 4 2) == 0),
       (decide (qStat bothQ dihed lineQ ≤ 1))]
    baselineQ.all id = true ∧ mutationsQ.length = 7 ∧ mutationsQ.all Bool.not = true))) ∧
    (SpecGate.sample_binomial ∧ (SpecGate.sample_binomial =
    (let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let tailQ := fun (b : ℚ) (n : ℕ) => ((List.range n).map fun j => 1-b/((j:ℚ)+1)).prod
    let massQ := fun (b : ℚ) (n : ℕ) => qSum n fun j => tailQ b j * b / ((j:ℚ)+1)
    let momentQ := fun j : ℕ => if j%2 = 0 then (1:ℚ)/((j:ℚ)+1) else 0
    let weightedQ := 2*(momentQ 1 + momentQ 2)/(momentQ 0 + momentQ 1)
    let baselineQ : List Bool :=
      [(([1/2,1/3,2/3,3/5] : List ℚ).all fun b => (List.range 12).all fun k => (massQ b (k+1) + tailQ b (k+1) == 1) && decide (0 < tailQ b (k+1))),
       (weightedQ == 2/3)]
    let mutationsQ : List Bool :=
      [(tailQ (3/5) 12 == 0),
       (weightedQ == 2*momentQ 1),
       (weightedQ == 1/3)]
    baselineQ.all id = true ∧ mutationsQ.length = 3 ∧ mutationsQ.all Bool.not = true))))))) ∧
(((    (SpecGate.sample_extensions ∧ (SpecGate.sample_extensions =
    (let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qRot (n k : ℕ) := (List.range n).map fun i => (i+k)%n
    let qComp (g h : List ℕ) := h.map (qIdx g)
    let qBlock (g h : List ℕ) := g ++ h.map (g.length + ·)
    let qFixed (g : List ℕ) : ℚ := qSum g.length fun i => qId i (qIdx g i)
    let qStd (g : List ℕ) : ℚ := qFixed g - 1
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qMoments (G : List (List ℕ)) (f : List ℕ → ℚ) := ((G.map f).sum == 0) && ((G.map fun g => f g ^ 2).sum == (G.length : ℚ)) && (G.all fun t => G.all fun g => f (qComp t g) == f (qComp g t))
    let qWords (n : ℕ) (l : List ℕ) := (List.range n).map fun i => 2*(i/2)+(i%2 + l.getD (i/2) 0)%2
    let affQ := fun p : ℕ => (List.range (p-1)).flatMap fun a =>
      (List.range p).map fun b => (List.range p).map fun x => ((a+1)*x+b)%p
    let triQ := qPerms 3
    let baseQ := triQ.flatMap fun g => triQ.map (qBlock g)
    let diagQ := triQ.map fun g => qBlock g g
    let exchangeQ := qRot 6 3
    let extQ := baseQ ++ baseQ.map (qComp exchangeQ)
    let tensorQ := fun g : List ℕ => qStd (g.take 3) * qStd ((g.drop 3).map fun i => i-3)
    let cQ := qRot 3 1
    let binQ := [[0,0,0],[1,1,0],[0,1,1],[1,0,1]].map (qWords 6)
    let signsQ := fun g : List ℕ => if qIdx g 2 = 2 then (1:ℚ) else -1
    let matchedQ := qEdge (qEdge qId 0 1 1) 4 5 1
    let baselineQ : List Bool :=
      [([2,3,5,7].all fun p => ((affQ p).length == p*(p-1)) && qMoments (affQ p) qStd && (((affQ p).filter fun g => qStd g == -1).length == p-1)),
       (baseQ.length == 36),
       (extQ.length == 72),
       (decide extQ.Nodup),
       (diagQ.length == 6),
       (qMoments baseQ tensorQ),
       (qMoments binQ signsQ)]
    let mutationsQ : List Bool :=
      [(((affQ 7).map qStd).foldl max 0 == 7),
       ((affQ 7).length - 6^2 == 7),
       (baseQ.contains exchangeQ),
       (decide (tensorQ (qBlock cQ cQ) < 0)),
       (diagQ.contains (qBlock cQ (qRot 3 0))),
       (decide (qStat matchedQ binQ signsQ ≤ 1))]
    baselineQ.all id = true ∧ mutationsQ.length = 6 ∧ mutationsQ.all Bool.not = true))) ∧
    (SpecGate.sample_eight_letters ∧ (SpecGate.sample_eight_letters =
    (let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qRot (n k : ℕ) := (List.range n).map fun i => (i+k)%n
    let qComp (g h : List ℕ) := h.map (qIdx g)
    let qBlock (g h : List ℕ) := g ++ h.map (g.length + ·)
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qMoments (G : List (List ℕ)) (f : List ℕ → ℚ) := ((G.map f).sum == 0) && ((G.map fun g => f g ^ 2).sum == (G.length : ℚ)) && (G.all fun t => G.all fun g => f (qComp t g) == f (qComp g t))
    let genA : List ℕ := [2,3,1,0,6,7,5,4]
    let genB : List ℕ := [4,5,7,6,1,0,2,3]
    let cenQ := qComp genA genA
    let basisQ := [List.range 8,genA,genB,qComp genA genB]
    let quatQ := basisQ ++ basisQ.map (qComp cenQ)
    let charQ := fun g : List ℕ => if g = List.range 8 then (2:ℚ) else if g = cenQ then -2 else 0
    let subQ := (List.range 4).flatMap fun i =>
      ((List.range 4).filter fun j => i%2 == j%2).map fun j => qBlock (qRot 4 i) (qRot 4 j)
    let subChar := fun g : List ℕ => (-1:ℚ)^((qIdx g 0+qIdx g 4-4)/2)
    let arcQ := fun (x y : ℚ) (i j : ℕ) =>
      if i = j then 1 else if i/4 ≠ j/4 then 0 else
      if (i+(if i < 4 then 1 else 3))%4 = j%4 then x else
      if (j+(if j < 4 then 1 else 3))%4 = i%4 then y else 0
    let foldedQ := qStat (arcQ (1/8) (1/8)) subQ subChar
    let asymQ := qStat (arcQ (1/16) (1/32)) subQ subChar
    let codeQ := (List.range 8).map fun k => (List.range 8).map fun i => i ^^^ k
    let signQ := fun g : List ℕ => (-1:ℚ)^(qIdx g 0 % 2)
    let testQ := qStat (fun i j => qId i j + qId (i ^^^ 2) j) codeQ signQ
    let baselineQ : List Bool :=
      [(decide quatQ.Nodup),
       (quatQ.length == 8),
       (cenQ == qComp genB genB),
       (qComp genB genA == qComp cenQ (qComp genA genB)),
       (qMoments quatQ charQ),
       (qMoments subQ subChar),
       (subQ.length == 8),
       (foldedQ == 1),
       (asymQ == 1+((1/16)^4-(1/32)^4)^2),
       (qMoments codeQ signQ),
       (testQ == 2)]
    let mutationsQ : List Bool :=
      [(qComp genA genB == qComp genB genA),
       (([1,-1] : List ℚ).all fun v => v*v == -1),
       (decide (asymQ ≤ 1)),
       (decide (foldedQ > 1)),
       (subQ.length == 16),
       (decide (testQ ≤ 1))]
    baselineQ.all id = true ∧ mutationsQ.length = 6 ∧ mutationsQ.all Bool.not = true)))) ∧
(    (SpecGate.sample_gaussian ∧ (SpecGate.sample_gaussian =
    (let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qEyeSum (n : ℕ) (A : ℕ → ℕ → ℚ) := qSum n fun i => A i i
    let qPlus (A : ℕ → ℕ → ℚ) (r : ℚ) (B : ℕ → ℕ → ℚ) (i j : ℕ) := A i j + r * B i j
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qOuter (v : List ℚ) (i j : ℕ) := (v.getD i 0) * (v.getD j 0)
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qTriangle (a b c : ℚ) := qEdge (qEdge (qEdge qId 0 1 a) 1 2 b) 0 2 c
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qSign (g : List ℕ) : ℚ := (-1)^(((List.range g.length).map fun i => ((g.drop (i+1)).filter fun j => decide (j < qIdx g i)).length).sum)
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let qDet (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) qSign
    let qReciprocal (n : ℕ) (A : ℕ → ℕ → ℚ) (lab : List ℕ) (i j : ℕ) := if i < n ∧ j < n then A (qIdx lab i) (qIdx lab j) else 0
    let d : ℚ := 1/1024
    let baseQ := qTriangle (1/8) (1/8) 0
    let closedQ := qTriangle (1/8) (1/8) d
    let frustratedQ := qTriangle (1/8) (1/8) (-d)
    let D := fun A : ℕ → ℕ → ℚ => qDet 3 (qPlus qId 1 A)
    let r : ℚ := 1/4
    let pairQ := qEdge qId 0 1 r
    let testQ := fun (v : ℚ) (A : ℕ → ℕ → ℚ) => 1 / qDet 2 (qPlus qId (-(v*r)) A)
    let incQ := fun v => testQ v pairQ - testQ v qId
    let formQ := fun x : ℚ => qEyeSum 2 (qTimes 2 pairQ (qOuter [1,x]))
    let hiddenQ := qEdge qId 0 2 (1/4)
    let baselineQ : List Bool :=
      [(D closedQ - D baseQ == 15/524288),
       (([1,-1] : List ℚ).all fun v => decide (r*r/(1+2*r)^4/16 ≤ incQ v))]
    let mutationsQ : List Bool :=
      [(decide (1/D closedQ ≥ 1/D baseQ)),
       (decide (qPer 3 frustratedQ ≥ qPer 3 baseQ)),
       (qPer 3 closedQ - qPer 3 baseQ == d*d+d/64),
       (D closedQ - D baseQ == d/32),
       (decide (D frustratedQ > D baseQ)),
       (qPer 2 pairQ == 1),
       (decide (incQ (-1) ≤ 0)),
       (decide (formQ (-1) ≥ 2)),
       (decide (formQ 1 ≤ 2)),
       (decide (qPer 2 (qReciprocal 2 hiddenQ [0,1]) > 1)),
       (decide (qDet 3 (qTriangle 1 1 (-1)) ≥ 0)),
       (decide (qDet 2 (qPlus qId (-1/2) (fun _ _ => 1)) > 0))]
    baselineQ.all id = true ∧ mutationsQ.length = 12 ∧ mutationsQ.all Bool.not = true))) ∧
(    (SpecGate.sample_reciprocal ∧ (SpecGate.sample_reciprocal =
    (let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qTranspose (A : ℕ → ℕ → ℚ) (i j : ℕ) := A j i
    let qPlus (A : ℕ → ℕ → ℚ) (r : ℚ) (B : ℕ → ℕ → ℚ) (i j : ℕ) := A i j + r * B i j
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qTriangle (a b c : ℚ) := qEdge (qEdge (qEdge qId 0 1 a) 1 2 b) 0 2 c
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let qReciprocal (n : ℕ) (A : ℕ → ℕ → ℚ) (lab : List ℕ) (i j : ℕ) := if i < n ∧ j < n then A (qIdx lab i) (qIdx lab j) else 0
    let timesQ := fun (a b : ℚ × ℚ) => (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
    let starQ := fun a : ℚ × ℚ => (a.1,-a.2)
    let prodQ := fun a b c => timesQ (timesQ a b) c
    let u : ℚ × ℚ := (3/5,4/5)
    let v : ℚ × ℚ := (5/13,-12/13)
    let z : ℚ × ℚ := (1,0)
    let w : ℚ × ℚ := (0,1)
    let changedQ := prodQ (prodQ (starQ z) u v) (prodQ (starQ v) u u) (prodQ (starQ u) w z)
    let closedQ := qTriangle (1/8) (1/8) (1/1024)
    let dirQ := qTable [[1,1/8,0],[1/4,1,1/5],[1/10,1/6,1]]
    let seriesQ := fun (A : ℕ → ℕ → ℚ) (v : List ℕ) =>
      let normQ := ((List.range 3).map fun i => Nat.factorial (v.count i)).prod
      qPer v.length (qReciprocal v.length A v) / (normQ:ℚ)
    let secondQ : ℚ := 4/3 - 2 + 1
    let lowerQ := qSum 16 fun k => let d : ℚ := 1/2^(k+2); d/(4*d)
    let baselineQ : List Bool :=
      [(changedQ == prodQ u u w),
       (changedQ == (-24/25,-7/25)),
       (secondQ == 1/3),
       (lowerQ == 4)]
    let mutationsQ : List Bool :=
      [(u == prodQ (starQ z) u v),
       ((prodQ u u w).1 == (prodQ z z z).1),
       ((prodQ z z w).1 == 1),
       (seriesQ closedQ [0,0,1,2] == qPer 4 (qReciprocal 4 closedQ [0,0,1,2])),
       (seriesQ dirQ [0,1,2] == qPer 3 (qPlus dirQ 1 (qTranspose dirQ)) / 8),
       (decide ((2/5:ℚ)+3/5 < 1)),
       (secondQ == 1),
       (decide (lowerQ ≤ 1))]
    baselineQ.all id = true ∧ mutationsQ.length = 8 ∧ mutationsQ.all Bool.not = true))) ∧
    (SpecGate.sample_mixed_optics ∧ (SpecGate.sample_mixed_optics =
    (let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qEyeSum (n : ℕ) (A : ℕ → ℕ → ℚ) := qSum n fun i => A i i
    let qTranspose (A : ℕ → ℕ → ℚ) (i j : ℕ) := A j i
    let qPlus (A : ℕ → ℕ → ℚ) (r : ℚ) (B : ℕ → ℕ → ℚ) (i j : ℕ) := A i j + r * B i j
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qDot (n : ℕ) (A : ℕ → ℕ → ℚ) := qTimes n A (qTranspose A)
    let qOuter (v : List ℚ) (i j : ℕ) := (v.getD i 0) * (v.getD j 0)
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qFixed (g : List ℕ) : ℚ := qSum g.length fun i => qId i (qIdx g i)
    let qStd (g : List ℕ) : ℚ := qFixed g - 1
    let qSign (g : List ℕ) : ℚ := (-1)^(((List.range g.length).map fun i => ((g.drop (i+1)).filter fun j => decide (j < qIdx g i)).length).sum)
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let qDet (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) qSign
    let qScale (c : ℚ) (A : ℕ → ℕ → ℚ) (i j : ℕ) := c * A i j
    let A := qOuter [1,0]
    let B := qOuter [3/5,4/5]
    let mixedQ := fun C D : ℕ → ℕ → ℚ => qEyeSum 2 C * qEyeSum 2 D + qEyeSum 2 (qTimes 2 C D)
    let scoreQ := mixedQ A B
    let sameQ := mixedQ (qScale (1/2) qId) (qScale (1/2) qId)
    let purQ := qDot 4 (qTable [[1,0,0,0],[9/25,12/25,12/25,16/25]])
    let exQ := qDot 2 (qTable [[1,0],[3/5,4/5],[4/5,3/5]])
    let symQ := qPer 3 exQ / 6
    let altQ := qDet 3 exQ / 6
    let stdQ := 2 * qStat exQ (qPerms 3) qStd / 6
    let doubleQ := ((qPerms 3).map fun g => ((qPerms 3).map fun h =>
      ((List.range 3).map fun i => exQ (qIdx g i) (qIdx h i)).prod).sum).sum
    let baselineQ : List Bool :=
      [(purQ 0 1 == 9/25),
       (scoreQ == 34/25),
       (sameQ == 3/2),
       (doubleQ == 6*qPer 3 exQ),
       (symQ+altQ+stdQ == 1),
       (altQ == 0),
       (decide (0 < stdQ))]
    let mutationsQ : List Bool :=
      [(decide (scoreQ ≤ qPer 2 purQ)),
       (decide (sameQ ≥ 2)),
       (decide (sameQ ≥ mixedQ A A)),
       (decide (mixedQ A A ≤ 1)),
       (sameQ == 2),
       (scoreQ/4 == scoreQ/2),
       (scoreQ/4 == 1/4),
       (symQ+altQ+stdQ/2 == 1),
       (qPer 3 exQ / 27 == symQ),
       (decide (0 < altQ)),
       (Nat.factorial 2 + Nat.factorial 1 == Nat.factorial 2),
       (1 / qDet 3 (qPlus qId 1 exQ) == 1 / qPer 3 exQ)]
    baselineQ.all id = true ∧ mutationsQ.length = 12 ∧ mutationsQ.all Bool.not = true)))))) ∧
((    (SpecGate.sample_cut ∧ (SpecGate.sample_cut =
    (let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qAll (n m : ℕ) (P : ℕ → ℕ → Bool) := (List.range n).all fun i => (List.range m).all (P i)
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qTranspose (A : ℕ → ℕ → ℚ) (i j : ℕ) := A j i
    let qPlus (A : ℕ → ℕ → ℚ) (r : ℚ) (B : ℕ → ℕ → ℚ) (i j : ℕ) := A i j + r * B i j
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qDot (n : ℕ) (A : ℕ → ℕ → ℚ) := qTimes n A (qTranspose A)
    let qEq (n m : ℕ) (A B : ℕ → ℕ → ℚ) := qAll n m fun i j => A i j == B i j
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qTriangle (a b c : ℚ) := qEdge (qEdge (qEdge qId 0 1 a) 1 2 b) 0 2 c
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qSign (g : List ℕ) : ℚ := (-1)^(((List.range g.length).map fun i => ((g.drop (i+1)).filter fun j => decide (j < qIdx g i)).length).sum)
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let qDet (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) qSign
    let H := qTable [[2,1],[1,4]]
    let L := fun e : ℚ => qTable [[1+2*e,e],[e,2*e]]
    let G := fun e => let K := qPlus H 1 (L e); qPlus (qTimes 2 K K) (-1) (qTimes 2 H H)
    let cutQ := fun e => (L e 0 0)^2+2*L e 0 0*H 0 0
    let epsQ : ℚ := 1/16
    let powersQ := fun b : ℚ => (1+(b-1)/2,1/2-(b-1)/2)
    let dualQ := fun b : ℚ => ((2-b)/2,(1+b)/2)
    let d : ℚ := 1/4096
    let rareQ := fun z => qPer 3 (qTriangle (1/8) (1/8) z)
    let firstQ : ℚ := 2/(3*4)
    let U := qTable [[3/5,0],[4/5,0],[0,1]]
    let W := qTable [[1,0,3/5],[0,1,4/5]]
    let Y := qTimes 2 U W
    let wrongQ := fun i j => if i = 0 ∧ j = 2 then -Y i j else Y i j
    let baselineQ : List Bool :=
      [(([1,1/4,1/16] : List ℚ).all fun e => decide (0 < qDet 2 H ∧ 0 < qDet 2 (L e)) && qEq 2 2 (qPlus (L e) (-e) H) (qTable [[1,0],[0,-2*e]]) && (G e 0 0 - cutQ e == (1+2/e)*e^2) && decide (e*(L e 0 0+H 0 0)^2 ≤ 9*G e 0 0) && !(qEq 2 2 (qTimes 2 H (L e)) (qTimes 2 (L e) H))),
       (([1/3,1/2,2/5,4/5] : List ℚ).all fun b => (powersQ b == (1/2+b/2,1-b/2)) && ((powersQ b).1+(dualQ b).1 == 3/2) && ((powersQ b).2+(dualQ b).2 == 3/2)),
       ((1/10:ℚ)*(1/2)+3/20 == 1/5),
       ((1/8:ℚ) == (1/5:ℚ)*(1-3/8)),
       (decide (3^8*2^3 < (4:ℕ)^8 ∧ 12^5 < (24:ℕ)^4)),
       (rareQ d - rareQ 0 == d*d+2*d/64),
       (2*(1/4:ℚ)*firstQ^2 == 1/72),
       (2*(1/2:ℚ)*firstQ^2 == 1/36),
       (qEq 2 2 (qTimes 3 (qTranspose U) U) qId),
       (qEq 3 3 (qTimes 3 (qTranspose Y) Y) (qTimes 2 (qTranspose W) W)),
       (qEq 3 2 (qTimes 3 Y (qTranspose W)) (qTimes 2 U (qDot 3 W))),
       (decide (0 < qDet 2 (qDot 3 W)))]
    let mutationsQ : List Bool :=
      [(G epsQ 0 0 == cutQ epsQ),
       (qEq 2 2 (G epsQ) (qTimes 2 (L epsQ) (L epsQ))),
       (powersQ (4/5) == dualQ (4/5)),
       ((1/8:ℚ) == 1/5),
       (decide (d^4 ≥ d^2*(1/64)^2)),
       ((1/4:ℚ)*firstQ^2 == (1/2:ℚ)*firstQ^2),
       (qEq 3 3 (qTimes 3 (qTranspose wrongQ) wrongQ) (qTimes 2 (qTranspose W) W))]
    baselineQ.all id = true ∧ mutationsQ.length = 7 ∧ mutationsQ.all Bool.not = true))) ∧
    (SpecGate.sample_prior ∧ (SpecGate.sample_prior =
    (let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qAll (n m : ℕ) (P : ℕ → ℕ → Bool) := (List.range n).all fun i => (List.range m).all (P i)
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qEq (n m : ℕ) (A B : ℕ → ℕ → ℚ) := qAll n m fun i j => A i j == B i j
    let qChannel (n m : ℕ) (A : ℕ → ℕ → ℚ) := (List.range n).all fun i => (qSum m (A i) == 1) && (List.range m).all fun j => decide (0 ≤ A i j)
    let P := qTable [[1/4,3/4]]
    let t : ℚ := 1/17
    let T := qTable [[1-t,0,t],[0,1-t,t]]
    let O := qTimes 2 P T
    let B := fun j i => P 0 i * T i j / O 0 j
    let errQ := fun i => qSum 2 fun j => |qTimes 3 T B i j - qId i j|
    let tailQ := fun (m : ℕ) (i : ℕ) (R S : ℕ → ℕ → ℚ) =>
      let up := qSum m fun k => (R i k)^2/S 0 k
      decide (up ≤ 1/P 0 i) && (([1/8,1,23] : List ℚ).all fun v =>
        decide (v*v*qSum m (fun k => S 0 k * (R i k/(R i k+v*S 0 k))^2) ≤ up))
    let a : ℚ := 1/8
    let b : ℚ := 8
    let c : ℚ := 4
    let ratioQ := fun (s : ℚ) (m : ℕ) => ((List.range m).map fun j =>
      let z := ((j:ℚ)*2+1)/2; z*z/(z*z+s*s)).prod
    let rare : ℚ := 1/23
    let amp : ℚ := (3/5)^3
    let forwardQ : ℚ := (3/5)^2
    let weakQ : ℚ := 20/101
    let baselineQ : List Bool :=
      [(qChannel 3 2 B),
       (qEq 1 2 (qTimes 3 O B) P),
       (errQ 0 == 3*t/2),
       (errQ 1 == t/2),
       ([0,1].all fun i => tailQ 2 i qId P && tailQ 3 i T O),
       (a*c == b/c^2),
       ((1/4:ℚ)*(1/2)*(1/3) == 1/24),
       (([0,1/3,2] : List ℚ).all fun s => (List.range 8).all fun m => let v := ratioQ s (m+1); decide (0 < v ∧ v ≤ 1/(1+4*s*s)) && ((v == 1) == (s == 0))),
       ((rare*3/5)^2-(rare*9/25)^2 == 144/625*rare^2),
       ((8/5:ℚ)*rare-(32/25:ℚ)*rare == (8/25:ℚ)*rare),
       (forwardQ * (3/5)^4 == amp^2),
       (weakQ^4-weakQ^8 == (weakQ^2-weakQ^4)*(weakQ^2+weakQ^4))]
    let mutationsQ : List Bool :=
      [(max (errQ 0) (errQ 1) == t),
       (decide (1/P 0 0 ≤ 1)),
       (a*c == b/c^4),
       (ratioQ 2 8 == 1),
       (forwardQ == amp)]
    baselineQ.all id = true ∧ mutationsQ.length = 5 ∧ mutationsQ.all Bool.not = true)))) ∧
(    (SpecGate.sample_seven_port ∧ (SpecGate.sample_seven_port =
    (let inputQ : ℚ := (6185/128) / 7^7
    let outputQ : ℚ := 45 / 7^7
    let baselineQ : List Bool :=
      [(inputQ - outputQ == 425/(128*7^7))]
    let mutationsQ : List Bool :=
      [(decide (outputQ ≥ inputQ))]
    baselineQ.all id = true ∧ mutationsQ.length = 1 ∧ mutationsQ.all Bool.not = true))) ∧
(    (SpecGate.grid_series ∧ (SpecGate.grid_series =
    (let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qTriangle (a b c : ℚ) := qEdge (qEdge (qEdge qId 0 1 a) 1 2 b) 0 2 c
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qSign (g : List ℕ) : ℚ := (-1)^(((List.range g.length).map fun i => ((g.drop (i+1)).filter fun j => decide (j < qIdx g i)).length).sum)
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let qDet (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) qSign
    let qReciprocal (n : ℕ) (A : ℕ → ℕ → ℚ) (lab : List ℕ) (i j : ℕ) := if i < n ∧ j < n then A (qIdx lab i) (qIdx lab j) else 0
    let closedQ := qTriangle (1/8) (1/8) (1/1024)
    let directedQ := qTable [[1,1/8,0],[1/4,1,1/5],[1/10,1/6,1]]
    let listsQ := fun n : ℕ => (List.range n).flatMap fun x => (List.range n).flatMap fun y =>
      (List.range n).map fun z => List.replicate x 0 ++ List.replicate y 1 ++ List.replicate z (2:ℕ)
    let ryserQ := fun (A : ℕ → ℕ → ℚ) (u : List ℕ) =>
      (u.sublists.map fun s => (-1:ℚ)^(u.length-s.length) *
        (u.map fun i => (s.map (A i)).sum).prod).sum
    let coeffQ := fun A (u : List ℕ) =>
      ryserQ A u / (((List.range 3).map fun i => Nat.factorial (u.count i)).prod : ℚ)
    let testQ := fun A (u : List ℕ) =>
      let admissible := (listsQ 2).filter fun s => s.all fun i => u.contains i
      let convolutionQ := (admissible.map fun s =>
        let v := s.foldl (fun l i => l.erase i) u
        (-1:ℚ)^s.length * qDet s.length (qReciprocal s.length A s) * coeffQ A v).sum
      (convolutionQ == if u.isEmpty then 1 else 0) &&
        (ryserQ A u == qPer u.length (qReciprocal u.length A u))
    let checksQ : List Bool :=
      [((listsQ 3).length == 27),
       ((listsQ 3).all (testQ closedQ)),
       ((listsQ 3).all (testQ directedQ))]
    checksQ.all id = true))) ∧
    (SpecGate.grid_path_coefficients ∧ (SpecGate.grid_path_coefficients =
    (let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) := if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qSign (g : List ℕ) : ℚ := (-1)^(((List.range g.length).map fun i => ((g.drop (i+1)).filter fun j => decide (j < qIdx g i)).length).sum)
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qDet (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) qSign
    let pathsQ := fun n : ℕ => (List.range n).foldl (fun (ps : List (List ℕ)) i =>
      ps.flatMap fun g =>
        let optionsQ := (List.range n).filter fun j =>
          !(g.contains j) && ((i == j) || ((i+1)%n == j) || ((j+1)%n == i))
        optionsQ.map fun j => g ++ [j]) [[]]
    let openQ := fun (n : ℕ) (v : ℚ) (i j : ℕ) =>
      if i = j then v else if i+1 = j ∨ j+1 = i then (v-1)/8 else if i+j+1 = n ∧ (i = 0 ∨ j = 0) then 1 else 0
    let endsQ := fun (n : ℕ) (g : List ℕ) =>
      (if qIdx g 0 = n-1 then 1 else 0) + (if qIdx g (n-1) = 0 then 1 else (0:ℕ))
    let testQ := fun (n : ℕ) (e : ℚ) =>
      let z : ℚ := if e = 1 then 1/3 else 1
      let A := openQ n (1-e*z)
      let co := fun k => qStat A ((pathsQ n).filter fun g => endsQ n g == k) qSign
      let changeQ := fun p : ℚ =>
        let x := -e*z*p/64^n
        co 1 * x + co 2 * x^2
      (co 1 * (-e*z) == -2*(e*z)^n*(1/8)^(n-1)) &&
        (co 2 == -qDet (n-2) (fun i j => A (i+1) (j+1))) &&
        (([-1,1] : List ℚ).all fun p =>
          decide (changeQ p < 0) == decide (p*e^n > 0))
    let permQ := fun n =>
      let A := qEdge (qEdge qId 0 (n-1) 1) 0 1 (1/8)
      let B := fun i j => if i+1 = j ∨ j+1 = i then (1/8:ℚ) else A i j
      qStat B ((pathsQ n).filter fun g => endsQ n g == 1) (fun _ => 1) == 2*(1/8:ℚ)^(n-1)
    let checksQ : List Bool :=
      [([3,4,5,6,7].all fun n => testQ n 1 && testQ n (-1) && permQ n)]
    checksQ.all id = true))))))))) ∧
(((((    (SpecGate.grid_marked_grid ∧ (SpecGate.grid_marked_grid =
    (let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let alphabetQ : List ℚ := [1/16,1/8,1/4]
    let gridQ := alphabetQ.flatMap fun a => alphabetQ.flatMap fun b => alphabetQ.map fun c => [a,b,c]
    let testsQ := fun v : List ℚ =>
      let A := fun i j : ℕ =>
        if i = j then (1:ℚ) else if j = (i+1)%3 then v.getD i 0 else v.getD j 0 / 2
      let B := fun i j => if i = j then (1:ℚ) else A i j / 2
      let d := qPer 3 A - qPer 3 B
      let sqQ := fun i j => A i j*A j i
      (List.range 3).all fun i =>
        let j := (i+1)%3
        let k := (i+2)%3
        let gapQ := (A i j - B i j)*(A j i - B j i)
        decide (4*gapQ*sqQ i k*sqQ j k ≤ d^2 ∧
          gapQ*max (sqQ i j) (sqQ i k)*max (sqQ i j) (sqQ j k) ≤ d^2)
    let checksQ : List Bool :=
      [(gridQ.length * 3 == 81),
       (gridQ.all testsQ)]
    checksQ.all id = true))) ∧
    (SpecGate.grid_port_grid ∧ (SpecGate.grid_port_grid =
    (let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let qTranspose (A : ℕ → ℕ → ℚ) (i j : ℕ) := A j i
    let qTimes (n : ℕ) (A B : ℕ → ℕ → ℚ) (i j : ℕ) := qSum n fun k => A i k * B k j
    let qDot (n : ℕ) (A : ℕ → ℕ → ℚ) := qTimes n A (qTranspose A)
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
    let qPerms (n : ℕ) := (List.range n).permutations
    let qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) := ((List.range g.length).map fun i => A i (qIdx g i)).prod
    let qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) := (G.map fun g => f g * qMono A g).sum
    let qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := qStat A (qPerms n) (fun _ => 1)
    let cyclesQ := fun g : List ℕ =>
      ((List.range g.length).filter fun i =>
        let orbitQ := (List.range g.length).foldl (fun (j : ℕ × ℕ) _ => let k := qIdx g j.1; (k,min k j.2)) (i,i)
        orbitQ.2 == i).length
    let totalQ := fun n : ℕ => ((qPerms n).map fun g => n^(cyclesQ g)).sum
    let productQ := fun n : ℕ => ((List.range n).map fun k => n+k).prod
    let testQ := fun n : ℕ =>
      let G := qPerms n
      (G.length == Nat.factorial n) && ((G.filter fun g => g == List.range n).length == 1) &&
        (totalQ n == productQ n) &&
        decide (n^n < productQ n ∧ productQ n < Nat.factorial n * n^n) &&
        (if n ≤ 4 then
          (qPer n (qDot n qId) == 1) && (qPer n (fun _ _ => 1) == (Nat.factorial n : ℚ)) &&
          ((G.map fun g => 1/(n:ℚ)^(n-cyclesQ g)).sum == (productQ n : ℚ) / (n:ℚ)^n)
        else true)
    let checksQ : List Bool :=
      [([2,3,4,5,6].all testQ)]
    checksQ.all id = true)))) ∧
(    (SpecGate.grid_fold_grid ∧ (SpecGate.grid_fold_grid =
    (let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
    let stepQ := fun (k v : ℕ) =>
      let n := 2^k
      let r := n/2
      let u := (v+r)%n
      (u%2 == 1) && ((n-v+r)%n == (n-u)%n)
    let polyQ := fun (x y z : ℚ) =>
      qSum 3 fun a => qSum 3 fun b => (if a = b then (2:ℚ) else -1) *
        (if a = 0 then 1 else x) * (if b = 0 then 1 else y) * (if (a+b)%3 = 0 then 1 else z)
    let cornersQ : List ℚ := [0,1]
    let rowQ := fun x y => decide (polyQ 1 x y ≤ polyQ 0 x y ∧ polyQ x 1 y ≤ polyQ x 0 y ∧
        polyQ x y 1 ≤ polyQ x y 0)
    let checksQ : List Bool :=
      [(cornersQ.all fun x => cornersQ.all (rowQ x)),
       ([2,3,4,5,6,7].all fun k => (List.range (2^(k-1))).all fun v => stepQ k (2*v+1))]
    checksQ.all id = true))) ∧
    (SpecGate.gaussian_normalization ∧ (SpecGate.gaussian_normalization =
    (∀ (I : Type) [Fintype I], (∫ x : I → ℂ, Real.exp (-(∑ i, ‖x i‖^2)) / Real.pi ^ Fintype.card I) = 1))))) ∧
((    (SpecGate.gaussian_transform_integral ∧ (SpecGate.gaussian_transform_integral =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (A : Matrix I I ℝ) (b : ℝ) (z : I → ℝ),
    let H := Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(A i j : ℂ)
    let D := Matrix.diagonal (fun i => (Real.sqrt (z i) : ℂ))
    let T := (1 : Matrix I I ℂ) - (b:ℂ) • (D * H * D)
    let y := fun (x : I → ℂ) (i : I) => ‖(cfc Real.sqrt H *ᵥ x) i‖^2
    H.PosSemidef → (∀ i, 0 ≤ z i) → (b = 1 ∨ b = -1) → T.PosDef →
    (∫ x : I → ℂ, (Real.exp (-(∑ i, ‖x i‖^2)) / Real.pi ^ Fintype.card I) *
      Real.exp (b * ∑ i, z i * y x i)) = T.det.re⁻¹))) ∧
    (SpecGate.gaussian_inverse_integral ∧ (SpecGate.gaussian_inverse_integral =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (A : Matrix I I ℝ) (s : I → ℝ),
    let H := Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(A i j : ℂ)
    let y := fun (x : I → ℂ) (i : I) => ‖(cfc Real.sqrt H *ᵥ x) i‖^2
    H.PosSemidef → (∀ i, 0 < s i) →
    (∫⁻ x : I → ℂ, ENNReal.ofReal (Real.exp (-(∑ i, ‖x i‖^2)) / Real.pi ^ Fintype.card I) *
      (ENNReal.ofReal (∏ i, y x i ^ s i))⁻¹) =
    ∫⁻ z in {z : I → ℝ | ∀ i, 0 < z i}, ENNReal.ofReal
      (let D := Matrix.diagonal (fun i => (Real.sqrt (z i) : ℂ))
       let T := (1 : Matrix I I ℂ) - ((-1:ℝ):ℂ) • (D * H * D)
       T.det.re⁻¹ * ∏ i, z i ^ (s i-1) / Real.Gamma (s i)))))) ∧
(    (SpecGate.gaussian_wick_integral ∧ (SpecGate.gaussian_wick_integral =
    (∀ (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (f : J → I) (H : Matrix I I ℂ), H.PosSemidef →
    ((∫ x : I → ℂ, (Real.exp (-(∑ i, ‖x i‖^2)) / Real.pi ^ Fintype.card I) *
      ∏ j, ‖(cfc Real.sqrt H *ᵥ x) (f j)‖^2 : ℝ) : ℂ) =
      (H.submatrix f f).permanent))) ∧
(    (SpecGate.prior_deficit_estimate ∧ (SpecGate.prior_deficit_estimate =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (p : I → ℝ) (a : ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 → a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, 0 < p i) → (∑ i, p i) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    let c := Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2)
    let d₀ := c * ∑ i, ∑ k ∈ univ.erase i, Real.sqrt (p i * p k) *
      Real.sqrt (min (C i k-B i k) (C k i-B k i))
    d₀ ≤ c * (((Fintype.card I).choose 2 : ℝ) ^ (3/4:ℝ) *
      (C.permanent - B.permanent) ^ (1/4:ℝ))))) ∧
    (SpecGate.prescribed_petz_constant ∧ (SpecGate.prescribed_petz_constant =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (x₀ : X) (_j : I × Y) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (p : I → ℝ) (a : ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 → a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, 0 < p i) → (∑ i, p i) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    let c := Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2)
    let d₀ := c * ∑ i, ∑ k ∈ univ.erase i, Real.sqrt (p i * p k) *
      Real.sqrt (min (C i k-B i k) (C k i-B k i))
    let τ := ∑ i, (p i : ℂ) • ρ i
    let S := ∑ e, V e * τ * (V e)ᴴ
    let L := cfc (fun u : ℝ => (Real.sqrt u)⁻¹) S
    let G : Matrix (E × X) Y ℂ := Matrix.of fun u y => (cfc Real.sqrt τ * (V u.1)ᴴ * L) u.2 y
    let R : E ⊕ Y → Matrix X Y ℂ := Sum.elim (fun e => Matrix.of fun k y => G (e,k) y)
      (fun y => Matrix.single x₀ y (1 : ℂ) * (1-Gᴴ*G))
    let d := fun Z : Matrix X X ℂ => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    let u := fun t : ℝ => if h : τ.PosSemidef then
      let W := h.isHermitian.eigenvectorUnitary.val
      W * Matrix.diagonal (fun i => Complex.exp
        ((↑(t * Real.log (h.isHermitian.eigenvalues i)) : ℂ) * Complex.I)) * Wᴴ else 1
    let v := fun t : ℝ => if h : S.PosSemidef then
      let W := h.isHermitian.eigenvectorUnitary.val
      W * Matrix.diagonal (fun i => Complex.exp
        ((↑(t * Real.log (h.isHermitian.eigenvalues i)) : ℂ) * Complex.I)) * Wᴴ else 1
    let P := fun t e => u (-t) * R e * v t
    let b := fun i => 4 * (8 * min 1 (Real.sqrt (2*d₀) * (1+(Real.sqrt (p i))⁻¹)) /
      (Real.pi^2*Real.sqrt (p i))) ^ (1/3:ℝ)
    (∀ t, (∑ e, (P t e)ᴴ * P t e) = 1) ∧ ∀ i,
      (∀ t, d ((∑ e, P t e * σ i * (P t e)ᴴ) - ρ i) ≤ Real.cosh (Real.pi*t) * b i) ∧
      d ((Matrix.of fun k l => ∫ t : ℝ, (((Real.pi / 2 / Real.cosh (Real.pi*t)^2 : ℝ)) : ℂ) *
        (∑ e, P t e * σ i * (P t e)ᴴ) k l) - ρ i) ≤ Real.pi / 2 * b i))))))) ∧
(((    (SpecGate.root_fidelity_affinity ∧ (SpecGate.root_fidelity_affinity =
    (∀ (X : Type) [Fintype X] [DecidableEq X] (A B : Matrix X X ℂ),
    A.PosSemidef → B.PosSemidef → A.trace = 1 → B.trace = 1 →
    let d := fun Z : Matrix X X ℂ => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    d (cfc Real.sqrt A * cfc Real.sqrt B) ^ 2 ≤
      (cfc (fun u : ℝ => u ^ (1/2:ℝ)) A * cfc (fun v : ℝ => v ^ (1-(1/2:ℝ))) B).trace.re))) ∧
    (SpecGate.negative_unphased_criterion ∧ (SpecGate.negative_unphased_criterion =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (G : SimpleGraph I),
    (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ (-1:ℝ)^c.support.card *
        (∏ i ∈ c.support, if G.Adj i (c i) then (1:ℂ) else 0).re) ↔ G.IsBipartite)))) ∧
(    (SpecGate.mixed_photon_law ∧ (SpecGate.mixed_photon_law =
    (∀ (I X : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    (ρ : I → Matrix X X ℂ), (∀ i, (ρ i).PosSemidef) → ∀ u : I → ℂ, (∀ i, Complex.normSq (u i) = 1 / Fintype.card I) →
    let m := fun g : Perm I => ∑ w : I → X, ∏ i, ρ i (w (g⁻¹ i)) (w i)
    let V := fun (x : I → X) i y => cfc Real.sqrt (ρ i) y (x i)
    let M := fun (x : I → X) => Matrix.of fun i j => ∑ y, star (V x i y) * V x j y
    let P := fun g : Perm I => Matrix.of fun (x y : I → X) =>
      if (fun i => x (g⁻¹ i)) = y then (1:ℂ) else 0
    let T := Matrix.of fun (x y : I → X) => ∏ i, ρ i (x i) (y i)
    (∑ x, (∑ g : Perm I, ∑ h : Perm I, ∏ j, star (u (g j)) * u (h j) * M x (g j) (h j)) /
      ((Fintype.card I).factorial : ℂ)) = (∑ g, m g) / (Fintype.card I : ℂ)^Fintype.card I ∧
    ∀ g, (P g * T).trace = m g))) ∧
(    (SpecGate.mixed_photon_bounds ∧ (SpecGate.mixed_photon_bounds =
    (∀ (I X : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    (ρ : I → Matrix X X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) →
    let m := fun g : Perm I => ∑ w : I → X, ∏ i, ρ i (w (g⁻¹ i)) (w i)
    let d := fun Z : Matrix X X ℂ => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    let F := Matrix.of fun i j => d (cfc Real.sqrt (ρ i) * cfc Real.sqrt (ρ j))
    let K := Matrix.of fun i j => Real.sqrt ((cfc (fun u : ℝ => u ^ (1/2:ℝ)) (ρ i) *
      cfc (fun v : ℝ => v ^ (1-(1/2:ℝ))) (ρ j)).trace.re)
    1 ≤ (∑ g, m g).re ∧ (∑ g, m g).re ≤ F.permanent ∧
      F.permanent ≤ K.permanent ∧ K.permanent ≤ (Fintype.card I).factorial))) ∧
    (SpecGate.entries_iff_common_recovery ∧ (SpecGate.entries_iff_common_recovery =
    (∀ (I X Y E : Type) [Fintype I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] (_x : X) (ρ : I → Matrix X X ℂ)
    (V : E → Matrix Y X ℂ) (a : ℝ), a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, (ρ i).PosSemidef) → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    (B = C ↔ ∃ R : E ⊕ Y → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧
    ∀ i, (∑ e, R e * σ i * (R e)ᴴ) = ρ i))))))) ∧
((    (SpecGate.singleton_recovery ∧ (SpecGate.singleton_recovery =
    (∀ (I X Y E : Type) [Fintype I] [Subsingleton I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] (_x : X) (ρ : I → Matrix X X ℂ)
    (V : E → Matrix Y X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    ∃ R : E ⊕ Y → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧
    ∀ i, (∑ e, R e * σ i * (R e)ᴴ) = ρ i))) ∧
    (SpecGate.classical_posterior_control ∧ (SpecGate.classical_posterior_control =
    (∀ (I X Y : Type) [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
    (P : Matrix I X ℝ) (T : Matrix X Y ℝ) (w : I → ℝ) (c : I) (a : ℝ),
    0 < a → a < 1 → (∀ i, 0 < w i) → (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
    let O := P*T
    let R := Matrix.of fun y x => ∑ j,
      (if (∑ k, w k * O k y) = 0 then (@ite _ (j = c) (Classical.propDecidable _) 1 0)
        else w j * O j y / (∑ k, w k * O k y)) *
      (if O j y = 0 then P j x else P j x * T x y / O j y)
    let B := Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a))
    let C := Matrix.of (fun i j => ∑ x, O i x ^ a * O j x ^ (1-a))
    (∀ i, (∀ x, 0 ≤ R i x) ∧ ∑ x, R i x = 1) ∧ (C = B → P*T*R = P) ∧
      ∀ i, w i * min a (1-a) * (∑ x, |P i x - (P*T*R) i x|)^2 ≤
        ((Fintype.card I - 1 : ℕ) : ℝ) *
          ∑ j ∈ univ.erase i, 4*w j * (C i j * C j i - B i j * B j i))))) ∧
(    (SpecGate.complete_support_transitivity ∧ (SpecGate.complete_support_transitivity =
    (∀ (I : Type) (H : Subgroup (Perm I)),
    (∀ i j : I, (∃ g : H, g.val i = j ∧ ∀ k, k ≠ g.val k →
        ¬((k = i ∧ g.val k = j) ∨ (k = j ∧ g.val k = i)) → k ≠ g.val k)) ↔
      ∀ i j : I, ∃ g : H, g.val i = j))) ∧
(    (SpecGate.group_character_counts ∧ (SpecGate.group_character_counts =
    (let count := fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))),
    Nat.card (Σ H : Subgroup (Perm (Fin n)), {χ : H → ℂ // ∃ m : ℕ, 0 < m ∧
        ∃ U : H →* unitary (Matrix (Fin m) (Fin m) ℂ),
          (∀ W : Submodule ℂ (Fin m → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
          (fun g => (U g).val.trace / (Fintype.card (Fin m) : ℂ)) = χ}))
    count 1 = (1,1) ∧ count 2 = (2,3) ∧ count 3 = (6,13) ∧
      count 4 = (30,95) ∧ count 5 = (156,617)))) ∧
    (SpecGate.group_character_totals ∧ (SpecGate.group_character_totals =
    (let count := fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))),
    Nat.card (Σ H : Subgroup (Perm (Fin n)), {χ : H → ℂ // ∃ m : ℕ, 0 < m ∧
        ∃ U : H →* unitary (Matrix (Fin m) (Fin m) ℂ),
          (∀ W : Submodule ℂ (Fin m → ℂ), (∀ g : H, ∀ v ∈ W, (U g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
          (fun g => (U g).val.trace / (Fintype.card (Fin m) : ℂ)) = χ}))
    ((count 1).1+(count 2).1+(count 3).1+
      (count 4).1+(count 5).1 = 195) ∧
    ((count 1).2+(count 2).2+(count 3).2+
      (count 4).2+(count 5).2 = 729))))))))) ∧
((((    (SpecGate.quantum_orbit_rows ∧ (SpecGate.quantum_orbit_rows =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ) (D : I → I → Prop) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i j, i ≠ j → ∃ k : H, (∀ g, c (k*g*k⁻¹) = c g) ∧
      (D (k.val i) (k.val j) ∨ (a = 1/2 ∧ D (k.val j) (k.val i)))) →
    let L := fun M : Matrix I I ℝ => ∑ g : H, c g * ∏ i, M i (g.val i)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    L (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)) ≤ L (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re))) ↔
    ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (l : ℕ), 1 ≤ l →
    ∀ m : ℕ, 1 ≤ m → ∀ (u v : I × X × X × Bool → ℕ) (i j : I), i ≠ j → D i j →
    let S := Set.Icc (fun _ : I × X × X × Bool => (-1:ℝ)) (fun _ => 1)
    let w := fun x : I × X × X × Bool → ℝ => ∏ k, (1+x k)^(u k)*(1-x k)^(v k)
    let R := fun (t : ℝ) (n : ℕ) => ∏ k ∈ range n, (1-t/((k:ℝ)+1))
    let P := fun (t : ℝ) (A : Matrix X X ℂ) => ∑ k ∈ range m,
      (↑(R t k*t/((k:ℝ)+1) : ℝ) : ℂ) • (1-(1-A)^(k+1))
    let f := fun x : I × X × X × Bool → ℝ =>
      let W := fun i : I => Matrix.of fun j k : X => (↑((2*(Fintype.card X:ℝ))⁻¹) : ℂ) *
        ((x (i,j,k,false):ℂ) + (x (i,j,k,true):ℂ)*Complex.I)
      let A := fun i => (↑(∑ k ∈ range l, (1-((W i)ᴴ * W i).trace.re)^k : ℝ) : ℂ) • (W i*(W i)ᴴ)
      let B := Matrix.of fun i j => if i = j then (1:ℝ) else
        (P a (A i) * P (1-a) (A j)).trace.re
      let p := fun i j : I => ∑ g : H, if g.val i = j then
        c g * ∏ k ∈ univ.erase i, B k (g.val k) else 0
      if a = 1/2 then p i j + p j i else p i j
    (∫ x in S, w x * f x)/(∫ x in S, w x) ≤
      2*Fintype.card I*(∑ g, |c g|)*(Fintype.card X * (R a m+R (1-a) m)))))) ∧
    (SpecGate.classical_orbit_rows ∧ (SpecGate.classical_orbit_rows =
    (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (H : Subgroup (Perm I)) (c : H → ℝ) (D : I → I → Prop) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i j, i ≠ j → ∃ k : H, (∀ g, c (k*g*k⁻¹) = c g) ∧
      (D (k.val i) (k.val j) ∨ (a = 1/2 ∧ D (k.val j) (k.val i)))) →
    let L := fun M : Matrix I I ℝ => ∑ g : H, c g * ∏ i, M i (g.val i)
    ((∀ (X Y : Type) [Fintype X] [Fintype Y] (P : Matrix I X ℝ) (T : Matrix X Y ℝ),
      (∀ i, (∀ x, 0 ≤ P i x) ∧ ∑ x, P i x = 1) → (∀ i, (∀ x, 0 ≤ T i x) ∧ ∑ x, T i x = 1) →
      L (Matrix.of fun i j => ∑ x, (P*T) i x ^ a * (P*T) j x ^ (1-a)) ≤ L (Matrix.of (fun i j => ∑ x, P i x ^ a * P j x ^ (1-a)))) ↔
    let X := Fin (if a = 1/2 then (Fintype.card I + 1).choose 2 else Fintype.card I ^ 2)
    ∀ l : ℕ, 1 ≤ l →
    ∀ m : ℕ, 1 ≤ m → ∀ (u v : I × X × Bool → ℕ) (i j : I), i ≠ j → D i j →
    let S := Set.Icc (fun _ : I × X × Bool => (-1:ℝ)) (fun _ => 1)
    let w := fun x : I × X × Bool → ℝ => ∏ k, (1+x k)^(u k)*(1-x k)^(v k)
    let R := fun (t : ℝ) (n : ℕ) => ∏ k ∈ range n, (1-t/((k:ℝ)+1))
    let P := fun (t : ℝ) (A : Matrix X X ℂ) => ∑ k ∈ range m,
      (↑(R t k*t/((k:ℝ)+1) : ℝ) : ℂ) • (1-(1-A)^(k+1))
    let f := fun x : I × X × Bool → ℝ =>
      let x := fun p : I × X × X × Bool =>
        if p.2.1 = p.2.2.1 then x (p.1,p.2.1,p.2.2.2) else 0
      let W := fun i : I => Matrix.of fun j k : X => (↑((2*(Fintype.card X:ℝ))⁻¹) : ℂ) *
        ((x (i,j,k,false):ℂ) + (x (i,j,k,true):ℂ)*Complex.I)
      let A := fun i => (↑(∑ k ∈ range l, (1-((W i)ᴴ * W i).trace.re)^k : ℝ) : ℂ) • (W i*(W i)ᴴ)
      let B := Matrix.of fun i j => if i = j then (1:ℝ) else
        (P a (A i) * P (1-a) (A j)).trace.re
      let p := fun i j : I => ∑ g : H, if g.val i = j then
        c g * ∏ k ∈ univ.erase i, B k (g.val k) else 0
      if a = 1/2 then p i j + p j i else p i j
    (∫ x in S, w x * f x)/(∫ x in S, w x) ≤
      2*Fintype.card I*(∑ g, |c g|)*(Fintype.card X * (R a m+R (1-a) m))))))) ∧
(    (SpecGate.fidelity_orbit_rows ∧ (SpecGate.fidelity_orbit_rows =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ) (D : I → I → Prop),
    (∀ i j, i ≠ j → ∃ k : H, (∀ g, c (k*g*k⁻¹) = c g) ∧
      (D (k.val i) (k.val j) ∨ ((1/2:ℝ) = 1/2 ∧ D (k.val j) (k.val i)))) →
    let L := fun M : Matrix I I ℝ => ∑ g : H, c g * ∏ i, M i (g.val i)
    ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    L (Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix Y Y ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (σ i) * cfc Real.sqrt (σ j)) * U).trace.re|})) ≤ L (Matrix.of (fun i j => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧
        r = |((cfc Real.sqrt (ρ i) * cfc Real.sqrt (ρ j)) * U).trace.re|}))) ↔
    ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (l : ℕ), 1 ≤ l →
    ∀ m : ℕ, 1 ≤ m → ∀ (u v : I × X × X × Bool → ℕ) (i j : I), i ≠ j → D i j →
    let S := Set.Icc (fun _ : I × X × X × Bool => (-1:ℝ)) (fun _ => 1)
    let w := fun x : I × X × X × Bool → ℝ => ∏ k, (1+x k)^(u k)*(1-x k)^(v k)
    let R := fun (t : ℝ) (n : ℕ) => ∏ k ∈ range n, (1-t/((k:ℝ)+1))
    let P := fun (t : ℝ) (A : Matrix X X ℂ) => ∑ k ∈ range m,
      (↑(R t k*t/((k:ℝ)+1) : ℝ) : ℂ) • (1-(1-A)^(k+1))
    let f := fun x : I × X × X × Bool → ℝ =>
      let W := fun i : I => Matrix.of fun j k : X => (↑((2*(Fintype.card X:ℝ))⁻¹) : ℂ) *
        ((x (i,j,k,false):ℂ) + (x (i,j,k,true):ℂ)*Complex.I)
      let A := fun i => (↑(∑ k ∈ range l, (1-((W i)ᴴ * W i).trace.re)^k : ℝ) : ℂ) • (W i*(W i)ᴴ)
      let B := Matrix.of fun i j => if i = j then (1:ℝ) else
        (P (1/2) (A i*A j)).trace.re
      let p := fun i j : I => ∑ g : H, if g.val i = j then
        c g * ∏ k ∈ univ.erase i, B k (g.val k) else 0
      if (1/2:ℝ) = 1/2 then p i j + p j i else p i j
    (∫ x in S, w x * f x)/(∫ x in S, w x) ≤
      2*Fintype.card I*(∑ g, |c g|)*(Fintype.card X * R (1/2) m))))) ∧
    (SpecGate.photon_factorial_moments ∧ (SpecGate.photon_factorial_moments =
    (∀ (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (f : J → I) (H : Matrix I I ℂ), H.PosSemidef →
    ((∫ x : I → ℂ, (Real.exp (-(∑ i, ‖x i‖^2)) / Real.pi ^ Fintype.card I) *
      (∫ n : I → ℕ, (∏ i, Real.exp (-(‖(cfc Real.sqrt H *ᵥ x) i‖^2)) *
        ((‖(cfc Real.sqrt H *ᵥ x) i‖^2)^(n i) / (Nat.factorial (n i) : ℝ))) *
        (∏ i, ((n i).descFactorial (Fintype.card {j // f j = i}) : ℝ)) ∂MeasureTheory.Measure.pi
          (fun _ : I => (MeasureTheory.Measure.count : MeasureTheory.Measure ℕ))) : ℝ) : ℂ) =
      (H.submatrix f f).permanent))))) ∧
((    (SpecGate.photon_generating_function ∧ (SpecGate.photon_generating_function =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (A : Matrix I I ℝ) (b : ℝ) (z : I → ℝ),
    let H := Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(A i j : ℂ)
    let D := Matrix.diagonal (fun i => (Real.sqrt (z i) : ℂ))
    let T := (1 : Matrix I I ℂ) - (b:ℂ) • (D * H * D)
    let y := fun (x : I → ℂ) (i : I) => ‖(cfc Real.sqrt H *ᵥ x) i‖^2
    H.PosSemidef → (∀ i, 0 ≤ z i) → (b = 1 ∨ b = -1) → T.PosDef →
    (∫ x : I → ℂ, (Real.exp (-(∑ i, ‖x i‖^2)) / Real.pi ^ Fintype.card I) *
      (∫ n : I → ℕ, (∏ i, Real.exp (-(y x i)) *
        ((y x i)^(n i) / (Nat.factorial (n i) : ℝ))) *
        (∏ i, (1+b*z i)^(n i)) ∂MeasureTheory.Measure.pi
          (fun _ : I => (MeasureTheory.Measure.count : MeasureTheory.Measure ℕ)))) = T.det.re⁻¹))) ∧
    (SpecGate.faithful_ordered_gap ∧ (SpecGate.faithful_ordered_gap =
    (∀ a g C : ℝ, a ∈ Set.Ioo (0:ℝ) 1 → 1/4 < g → 0 ≤ C →
    ∃ (ρ : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) (b δ : ℝ),
      (∀ i, (ρ i).PosSemidef) ∧ (∀ i, (ρ i).trace = 1) ∧
      let V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ :=
        ![!![1,0,0,0; 0,0,0,0; 0,1,0,0],!![0,0,0,0; 0,0,1,0; 0,0,0,1]]
      (∑ e, (V e)ᴴ * V e) = 1 ∧ 0 < b ∧ 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ →
      let η := fun i => ((1-t:ℝ):ℂ) • ρ i + (t:ℂ) •
      (Matrix.diagonal (fun _ : Fin 4 => ((1/4:ℝ):ℂ)))
    let σ := fun i => ∑ e, V e * η i * (V e)ᴴ
    (∀ i, (η i).PosDef) ∧ (∀ i, (η i).trace = 1) ∧
    (∀ i j, (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)) i j - (Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (η i) * cfc (fun v : ℝ => v ^ (1-a)) (η j)).trace.re)) i j ≤ b) ∧
      ∀ (F : Type) [Fintype F] (R : F → Matrix (Fin 4) (Fin 3) ℂ), (∑ e, (R e)ᴴ * R e) = 1 → ∃ i,
      let d := fun Z : Matrix (Fin 4) (Fin 4) ℂ => sSup {r : ℝ | ∃ U : Matrix (Fin 4) (Fin 4) ℂ,
        ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
      C * b^g < d ((∑ e, R e * σ i * (R e)ᴴ) - η i))))) ∧
(    (SpecGate.interior_spectral_radius ∧ (SpecGate.interior_spectral_radius =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (B : Matrix I I ℝ),
    (∀ i j, 0 ≤ B i j) → (spectralRadius ℂ (B.map Complex.ofRealHom) < 1 ↔
      ∃ v : I → ℝ, (∀ i, 0 < v i) ∧ ∀ i, (∑ j, B i j * v j) < v i)))) ∧
(    (SpecGate.one_point_recovery ∧ (SpecGate.one_point_recovery =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ),
    (∀ i, (ρ i).PosSemidef) → a ∈ Set.Ioo (0:ℝ) 1 → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    ((∃ z : I → ℝ, (∀ i, 0 < z i) ∧
      spectralRadius ℂ ((Matrix.diagonal z * B).map Complex.ofRealHom) < 1 ∧
      spectralRadius ℂ ((Matrix.diagonal z * C).map Complex.ofRealHom) < 1 ∧
      (1 - Matrix.diagonal z * B).det⁻¹ = (1 - Matrix.diagonal z * C).det⁻¹) ↔
    ∃ R : E ⊕ Y → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧
    ∀ i, (∑ e, R e * σ i * (R e)ᴴ) = ρ i)))) ∧
    (SpecGate.logarithmic_bound ∧ (SpecGate.logarithmic_bound =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (M N : Matrix I I ℝ),
    (∀ i j, 0 ≤ M i j) → (∀ i, M i i = 1) → (∀ i j, M i j ≤ N i j) → (∀ i j, N i j ≤ 1) →
    let l := Real.log (N.permanent / M.permanent)
    1 ≤ M.permanent ∧ M.permanent ≤ N.permanent ∧
    N.permanent ≤ (Fintype.card I).factorial ∧
    N.permanent - M.permanent ≤ (Fintype.card I).factorial * (1 - Real.exp (-l))))))))) ∧
(((    (SpecGate.simultaneous_weighted_cap ∧ (SpecGate.simultaneous_weighted_cap =
    (∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (_j : I × Y) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ) (p : I → ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, 0 < p i) → (∑ i, p i) = 1 → (∑ e, (V e)ᴴ * V e) = 1 →
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let C := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    let c := Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2)
    let d := fun Z : Matrix X X ℂ => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    ∃ R : (Unit ⊕ Y) × (E ⊕ (I × Y)) → Matrix X Y ℂ, (∑ e, (R e)ᴴ * R e) = 1 ∧
      ∑ i, p i * d ((∑ e, R e * σ i * (R e)ᴴ) - ρ i)^2 ≤
      min 4 (4 * c * ∑ i, ∑ k ∈ univ.erase i, Real.sqrt (p i * p k) *
        Real.sqrt (min (C i k - B i k) (C k i - B k i)))))) ∧
    (SpecGate.fidelity_preserving_readout ∧ (SpecGate.fidelity_preserving_readout =
    (∀ m : ℕ,
    let X := Fin m → Fin 2
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![1,0; 3/5,4/5]
    let u := fun i x : X => ∏ k, W (i k) (x k)
    let ρ : X → Matrix X X ℂ := fun i => Matrix.of fun x y => ((u i x * u i y : ℝ) : ℂ)
    let V := fun x : X => (Matrix.single x x 1 : Matrix X X ℂ)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let d := fun Z : Matrix X X ℂ => sSup {r : ℝ | ∃ U : Matrix X X ℂ,
      ((1-Uᴴ*U).PosSemidef ∧ (1-U*Uᴴ).PosSemidef) ∧ r = |(Z*U).trace.re|}
    let F := fun τ : X → Matrix X X ℂ => Matrix.of fun i j => d (cfc Real.sqrt (τ i) * cfc Real.sqrt (τ j))
    (∀ i, (ρ i).PosSemidef) ∧ (∀ i, (ρ i).trace = 1) ∧ (∑ e, (V e)ᴴ * V e) = 1 ∧
    F ρ = F σ ∧ (F ρ).permanent = (F σ).permanent ∧
    ∀ (E : Type) [Fintype E] (R : E → Matrix X X ℂ), (∑ e, (R e)ᴴ * R e) = 1 →
      ∃ i, 2*(1-(1-17/25*(144/1156):ℝ)^m) ≤ d ((∑ e, R e * σ i * (R e)ᴴ) - ρ i))))) ∧
(    (SpecGate.readout_threshold ∧ (SpecGate.readout_threshold =
    (let r := (1-17/25*(144/1156):ℝ)
    (1.99:ℝ) < 2*(1-r^80) ∧
    Filter.Tendsto (fun m : ℕ => 2*(1-r^m)) Filter.atTop (nhds 2)))) ∧
(    (SpecGate.pure_output_criterion ∧ (SpecGate.pure_output_criterion =
    (∀ (I X Y : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (_y : Y) (P : I → Matrix X Unit ℂ) (Q : I → Matrix Y Unit ℂ),
    (∀ i, (P i)ᴴ * P i = 1) → (∀ i, (Q i)ᴴ * Q i = 1) →
    let U := Matrix.of fun (x : X) (i : I) => P i x ()
    let W := Matrix.of fun (y : Y) (i : I) => Q i y ()
    let M := Uᴴ * U
    let N := Wᴴ * W
    ((∃ (F : Type) (iF : Fintype F), letI : Fintype F := iF; ∃ V : F → Matrix Y X ℂ, (∑ e, (V e)ᴴ * V e) = 1 ∧
      ∀ i, (∑ e, V e * (P i*(P i)ᴴ) * (V e)ᴴ) = Q i*(Q i)ᴴ) ↔
    (∃ (F : Type) (iF : Fintype F), letI : Fintype F := iF; ∃ w : I → F → ℂ,
      (∀ i, (∑ e, star (w i e) * w i e) = 1) ∧
      ∀ i j, M i j = (∑ e, star (w i e) * w j e) * N i j))))) ∧
    (SpecGate.nonnegative_output_growth ∧ (SpecGate.nonnegative_output_growth =
    (∀ (I X Y : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (E : Type) [Fintype E] (P : I → Matrix X Unit ℂ) (Q : I → Matrix Y Unit ℂ) (V : E → Matrix Y X ℂ),
    (∀ i, (P i)ᴴ * P i = 1) → (∀ i, (Q i)ᴴ * Q i = 1) →
    (∑ e, (V e)ᴴ * V e) = 1 → (∀ i, (∑ e, V e * (P i*(P i)ᴴ) * (V e)ᴴ) = Q i*(Q i)ᴴ) →
    let U := Matrix.of fun (x : X) (i : I) => P i x ()
    let W := Matrix.of fun (y : Y) (i : I) => Q i y ()
    let M := Uᴴ * U
    let N := Wᴴ * W
    (∀ g : Perm I, 0 ≤ ∏ i, N i (g i)) →
    ∀ u : I → ℂ,
    let p := fun A : Matrix I I ℂ =>
      (∑ g : Perm I, ∑ h : Perm I, ∏ j, star (u (g j))*u (h j)*A (g j) (h j)) /
        ((Fintype.card I).factorial : ℂ)
    (p M).re ≤ (p N).re)))))) ∧
((    (SpecGate.seven_state_channel ∧ (SpecGate.seven_state_channel =
    (∀ z : ℂ, IsPrimitiveRoot z 5 →
    let s := fun i : Fin 7 => if i.val < 2 then (1:ℂ) else ((Real.sqrt 2 : ℝ):ℂ)⁻¹
    let v := fun i : Fin 7 =>
      ![s i * (![1,0,1,1,1,1,1] : Fin 7 → ℂ) i,
        s i * (![0,1,1,z,z^2,z^3,z^4] : Fin 7 → ℂ) i]
    let w := fun (i : Fin 7) (k : Fin 2 × Fin 2) => v i k.1 * star (v i k.2)
    let A := Matrix.of fun i j => ∑ k, star (v i k)*v j k
    let B := Matrix.of fun i j => ∑ k, star (w i k)*w j k
    (∀ i, A i i = 1) ∧ (∀ i, B i i = 1) ∧
    ∃ V : Fin 2 ⊕ (Fin 2 × Fin 2) → Matrix (Fin 2) (Fin 2 × Fin 2) ℂ, (∑ e, (V e)ᴴ * V e) = 1 ∧
      ∀ i,
        let P := Matrix.of fun (k : Fin 2 × Fin 2) (_j : Unit) => w i k
        let Q := Matrix.of fun (k : Fin 2) (_j : Unit) => v i k
        (∑ e, V e * (P * Pᴴ) * (V e)ᴴ) = Q * Qᴴ))) ∧
    (SpecGate.intensity_transform_criterion ∧ (SpecGate.intensity_transform_criterion =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (b : ℝ),
    u.IsHermitian → (b = 1 ∨ b = -1) → ((∀ z : I → ℝ, (∀ i, 0 < z i) →
    ∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let a := (1/2:ℝ)
    let A := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let H := fun M : Matrix I I ℝ => Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(M i j : ℂ)
    let D := Matrix.diagonal (fun i => (Real.sqrt (z i) : ℂ))
    let T := fun M : Matrix I I ℝ => (1 : Matrix I I ℂ) - (b:ℂ) • (D * H M * D)
    let L := fun M : Matrix I I ℝ =>
      ∫ x : I → ℂ, (Real.exp (-(∑ i, ‖x i‖^2)) / Real.pi ^ Fintype.card I) *
        Real.exp (b * ∑ i, z i * ‖(cfc Real.sqrt (H M) *ᵥ x) i‖^2)
    (H A).PosSemidef → (H B).PosSemidef →
    (T A).PosDef → (T B).PosDef → L A ≤ L B) ↔
    (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ b ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re)))))) ∧
(    (SpecGate.intensity_moment_criterion ∧ (SpecGate.intensity_moment_criterion =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ),
    u.IsHermitian → ((∀ (J : Type) [Fintype J] [DecidableEq J] (f : J → I),
    ∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let a := (1/2:ℝ)
    let A := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let H := fun M : Matrix I I ℝ => Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(M i j : ℂ)
    let L := fun M : Matrix I I ℝ =>
      ∫ x : I → ℂ, (Real.exp (-(∑ i, ‖x i‖^2)) / Real.pi ^ Fintype.card I) *
        ∏ j, ‖(cfc Real.sqrt (H M) *ᵥ x) (f j)‖^2
    (H A).PosSemidef → (H B).PosSemidef →
    L A ≤ L B) ↔
    (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ (1:ℝ) ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re))))) ∧
(    (SpecGate.intensity_inverse_criterion ∧ (SpecGate.intensity_inverse_criterion =
    (∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (s : I → ℝ),
    u.IsHermitian → (∀ i, s i ∈ Set.Ioo (0:ℝ) 1) → ((∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (∑ e, (V e)ᴴ * V e) = 1 →
    let a := (1/2:ℝ)
    let A := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (ρ i) * cfc (fun v : ℝ => v ^ (1-a)) (ρ j)).trace.re)
    let σ := fun i => ∑ e, V e * ρ i * (V e)ᴴ
    let B := Matrix.of (fun i j => (cfc (fun u : ℝ => u ^ a) (σ i) * cfc (fun v : ℝ => v ^ (1-a)) (σ j)).trace.re)
    let H := fun M : Matrix I I ℝ => Matrix.of fun i j =>
      if i = j then ((1:ℝ):ℂ) else ((1:ℝ):ℂ)*u i j*(M i j : ℂ)
    let W := fun M : Matrix I I ℝ =>
      ∫⁻ x : I → ℂ, ENNReal.ofReal (Real.exp (-(∑ i, ‖x i‖^2)) / Real.pi ^ Fintype.card I) *
        (ENNReal.ofReal (∏ i, (‖(cfc Real.sqrt (H M) *ᵥ x) i‖^2) ^ s i))⁻¹
    (H A).PosSemidef → (H B).PosSemidef → W A ≤ W B) ↔
    (∀ c : Perm I, c.IsCycle → 3 ≤ c.support.card →
      0 ≤ (-1:ℝ) ^ c.support.card * (∏ i ∈ c.support, u i (c i)).re))))) ∧
    (SpecGate.resolvent_constant ∧ (SpecGate.resolvent_constant =
    (∀ a : ℝ, a ∈ Set.Ioo (0:ℝ) 1 →
    let c := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), t ^ (-b) / (1+t)
    let m := fun b : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.rpowIntegrand₀₁ b t 1
    0 < c a ∧ c (1/2) = Real.pi ∧ c a = c (1-a) ∧
    Real.sqrt (m a * (1/(1-a) + 1/a)) / m (1/2) =
      Real.sqrt (c a * (1/a + 1/(1-a))) / c (1/2)))))))))))) :=
  And.intro
    (And.intro
      (And.intro
        (And.intro
          (And.intro
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.petz_data_processing spec_gate_petz_data_processing)
                (And.intro QuantumImmanantPetz.petz_root_transfer spec_gate_petz_root_transfer))
              (And.intro
                (And.intro QuantumImmanantPetz.overlap_permanent_monotone spec_gate_overlap_permanent_monotone)
                (And.intro QuantumImmanantPetz.exact_repeated_permanent spec_gate_exact_repeated_permanent)))
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.mixture_petz_at_equality spec_gate_mixture_petz_at_equality)
                (And.intro QuantumImmanantPetz.classical_sqrt_recovery spec_gate_classical_sqrt_recovery))
              (And.intro
                (And.intro QuantumImmanantPetz.classical_sqrt_optimal spec_gate_classical_sqrt_optimal)
                (And.intro
                  (And.intro QuantumImmanantPetz.fixed_graph_detection spec_gate_fixed_graph_detection)
                  (And.intro QuantumImmanantPetz.unrestricted_coverage spec_gate_unrestricted_coverage)))))
          (And.intro
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.symmetric_immanant_real spec_gate_symmetric_immanant_real)
                (And.intro QuantumImmanantPetz.immanant_increase_iff spec_gate_immanant_increase_iff))
              (And.intro
                (And.intro QuantumImmanantPetz.quantum_residual spec_gate_quantum_residual)
                (And.intro
                  (And.intro QuantumImmanantPetz.simultaneous_weighted spec_gate_simultaneous_weighted)
                  (And.intro QuantumImmanantPetz.balanced_port_probability spec_gate_balanced_port_probability))))
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.triad_phase_criterion spec_gate_triad_phase_criterion)
                (And.intro QuantumImmanantPetz.path_control spec_gate_path_control))
              (And.intro
                (And.intro QuantumImmanantPetz.simultaneous_eighth spec_gate_simultaneous_eighth)
                (And.intro
                  (And.intro QuantumImmanantPetz.directed_immanant_real spec_gate_directed_immanant_real)
                  (And.intro QuantumImmanantPetz.abelian_orbit_test spec_gate_abelian_orbit_test))))))
        (And.intro
          (And.intro
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.normal_degree_test spec_gate_normal_degree_test)
                (And.intro QuantumImmanantPetz.normal_character_formula spec_gate_normal_character_formula))
              (And.intro
                (And.intro QuantumImmanantPetz.four_state_obstruction spec_gate_four_state_obstruction)
                (And.intro QuantumImmanantPetz.three_state_obstruction spec_gate_three_state_obstruction)))
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.two_state_obstruction spec_gate_two_state_obstruction)
                (And.intro QuantumImmanantPetz.three_mode_determinant spec_gate_three_mode_determinant))
              (And.intro
                (And.intro QuantumImmanantPetz.canonical_bunching_recovery spec_gate_canonical_bunching_recovery)
                (And.intro
                  (And.intro QuantumImmanantPetz.reciprocal_determinant_recovery spec_gate_reciprocal_determinant_recovery)
                  (And.intro QuantumImmanantPetz.finite_rotation_envelope spec_gate_finite_rotation_envelope)))))
          (And.intro
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.dominated_reference_tail spec_gate_dominated_reference_tail)
                (And.intro QuantumImmanantPetz.marked_triangle_bound spec_gate_marked_triangle_bound))
              (And.intro
                (And.intro QuantumImmanantPetz.ternary_character_antitone spec_gate_ternary_character_antitone)
                (And.intro
                  (And.intro QuantumImmanantPetz.localization_remainder spec_gate_localization_remainder)
                  (And.intro QuantumImmanantPetz.unique_minimal_normal spec_gate_unique_minimal_normal))))
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.exceptional_normal_characters spec_gate_exceptional_normal_characters)
                (And.intro QuantumImmanantPetz.simultaneous_capped spec_gate_simultaneous_capped))
              (And.intro
                (And.intro QuantumImmanantPetz.faithful_two_obstruction spec_gate_faithful_two_obstruction)
                (And.intro
                  (And.intro QuantumImmanantPetz.faithful_three_obstruction spec_gate_faithful_three_obstruction)
                  (And.intro QuantumImmanantPetz.faithful_many_obstruction spec_gate_faithful_many_obstruction)))))))
      (And.intro
        (And.intro
          (And.intro
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.ordered_gap_obstruction spec_gate_ordered_gap_obstruction)
                (And.intro QuantumImmanantPetz.root_fidelity_data_processing spec_gate_root_fidelity_data_processing))
              (And.intro
                (And.intro QuantumImmanantPetz.root_fidelity_increase spec_gate_root_fidelity_increase)
                (And.intro QuantumImmanantPetz.root_fidelity_corners spec_gate_root_fidelity_corners)))
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.classical_arrow_criterion spec_gate_classical_arrow_criterion)
                (And.intro QuantumImmanantPetz.quantum_arrow_criterion spec_gate_quantum_arrow_criterion))
              (And.intro
                (And.intro QuantumImmanantPetz.fidelity_edge_criterion spec_gate_fidelity_edge_criterion)
                (And.intro
                  (And.intro QuantumImmanantPetz.trace_norm_formula spec_gate_trace_norm_formula)
                  (And.intro QuantumImmanantPetz.binary_quarter spec_gate_binary_quarter)))))
          (And.intro
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.phased_permanent_growth spec_gate_phased_permanent_growth)
                (And.intro QuantumImmanantPetz.phased_bunching_recovery spec_gate_phased_bunching_recovery))
              (And.intro
                (And.intro QuantumImmanantPetz.signed_gaussian_growth spec_gate_signed_gaussian_growth)
                (And.intro
                  (And.intro QuantumImmanantPetz.gaussian_equality_recovery spec_gate_gaussian_equality_recovery)
                  (And.intro QuantumImmanantPetz.permanent_cycle_criterion spec_gate_permanent_cycle_criterion))))
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.gaussian_cycle_criterion spec_gate_gaussian_cycle_criterion)
                (And.intro QuantumImmanantPetz.classical_rational_rows spec_gate_classical_rational_rows))
              (And.intro
                (And.intro QuantumImmanantPetz.quantum_rational_rows spec_gate_quantum_rational_rows)
                (And.intro
                  (And.intro QuantumImmanantPetz.fidelity_rational_rows spec_gate_fidelity_rational_rows)
                  (And.intro QuantumImmanantPetz.decreasing_immanant_iff spec_gate_decreasing_immanant_iff))))))
        (And.intro
          (And.intro
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.unrotated_mixture_rate spec_gate_unrotated_mixture_rate)
                (And.intro QuantumImmanantPetz.weighted_observable_contraction spec_gate_weighted_observable_contraction))
              (And.intro
                (And.intro QuantumImmanantPetz.rotated_mixture_rate spec_gate_rotated_mixture_rate)
                (And.intro QuantumImmanantPetz.complex_mellin_normalization spec_gate_complex_mellin_normalization)))
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.averaged_mixture_rate spec_gate_averaged_mixture_rate)
                (And.intro QuantumImmanantPetz.rotation_probability spec_gate_rotation_probability))
              (And.intro
                (And.intro QuantumImmanantPetz.all_moment_cycle_criterion spec_gate_all_moment_cycle_criterion)
                (And.intro
                  (And.intro QuantumImmanantPetz.repeated_moment_recovery spec_gate_repeated_moment_recovery)
                  (And.intro QuantumImmanantPetz.inverse_moment_criterion spec_gate_inverse_moment_criterion)))))
          (And.intro
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.inverse_moment_recovery spec_gate_inverse_moment_recovery)
                (And.intro QuantumImmanantPetz.elementary_normal_support spec_gate_elementary_normal_support))
              (And.intro
                (And.intro QuantumImmanantPetz.exceptional_character_test spec_gate_exceptional_character_test)
                (And.intro
                  (And.intro QuantumImmanantPetz.three_column_cancellation spec_gate_three_column_cancellation)
                  (And.intro QuantumImmanantPetz.two_sided_residual spec_gate_two_sided_residual))))
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.triple_fifth spec_gate_triple_fifth)
                (And.intro QuantumImmanantPetz.optical_sector_pair spec_gate_optical_sector_pair))
              (And.intro
                (And.intro QuantumImmanantPetz.optical_sector_probability spec_gate_optical_sector_probability)
                (And.intro
                  (And.intro QuantumImmanantPetz.seven_photon_obstruction spec_gate_seven_photon_obstruction)
                  (And.intro QuantumImmanantPetz.binary_word_necessity spec_gate_binary_word_necessity))))))))
    (And.intro
      (And.intro
        (And.intro
          (And.intro
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.symmetric_group_classification spec_gate_symmetric_group_classification)
                (And.intro QuantumImmanantPetz.involution_generators spec_gate_involution_generators))
              (And.intro
                (And.intro QuantumImmanantPetz.abelian_matching_necessity spec_gate_abelian_matching_necessity)
                (And.intro QuantumImmanantPetz.exponent_two_classification spec_gate_exponent_two_classification)))
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.matching_factorization spec_gate_matching_factorization)
                (And.intro QuantumImmanantPetz.abelian_directed_classification spec_gate_abelian_directed_classification))
              (And.intro
                (And.intro QuantumImmanantPetz.abelian_two_group_classification spec_gate_abelian_two_group_classification)
                (And.intro
                  (And.intro QuantumImmanantPetz.abelian_prime_divisors spec_gate_abelian_prime_divisors)
                  (And.intro QuantumImmanantPetz.alphabet_compression spec_gate_alphabet_compression)))))
          (And.intro
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.finite_alphabet_rows spec_gate_finite_alphabet_rows)
                (And.intro QuantumImmanantPetz.classical_arithmetic_test spec_gate_classical_arithmetic_test))
              (And.intro
                (And.intro QuantumImmanantPetz.quantum_arithmetic_test spec_gate_quantum_arithmetic_test)
                (And.intro
                  (And.intro QuantumImmanantPetz.fidelity_arithmetic_test spec_gate_fidelity_arithmetic_test)
                  (And.intro QuantumImmanantPetz.character_arithmetic_test spec_gate_character_arithmetic_test))))
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.cube_polynomial_average spec_gate_cube_polynomial_average)
                (And.intro QuantumImmanantPetz.power_tail_control spec_gate_power_tail_control))
              (And.intro
                (And.intro QuantumImmanantPetz.five_letter_classification spec_gate_five_letter_classification)
                (And.intro
                  (And.intro QuantumImmanantPetz.finite_census_certificates spec_gate_finite_census_certificates)
                  (And.intro QuantumImmanantPetz.sample_sylvester spec_gate_sample_sylvester))))))
        (And.intro
          (And.intro
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.sample_whitening spec_gate_sample_whitening)
                (And.intro QuantumImmanantPetz.sample_collision spec_gate_sample_collision))
              (And.intro
                (And.intro QuantumImmanantPetz.sample_flag spec_gate_sample_flag)
                (And.intro QuantumImmanantPetz.sample_small_state spec_gate_sample_small_state)))
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.sample_posterior spec_gate_sample_posterior)
                (And.intro QuantumImmanantPetz.sample_three_letters spec_gate_sample_three_letters))
              (And.intro
                (And.intro QuantumImmanantPetz.sample_coverage spec_gate_sample_coverage)
                (And.intro
                  (And.intro QuantumImmanantPetz.sample_four_letters spec_gate_sample_four_letters)
                  (And.intro QuantumImmanantPetz.sample_binomial spec_gate_sample_binomial)))))
          (And.intro
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.sample_extensions spec_gate_sample_extensions)
                (And.intro QuantumImmanantPetz.sample_eight_letters spec_gate_sample_eight_letters))
              (And.intro
                (And.intro QuantumImmanantPetz.sample_gaussian spec_gate_sample_gaussian)
                (And.intro
                  (And.intro QuantumImmanantPetz.sample_reciprocal spec_gate_sample_reciprocal)
                  (And.intro QuantumImmanantPetz.sample_mixed_optics spec_gate_sample_mixed_optics))))
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.sample_cut spec_gate_sample_cut)
                (And.intro QuantumImmanantPetz.sample_prior spec_gate_sample_prior))
              (And.intro
                (And.intro QuantumImmanantPetz.sample_seven_port spec_gate_sample_seven_port)
                (And.intro
                  (And.intro QuantumImmanantPetz.grid_series spec_gate_grid_series)
                  (And.intro QuantumImmanantPetz.grid_path_coefficients spec_gate_grid_path_coefficients)))))))
      (And.intro
        (And.intro
          (And.intro
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.grid_marked_grid spec_gate_grid_marked_grid)
                (And.intro QuantumImmanantPetz.grid_port_grid spec_gate_grid_port_grid))
              (And.intro
                (And.intro QuantumImmanantPetz.grid_fold_grid spec_gate_grid_fold_grid)
                (And.intro QuantumImmanantPetz.gaussian_normalization spec_gate_gaussian_normalization)))
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.gaussian_transform_integral spec_gate_gaussian_transform_integral)
                (And.intro QuantumImmanantPetz.gaussian_inverse_integral spec_gate_gaussian_inverse_integral))
              (And.intro
                (And.intro QuantumImmanantPetz.gaussian_wick_integral spec_gate_gaussian_wick_integral)
                (And.intro
                  (And.intro QuantumImmanantPetz.prior_deficit_estimate spec_gate_prior_deficit_estimate)
                  (And.intro QuantumImmanantPetz.prescribed_petz_constant spec_gate_prescribed_petz_constant)))))
          (And.intro
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.root_fidelity_affinity spec_gate_root_fidelity_affinity)
                (And.intro QuantumImmanantPetz.negative_unphased_criterion spec_gate_negative_unphased_criterion))
              (And.intro
                (And.intro QuantumImmanantPetz.mixed_photon_law spec_gate_mixed_photon_law)
                (And.intro
                  (And.intro QuantumImmanantPetz.mixed_photon_bounds spec_gate_mixed_photon_bounds)
                  (And.intro QuantumImmanantPetz.entries_iff_common_recovery spec_gate_entries_iff_common_recovery))))
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.singleton_recovery spec_gate_singleton_recovery)
                (And.intro QuantumImmanantPetz.classical_posterior_control spec_gate_classical_posterior_control))
              (And.intro
                (And.intro QuantumImmanantPetz.complete_support_transitivity spec_gate_complete_support_transitivity)
                (And.intro
                  (And.intro QuantumImmanantPetz.group_character_counts spec_gate_group_character_counts)
                  (And.intro QuantumImmanantPetz.group_character_totals spec_gate_group_character_totals))))))
        (And.intro
          (And.intro
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.quantum_orbit_rows spec_gate_quantum_orbit_rows)
                (And.intro QuantumImmanantPetz.classical_orbit_rows spec_gate_classical_orbit_rows))
              (And.intro
                (And.intro QuantumImmanantPetz.fidelity_orbit_rows spec_gate_fidelity_orbit_rows)
                (And.intro QuantumImmanantPetz.photon_factorial_moments spec_gate_photon_factorial_moments)))
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.photon_generating_function spec_gate_photon_generating_function)
                (And.intro QuantumImmanantPetz.faithful_ordered_gap spec_gate_faithful_ordered_gap))
              (And.intro
                (And.intro QuantumImmanantPetz.interior_spectral_radius spec_gate_interior_spectral_radius)
                (And.intro
                  (And.intro QuantumImmanantPetz.one_point_recovery spec_gate_one_point_recovery)
                  (And.intro QuantumImmanantPetz.logarithmic_bound spec_gate_logarithmic_bound)))))
          (And.intro
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.simultaneous_weighted_cap spec_gate_simultaneous_weighted_cap)
                (And.intro QuantumImmanantPetz.fidelity_preserving_readout spec_gate_fidelity_preserving_readout))
              (And.intro
                (And.intro QuantumImmanantPetz.readout_threshold spec_gate_readout_threshold)
                (And.intro
                  (And.intro QuantumImmanantPetz.pure_output_criterion spec_gate_pure_output_criterion)
                  (And.intro QuantumImmanantPetz.nonnegative_output_growth spec_gate_nonnegative_output_growth))))
            (And.intro
              (And.intro
                (And.intro QuantumImmanantPetz.seven_state_channel spec_gate_seven_state_channel)
                (And.intro QuantumImmanantPetz.intensity_transform_criterion spec_gate_intensity_transform_criterion))
              (And.intro
                (And.intro QuantumImmanantPetz.intensity_moment_criterion spec_gate_intensity_moment_criterion)
                (And.intro
                  (And.intro QuantumImmanantPetz.intensity_inverse_criterion spec_gate_intensity_inverse_criterion)
                  (And.intro QuantumImmanantPetz.resolvent_constant spec_gate_resolvent_constant))))))))

end QuantumImmanantPetz.Audit

#print axioms QuantumImmanantPetz.petz_data_processing
#print axioms QuantumImmanantPetz.petz_root_transfer
#print axioms QuantumImmanantPetz.overlap_permanent_monotone
#print axioms QuantumImmanantPetz.exact_repeated_permanent
#print axioms QuantumImmanantPetz.mixture_petz_at_equality
#print axioms QuantumImmanantPetz.classical_sqrt_recovery
#print axioms QuantumImmanantPetz.classical_sqrt_optimal
#print axioms QuantumImmanantPetz.fixed_graph_detection
#print axioms QuantumImmanantPetz.unrestricted_coverage
#print axioms QuantumImmanantPetz.symmetric_immanant_real
#print axioms QuantumImmanantPetz.immanant_increase_iff
#print axioms QuantumImmanantPetz.quantum_residual
#print axioms QuantumImmanantPetz.simultaneous_weighted
#print axioms QuantumImmanantPetz.balanced_port_probability
#print axioms QuantumImmanantPetz.triad_phase_criterion
#print axioms QuantumImmanantPetz.path_control
#print axioms QuantumImmanantPetz.simultaneous_eighth
#print axioms QuantumImmanantPetz.directed_immanant_real
#print axioms QuantumImmanantPetz.abelian_orbit_test
#print axioms QuantumImmanantPetz.normal_degree_test
#print axioms QuantumImmanantPetz.normal_character_formula
#print axioms QuantumImmanantPetz.four_state_obstruction
#print axioms QuantumImmanantPetz.three_state_obstruction
#print axioms QuantumImmanantPetz.two_state_obstruction
#print axioms QuantumImmanantPetz.three_mode_determinant
#print axioms QuantumImmanantPetz.canonical_bunching_recovery
#print axioms QuantumImmanantPetz.reciprocal_determinant_recovery
#print axioms QuantumImmanantPetz.finite_rotation_envelope
#print axioms QuantumImmanantPetz.dominated_reference_tail
#print axioms QuantumImmanantPetz.marked_triangle_bound
#print axioms QuantumImmanantPetz.ternary_character_antitone
#print axioms QuantumImmanantPetz.localization_remainder
#print axioms QuantumImmanantPetz.unique_minimal_normal
#print axioms QuantumImmanantPetz.exceptional_normal_characters
#print axioms QuantumImmanantPetz.simultaneous_capped
#print axioms QuantumImmanantPetz.faithful_two_obstruction
#print axioms QuantumImmanantPetz.faithful_three_obstruction
#print axioms QuantumImmanantPetz.faithful_many_obstruction
#print axioms QuantumImmanantPetz.ordered_gap_obstruction
#print axioms QuantumImmanantPetz.root_fidelity_data_processing
#print axioms QuantumImmanantPetz.root_fidelity_increase
#print axioms QuantumImmanantPetz.root_fidelity_corners
#print axioms QuantumImmanantPetz.classical_arrow_criterion
#print axioms QuantumImmanantPetz.quantum_arrow_criterion
#print axioms QuantumImmanantPetz.fidelity_edge_criterion
#print axioms QuantumImmanantPetz.trace_norm_formula
#print axioms QuantumImmanantPetz.binary_quarter
#print axioms QuantumImmanantPetz.phased_permanent_growth
#print axioms QuantumImmanantPetz.phased_bunching_recovery
#print axioms QuantumImmanantPetz.signed_gaussian_growth
#print axioms QuantumImmanantPetz.gaussian_equality_recovery
#print axioms QuantumImmanantPetz.permanent_cycle_criterion
#print axioms QuantumImmanantPetz.gaussian_cycle_criterion
#print axioms QuantumImmanantPetz.classical_rational_rows
#print axioms QuantumImmanantPetz.quantum_rational_rows
#print axioms QuantumImmanantPetz.fidelity_rational_rows
#print axioms QuantumImmanantPetz.decreasing_immanant_iff
#print axioms QuantumImmanantPetz.unrotated_mixture_rate
#print axioms QuantumImmanantPetz.weighted_observable_contraction
#print axioms QuantumImmanantPetz.rotated_mixture_rate
#print axioms QuantumImmanantPetz.complex_mellin_normalization
#print axioms QuantumImmanantPetz.averaged_mixture_rate
#print axioms QuantumImmanantPetz.rotation_probability
#print axioms QuantumImmanantPetz.all_moment_cycle_criterion
#print axioms QuantumImmanantPetz.repeated_moment_recovery
#print axioms QuantumImmanantPetz.inverse_moment_criterion
#print axioms QuantumImmanantPetz.inverse_moment_recovery
#print axioms QuantumImmanantPetz.elementary_normal_support
#print axioms QuantumImmanantPetz.exceptional_character_test
#print axioms QuantumImmanantPetz.three_column_cancellation
#print axioms QuantumImmanantPetz.two_sided_residual
#print axioms QuantumImmanantPetz.triple_fifth
#print axioms QuantumImmanantPetz.optical_sector_pair
#print axioms QuantumImmanantPetz.optical_sector_probability
#print axioms QuantumImmanantPetz.seven_photon_obstruction
#print axioms QuantumImmanantPetz.binary_word_necessity
#print axioms QuantumImmanantPetz.symmetric_group_classification
#print axioms QuantumImmanantPetz.involution_generators
#print axioms QuantumImmanantPetz.abelian_matching_necessity
#print axioms QuantumImmanantPetz.exponent_two_classification
#print axioms QuantumImmanantPetz.matching_factorization
#print axioms QuantumImmanantPetz.abelian_directed_classification
#print axioms QuantumImmanantPetz.abelian_two_group_classification
#print axioms QuantumImmanantPetz.abelian_prime_divisors
#print axioms QuantumImmanantPetz.alphabet_compression
#print axioms QuantumImmanantPetz.finite_alphabet_rows
#print axioms QuantumImmanantPetz.classical_arithmetic_test
#print axioms QuantumImmanantPetz.quantum_arithmetic_test
#print axioms QuantumImmanantPetz.fidelity_arithmetic_test
#print axioms QuantumImmanantPetz.character_arithmetic_test
#print axioms QuantumImmanantPetz.cube_polynomial_average
#print axioms QuantumImmanantPetz.power_tail_control
#print axioms QuantumImmanantPetz.five_letter_classification
#print axioms QuantumImmanantPetz.finite_census_certificates
#print axioms QuantumImmanantPetz.sample_sylvester
#print axioms QuantumImmanantPetz.sample_whitening
#print axioms QuantumImmanantPetz.sample_collision
#print axioms QuantumImmanantPetz.sample_flag
#print axioms QuantumImmanantPetz.sample_small_state
#print axioms QuantumImmanantPetz.sample_posterior
#print axioms QuantumImmanantPetz.sample_three_letters
#print axioms QuantumImmanantPetz.sample_coverage
#print axioms QuantumImmanantPetz.sample_four_letters
#print axioms QuantumImmanantPetz.sample_binomial
#print axioms QuantumImmanantPetz.sample_extensions
#print axioms QuantumImmanantPetz.sample_eight_letters
#print axioms QuantumImmanantPetz.sample_gaussian
#print axioms QuantumImmanantPetz.sample_reciprocal
#print axioms QuantumImmanantPetz.sample_mixed_optics
#print axioms QuantumImmanantPetz.sample_cut
#print axioms QuantumImmanantPetz.sample_prior
#print axioms QuantumImmanantPetz.sample_seven_port
#print axioms QuantumImmanantPetz.grid_series
#print axioms QuantumImmanantPetz.grid_path_coefficients
#print axioms QuantumImmanantPetz.grid_marked_grid
#print axioms QuantumImmanantPetz.grid_port_grid
#print axioms QuantumImmanantPetz.grid_fold_grid
#print axioms QuantumImmanantPetz.gaussian_normalization
#print axioms QuantumImmanantPetz.gaussian_transform_integral
#print axioms QuantumImmanantPetz.gaussian_inverse_integral
#print axioms QuantumImmanantPetz.gaussian_wick_integral
#print axioms QuantumImmanantPetz.prior_deficit_estimate
#print axioms QuantumImmanantPetz.prescribed_petz_constant
#print axioms QuantumImmanantPetz.root_fidelity_affinity
#print axioms QuantumImmanantPetz.negative_unphased_criterion
#print axioms QuantumImmanantPetz.mixed_photon_law
#print axioms QuantumImmanantPetz.mixed_photon_bounds
#print axioms QuantumImmanantPetz.entries_iff_common_recovery
#print axioms QuantumImmanantPetz.singleton_recovery
#print axioms QuantumImmanantPetz.classical_posterior_control
#print axioms QuantumImmanantPetz.complete_support_transitivity
#print axioms QuantumImmanantPetz.group_character_counts
#print axioms QuantumImmanantPetz.group_character_totals
#print axioms QuantumImmanantPetz.quantum_orbit_rows
#print axioms QuantumImmanantPetz.classical_orbit_rows
#print axioms QuantumImmanantPetz.fidelity_orbit_rows
#print axioms QuantumImmanantPetz.photon_factorial_moments
#print axioms QuantumImmanantPetz.photon_generating_function
#print axioms QuantumImmanantPetz.faithful_ordered_gap
#print axioms QuantumImmanantPetz.interior_spectral_radius
#print axioms QuantumImmanantPetz.one_point_recovery
#print axioms QuantumImmanantPetz.logarithmic_bound
#print axioms QuantumImmanantPetz.simultaneous_weighted_cap
#print axioms QuantumImmanantPetz.fidelity_preserving_readout
#print axioms QuantumImmanantPetz.readout_threshold
#print axioms QuantumImmanantPetz.pure_output_criterion
#print axioms QuantumImmanantPetz.nonnegative_output_growth
#print axioms QuantumImmanantPetz.seven_state_channel
#print axioms QuantumImmanantPetz.intensity_transform_criterion
#print axioms QuantumImmanantPetz.intensity_moment_criterion
#print axioms QuantumImmanantPetz.intensity_inverse_criterion
#print axioms QuantumImmanantPetz.resolvent_constant
#print axioms QuantumImmanantPetz.Audit.spec_gate_petz_data_processing
#print axioms QuantumImmanantPetz.Audit.spec_gate_petz_root_transfer
#print axioms QuantumImmanantPetz.Audit.spec_gate_overlap_permanent_monotone
#print axioms QuantumImmanantPetz.Audit.spec_gate_exact_repeated_permanent
#print axioms QuantumImmanantPetz.Audit.spec_gate_mixture_petz_at_equality
#print axioms QuantumImmanantPetz.Audit.spec_gate_classical_sqrt_recovery
#print axioms QuantumImmanantPetz.Audit.spec_gate_classical_sqrt_optimal
#print axioms QuantumImmanantPetz.Audit.spec_gate_fixed_graph_detection
#print axioms QuantumImmanantPetz.Audit.spec_gate_unrestricted_coverage
#print axioms QuantumImmanantPetz.Audit.spec_gate_symmetric_immanant_real
#print axioms QuantumImmanantPetz.Audit.spec_gate_immanant_increase_iff
#print axioms QuantumImmanantPetz.Audit.spec_gate_quantum_residual
#print axioms QuantumImmanantPetz.Audit.spec_gate_simultaneous_weighted
#print axioms QuantumImmanantPetz.Audit.spec_gate_balanced_port_probability
#print axioms QuantumImmanantPetz.Audit.spec_gate_triad_phase_criterion
#print axioms QuantumImmanantPetz.Audit.spec_gate_path_control
#print axioms QuantumImmanantPetz.Audit.spec_gate_simultaneous_eighth
#print axioms QuantumImmanantPetz.Audit.spec_gate_directed_immanant_real
#print axioms QuantumImmanantPetz.Audit.spec_gate_abelian_orbit_test
#print axioms QuantumImmanantPetz.Audit.spec_gate_normal_degree_test
#print axioms QuantumImmanantPetz.Audit.spec_gate_normal_character_formula
#print axioms QuantumImmanantPetz.Audit.spec_gate_four_state_obstruction
#print axioms QuantumImmanantPetz.Audit.spec_gate_three_state_obstruction
#print axioms QuantumImmanantPetz.Audit.spec_gate_two_state_obstruction
#print axioms QuantumImmanantPetz.Audit.spec_gate_three_mode_determinant
#print axioms QuantumImmanantPetz.Audit.spec_gate_canonical_bunching_recovery
#print axioms QuantumImmanantPetz.Audit.spec_gate_reciprocal_determinant_recovery
#print axioms QuantumImmanantPetz.Audit.spec_gate_finite_rotation_envelope
#print axioms QuantumImmanantPetz.Audit.spec_gate_dominated_reference_tail
#print axioms QuantumImmanantPetz.Audit.spec_gate_marked_triangle_bound
#print axioms QuantumImmanantPetz.Audit.spec_gate_ternary_character_antitone
#print axioms QuantumImmanantPetz.Audit.spec_gate_localization_remainder
#print axioms QuantumImmanantPetz.Audit.spec_gate_unique_minimal_normal
#print axioms QuantumImmanantPetz.Audit.spec_gate_exceptional_normal_characters
#print axioms QuantumImmanantPetz.Audit.spec_gate_simultaneous_capped
#print axioms QuantumImmanantPetz.Audit.spec_gate_faithful_two_obstruction
#print axioms QuantumImmanantPetz.Audit.spec_gate_faithful_three_obstruction
#print axioms QuantumImmanantPetz.Audit.spec_gate_faithful_many_obstruction
#print axioms QuantumImmanantPetz.Audit.spec_gate_ordered_gap_obstruction
#print axioms QuantumImmanantPetz.Audit.spec_gate_root_fidelity_data_processing
#print axioms QuantumImmanantPetz.Audit.spec_gate_root_fidelity_increase
#print axioms QuantumImmanantPetz.Audit.spec_gate_root_fidelity_corners
#print axioms QuantumImmanantPetz.Audit.spec_gate_classical_arrow_criterion
#print axioms QuantumImmanantPetz.Audit.spec_gate_quantum_arrow_criterion
#print axioms QuantumImmanantPetz.Audit.spec_gate_fidelity_edge_criterion
#print axioms QuantumImmanantPetz.Audit.spec_gate_trace_norm_formula
#print axioms QuantumImmanantPetz.Audit.spec_gate_binary_quarter
#print axioms QuantumImmanantPetz.Audit.spec_gate_phased_permanent_growth
#print axioms QuantumImmanantPetz.Audit.spec_gate_phased_bunching_recovery
#print axioms QuantumImmanantPetz.Audit.spec_gate_signed_gaussian_growth
#print axioms QuantumImmanantPetz.Audit.spec_gate_gaussian_equality_recovery
#print axioms QuantumImmanantPetz.Audit.spec_gate_permanent_cycle_criterion
#print axioms QuantumImmanantPetz.Audit.spec_gate_gaussian_cycle_criterion
#print axioms QuantumImmanantPetz.Audit.spec_gate_classical_rational_rows
#print axioms QuantumImmanantPetz.Audit.spec_gate_quantum_rational_rows
#print axioms QuantumImmanantPetz.Audit.spec_gate_fidelity_rational_rows
#print axioms QuantumImmanantPetz.Audit.spec_gate_decreasing_immanant_iff
#print axioms QuantumImmanantPetz.Audit.spec_gate_unrotated_mixture_rate
#print axioms QuantumImmanantPetz.Audit.spec_gate_weighted_observable_contraction
#print axioms QuantumImmanantPetz.Audit.spec_gate_rotated_mixture_rate
#print axioms QuantumImmanantPetz.Audit.spec_gate_complex_mellin_normalization
#print axioms QuantumImmanantPetz.Audit.spec_gate_averaged_mixture_rate
#print axioms QuantumImmanantPetz.Audit.spec_gate_rotation_probability
#print axioms QuantumImmanantPetz.Audit.spec_gate_all_moment_cycle_criterion
#print axioms QuantumImmanantPetz.Audit.spec_gate_repeated_moment_recovery
#print axioms QuantumImmanantPetz.Audit.spec_gate_inverse_moment_criterion
#print axioms QuantumImmanantPetz.Audit.spec_gate_inverse_moment_recovery
#print axioms QuantumImmanantPetz.Audit.spec_gate_elementary_normal_support
#print axioms QuantumImmanantPetz.Audit.spec_gate_exceptional_character_test
#print axioms QuantumImmanantPetz.Audit.spec_gate_three_column_cancellation
#print axioms QuantumImmanantPetz.Audit.spec_gate_two_sided_residual
#print axioms QuantumImmanantPetz.Audit.spec_gate_triple_fifth
#print axioms QuantumImmanantPetz.Audit.spec_gate_optical_sector_pair
#print axioms QuantumImmanantPetz.Audit.spec_gate_optical_sector_probability
#print axioms QuantumImmanantPetz.Audit.spec_gate_seven_photon_obstruction
#print axioms QuantumImmanantPetz.Audit.spec_gate_binary_word_necessity
#print axioms QuantumImmanantPetz.Audit.spec_gate_symmetric_group_classification
#print axioms QuantumImmanantPetz.Audit.spec_gate_involution_generators
#print axioms QuantumImmanantPetz.Audit.spec_gate_abelian_matching_necessity
#print axioms QuantumImmanantPetz.Audit.spec_gate_exponent_two_classification
#print axioms QuantumImmanantPetz.Audit.spec_gate_matching_factorization
#print axioms QuantumImmanantPetz.Audit.spec_gate_abelian_directed_classification
#print axioms QuantumImmanantPetz.Audit.spec_gate_abelian_two_group_classification
#print axioms QuantumImmanantPetz.Audit.spec_gate_abelian_prime_divisors
#print axioms QuantumImmanantPetz.Audit.spec_gate_alphabet_compression
#print axioms QuantumImmanantPetz.Audit.spec_gate_finite_alphabet_rows
#print axioms QuantumImmanantPetz.Audit.spec_gate_classical_arithmetic_test
#print axioms QuantumImmanantPetz.Audit.spec_gate_quantum_arithmetic_test
#print axioms QuantumImmanantPetz.Audit.spec_gate_fidelity_arithmetic_test
#print axioms QuantumImmanantPetz.Audit.spec_gate_character_arithmetic_test
#print axioms QuantumImmanantPetz.Audit.spec_gate_cube_polynomial_average
#print axioms QuantumImmanantPetz.Audit.spec_gate_power_tail_control
#print axioms QuantumImmanantPetz.Audit.spec_gate_five_letter_classification
#print axioms QuantumImmanantPetz.Audit.spec_gate_finite_census_certificates
#print axioms QuantumImmanantPetz.Audit.spec_gate_sample_sylvester
#print axioms QuantumImmanantPetz.Audit.spec_gate_sample_whitening
#print axioms QuantumImmanantPetz.Audit.spec_gate_sample_collision
#print axioms QuantumImmanantPetz.Audit.spec_gate_sample_flag
#print axioms QuantumImmanantPetz.Audit.spec_gate_sample_small_state
#print axioms QuantumImmanantPetz.Audit.spec_gate_sample_posterior
#print axioms QuantumImmanantPetz.Audit.spec_gate_sample_three_letters
#print axioms QuantumImmanantPetz.Audit.spec_gate_sample_coverage
#print axioms QuantumImmanantPetz.Audit.spec_gate_sample_four_letters
#print axioms QuantumImmanantPetz.Audit.spec_gate_sample_binomial
#print axioms QuantumImmanantPetz.Audit.spec_gate_sample_extensions
#print axioms QuantumImmanantPetz.Audit.spec_gate_sample_eight_letters
#print axioms QuantumImmanantPetz.Audit.spec_gate_sample_gaussian
#print axioms QuantumImmanantPetz.Audit.spec_gate_sample_reciprocal
#print axioms QuantumImmanantPetz.Audit.spec_gate_sample_mixed_optics
#print axioms QuantumImmanantPetz.Audit.spec_gate_sample_cut
#print axioms QuantumImmanantPetz.Audit.spec_gate_sample_prior
#print axioms QuantumImmanantPetz.Audit.spec_gate_sample_seven_port
#print axioms QuantumImmanantPetz.Audit.spec_gate_grid_series
#print axioms QuantumImmanantPetz.Audit.spec_gate_grid_path_coefficients
#print axioms QuantumImmanantPetz.Audit.spec_gate_grid_marked_grid
#print axioms QuantumImmanantPetz.Audit.spec_gate_grid_port_grid
#print axioms QuantumImmanantPetz.Audit.spec_gate_grid_fold_grid
#print axioms QuantumImmanantPetz.Audit.spec_gate_gaussian_normalization
#print axioms QuantumImmanantPetz.Audit.spec_gate_gaussian_transform_integral
#print axioms QuantumImmanantPetz.Audit.spec_gate_gaussian_inverse_integral
#print axioms QuantumImmanantPetz.Audit.spec_gate_gaussian_wick_integral
#print axioms QuantumImmanantPetz.Audit.spec_gate_prior_deficit_estimate
#print axioms QuantumImmanantPetz.Audit.spec_gate_prescribed_petz_constant
#print axioms QuantumImmanantPetz.Audit.spec_gate_root_fidelity_affinity
#print axioms QuantumImmanantPetz.Audit.spec_gate_negative_unphased_criterion
#print axioms QuantumImmanantPetz.Audit.spec_gate_mixed_photon_law
#print axioms QuantumImmanantPetz.Audit.spec_gate_mixed_photon_bounds
#print axioms QuantumImmanantPetz.Audit.spec_gate_entries_iff_common_recovery
#print axioms QuantumImmanantPetz.Audit.spec_gate_singleton_recovery
#print axioms QuantumImmanantPetz.Audit.spec_gate_classical_posterior_control
#print axioms QuantumImmanantPetz.Audit.spec_gate_complete_support_transitivity
#print axioms QuantumImmanantPetz.Audit.spec_gate_group_character_counts
#print axioms QuantumImmanantPetz.Audit.spec_gate_group_character_totals
#print axioms QuantumImmanantPetz.Audit.spec_gate_quantum_orbit_rows
#print axioms QuantumImmanantPetz.Audit.spec_gate_classical_orbit_rows
#print axioms QuantumImmanantPetz.Audit.spec_gate_fidelity_orbit_rows
#print axioms QuantumImmanantPetz.Audit.spec_gate_photon_factorial_moments
#print axioms QuantumImmanantPetz.Audit.spec_gate_photon_generating_function
#print axioms QuantumImmanantPetz.Audit.spec_gate_faithful_ordered_gap
#print axioms QuantumImmanantPetz.Audit.spec_gate_interior_spectral_radius
#print axioms QuantumImmanantPetz.Audit.spec_gate_one_point_recovery
#print axioms QuantumImmanantPetz.Audit.spec_gate_logarithmic_bound
#print axioms QuantumImmanantPetz.Audit.spec_gate_simultaneous_weighted_cap
#print axioms QuantumImmanantPetz.Audit.spec_gate_fidelity_preserving_readout
#print axioms QuantumImmanantPetz.Audit.spec_gate_readout_threshold
#print axioms QuantumImmanantPetz.Audit.spec_gate_pure_output_criterion
#print axioms QuantumImmanantPetz.Audit.spec_gate_nonnegative_output_growth
#print axioms QuantumImmanantPetz.Audit.spec_gate_seven_state_channel
#print axioms QuantumImmanantPetz.Audit.spec_gate_intensity_transform_criterion
#print axioms QuantumImmanantPetz.Audit.spec_gate_intensity_moment_criterion
#print axioms QuantumImmanantPetz.Audit.spec_gate_intensity_inverse_criterion
#print axioms QuantumImmanantPetz.Audit.spec_gate_resolvent_constant
#print axioms QuantumImmanantPetz.Audit.verified_bundle
