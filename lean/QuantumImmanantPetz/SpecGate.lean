module

public import QuantumImmanantPetz.OpticalChannel
public import QuantumImmanantPetz.PointRecovery
public import QuantumImmanantPetz.Companion
public import QuantumImmanantPetz.BipartitePhases
public import QuantumImmanantPetz.TripleRecovery
public import QuantumImmanantPetz.PrimeBound
public import QuantumImmanantPetz.OrbitRows
public import QuantumImmanantPetz.FiveLetters
public import QuantumImmanantPetz.LabelledCensus
public import QuantumImmanantPetz.ControlsRecovery
public import QuantumImmanantPetz.ControlsActions
public import QuantumImmanantPetz.ControlsOptics
public import QuantumImmanantPetz.ControlsEstimates
public import QuantumImmanantPetz.ControlGrids
public import QuantumImmanantPetz.PrescribedChannels
public import QuantumImmanantPetz.MixedBound
public import QuantumImmanantPetz.IntensityCriteria
public import QuantumImmanantPetz.FaithfulGap
public import QuantumImmanantPetz.FidelityWords
public import QuantumImmanantPetz.Normalization

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz.SpecGate

open Finset Equiv
open scoped Classical Matrix ComplexOrder

def petz_data_processing : Prop :=
  ∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (A B : Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ),
    A.PosSemidef → B.PosSemidef → TP V → a ∈ Set.Ioo (0:ℝ) 1 →
    qOverlap a A B ≤ qOverlap a (push V A) (push V B)

def petz_root_transfer : Prop :=
  ∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (A B : Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ),
    A.PosSemidef → B.PosSemidef → TP V → a ∈ Set.Ioo (0:ℝ) 1 →
    qOverlap a A B = qOverlap a (push V A) (push V B) →
    root (push V A) * root (push V B) = push V (root A * root B)

def overlap_permanent_monotone : Prop :=
  ∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ), a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, (ρ i).PosSemidef) → TP V →
    (quantumArray a ρ).permanent ≤ (quantumArray a (outputs V ρ)).permanent

def exact_repeated_permanent : Prop :=
  ∀ (I X Y E : Type) [Fintype I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] (J : Type) [Fintype J] [DecidableEq J]
    (s : J → I) (_x : X) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ),
    Function.Surjective s → a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → TP V →
    (((quantumArray a ρ).submatrix s s).permanent =
      ((quantumArray a (outputs V ρ)).submatrix s s).permanent ↔
    ∃ R : E ⊕ Y → Matrix X Y ℂ, TP R ∧ ∀ i, push R (push V (ρ i)) = ρ i)

def mixture_petz_at_equality : Prop :=
  ∀ (I X Y E : Type) [Fintype I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (p : I → ℝ) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 → (∀ i, (ρ i).PosSemidef) → (∀ i, 0 < p i) → TP V →
    quantumArray a ρ = quantumArray a (outputs V ρ) →
    ∀ i, petz V (mix p ρ) (push V (ρ i)) = ρ i

def classical_sqrt_recovery : Prop :=
  ∀ (I X Y : Type) [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] [Nonempty I]
    (P : Matrix I X ℝ) (T : Matrix X Y ℝ) (a : ℝ), 0 < a → a < 1 → Stoch P → Stoch T →
    ∃ R : Matrix Y X ℝ, Stoch R ∧ ∀ i, distance (P i) ((P*T*R) i) ≤
    2 * Real.sqrt ((Fintype.card I - 1 : ℕ) : ℝ) / Real.sqrt (min a (1-a)) *
      Real.sqrt ((overlaps a (P*T)).permanent - (overlaps a P).permanent)

def classical_sqrt_optimal : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (i j : I) (a g C : ℝ),
    i ≠ j → 0 < a → a < 1 → 1/2 < g → 0 ≤ C →
    ∃ (P : Matrix I (Fin 2) ℝ) (T : Matrix (Fin 2) Unit ℝ),
      Stoch P ∧ (∀ k x, 0 < P k x) ∧ Stoch T ∧
      ∀ R : Matrix Unit (Fin 2) ℝ, Stoch R → ∃ k,
        C * ((overlaps a (P*T)).permanent - (overlaps a P).permanent)^g <
          distance (P k) ((P*T*R) k)

def fixed_graph_detection : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (G : I → I → Prop)
    (S : Finset I) (a : ℝ), a ∈ Set.Ioo (0:ℝ) 1 → (∀ i j, G i j → G j i) →
    (detects a H G S ↔ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → covered H G i j)

def unrestricted_coverage : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)),
    (∀ i j : I, i ≠ j → covered H (fun _ _ => False) i j) ↔ H = ⊤

def symmetric_immanant_real : Prop :=
  ∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (A : Matrix I I ℝ),
    (∀ i j, A i j = A j i) → (statistic (character U) A).im = 0

def immanant_increase_iff : Prop :=
  ∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (a : ℝ), a ∈ Set.Ioo (0:ℝ) 1 →
    irreducible U → (increasing a U ↔ ∀ g : H, U g = 1)

def quantum_residual : Prop :=
  ∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (A B : Matrix X X ℂ) (V : E → Matrix Y X ℂ) (U : Matrix Y Y ℂ) (a : ℝ),
    A.PosSemidef → B.PosSemidef → A.trace = 1 → B.trace = 1 → TP V → contractive U → a ∈ Set.Ioo (0:ℝ) 1 →
    |(residue V A B * U).trace.re| ≤ transferConst a * Real.sqrt (gain a V A B)

def simultaneous_weighted : Prop :=
  ∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (_j : I × Y) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ) (p : I → ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, 0 < p i) → TP V →
    ∃ R : DecoderSpace I Y E → Matrix X Y ℂ, TP R ∧
      ∑ i, p i * traceSize (push R (push V (ρ i)) - ρ i)^2 ≤
      4 * transferConst a * ∑ i, ∑ k ∈ univ.erase i, Real.sqrt (p i * p k) *
        Real.sqrt (min (gain a V (ρ i) (ρ k)) (gain a V (ρ k) (ρ i)))

def balanced_port_probability : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (u : I → ℂ) (M : Matrix I I ℂ),
    (∀ i, Complex.normSq (u i) = 1 / Fintype.card I) →
    port u M = M.permanent / (Fintype.card I : ℂ)^Fintype.card I

def triad_phase_criterion : Prop :=
  ∀ (u v w : ℂ), Complex.normSq u = 1 → Complex.normSq v = 1 → Complex.normSq w = 1 →
    ((∀ x y z X Y Z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x ≤ X → y ≤ Y → z ≤ Z →
      X ≤ 1/8 → Y ≤ 1/8 → Z ≤ 1/8 →
      (phased u v w x y z).permanent.re ≤ (phased u v w X Y Z).permanent.re) ↔
    0 ≤ (u*v*w).re)

def path_control : Prop :=
  (pathTest (1/1024)).det - (pathTest 0).det = 15/524288 ∧
    (pathTest (1/1024)).det⁻¹ < (pathTest 0).det⁻¹ ∧
    (triple (1/8:ℝ) (1/8) (1/8) (1/8) (-1/1024) (-1/1024)).permanent <
      (triple (1/8:ℝ) (1/8) (1/8) (1/8) 0 0).permanent

def simultaneous_eighth : Prop :=
  ∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (_j : I × Y) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → a ∈ Set.Ioo (0:ℝ) 1 → TP V →
    ∃ R : DecoderSpace I Y E → Matrix X Y ℂ, TP R ∧ ∀ i,
      traceSize (push R (push V (ρ i)) - ρ i) ≤
      2 * Real.sqrt (2 * transferConst a) * ((Fintype.card I).choose 2 : ℝ) ^ (3/8:ℝ) *
        ((quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent) ^ (1/8:ℝ)

def directed_immanant_real : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (a : ℝ) (c : H → ℂ),
    a ∈ Set.Ioo (0:ℝ) 1 → a ≠ 1/2 →
    ((∀ (X : Type) [Fintype X] [DecidableEq X] (ρ : I → Matrix X X ℂ),
      (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → (statistic c (quantumArray a ρ)).im = 0) ↔ ∀ g, (c g).im = 0)

def abelian_orbit_test : Prop :=
  ∀ (I O : Type) [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (H : Subgroup (Perm I)) (l : I → O) (c : H → ℂ), (∀ g h : H, g*h = h*g) →
    (∀ i j, l i = l j ↔ ∃ g : H, g.val i = j) → (∀ k, (fiber l k).card ≤ 3) →
    (midAntitone c ↔ ∀ x y : O → ℝ, (∀ k, x k = 0 ∨ x k = 1) → (∀ k, y k = 0 ∨ y k = 1) →
      (∀ k, x k ≤ y k) → orbitPoly l (fun g => (c g).re) y ≤ orbitPoly l (fun g => (c g).re) x)

def normal_degree_test : Prop :=
  ∀ (G D : Type) [Group G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]
    (U : G →* unitary (Matrix D D ℂ)), irreducible U → (¬∀ g, U g = 1) →
    ((∀ g, g ≠ 1 → charReal U g ≤ 0) ↔
    ∃ N : Subgroup G, N.Normal ∧ (∃ g ∈ N, U g ≠ 1) ∧ (Fintype.card G : ℝ) * ((Fintype.card N : ℝ)-1) =
      (Fintype.card N : ℝ) * (realMultiplicity U * (Fintype.card D : ℝ)^2))

def normal_character_formula : Prop :=
  ∀ (G D : Type) [Group G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]
    (U : G →* unitary (Matrix D D ℂ)), irreducible U → ∀ N : Subgroup G, N.Normal →
    (∃ g ∈ N, U g ≠ 1) → (Fintype.card G : ℝ) * ((Fintype.card N : ℝ)-1) =
      (Fintype.card N : ℝ) * (realMultiplicity U * (Fintype.card D : ℝ)^2) → ∀ g,
    charReal U g = if g = 1 then 1 else if g ∈ N then -1 / ((Fintype.card N : ℝ)-1) else 0

def four_state_obstruction : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (a g C : ℝ), 4 ≤ Fintype.card I → a ∈ Set.Ioo (0:ℝ) 1 →
    1/8 < g → 0 ≤ C →
    ∃ (ρ : I → Matrix (Fin 4) (Fin 4) ℂ) (V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ),
      (∀ i, (ρ i).PosSemidef) ∧ (∀ i, (ρ i).trace = 1) ∧ TP V ∧
      ∀ (F : Type) [Fintype F] (R : F → Matrix (Fin 4) (Fin 3) ℂ), TP R → ∃ i,
        C * ((quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent)^g <
          traceSize (push R (push V (ρ i)) - ρ i)

def three_state_obstruction : Prop :=
  ∀ (a g C : ℝ), a ∈ Set.Ioo (0:ℝ) 1 →
    1/5 < g → 0 ≤ C →
    ∃ (ρ : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ),
      (∀ i, (ρ i).PosSemidef) ∧ (∀ i, (ρ i).trace = 1) ∧ TP V ∧
      ∀ (F : Type) [Fintype F] (R : F → Matrix (Fin 4) (Fin 3) ℂ), TP R → ∃ i,
        C * ((quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent)^g <
          traceSize (push R (push V (ρ i)) - ρ i)

def two_state_obstruction : Prop :=
  ∀ (a g C : ℝ), a ∈ Set.Ioo (0:ℝ) 1 →
    1/4 < g → 0 ≤ C →
    ∃ (ρ : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) (V : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ),
      (∀ i, (ρ i).PosSemidef) ∧ (∀ i, (ρ i).trace = 1) ∧ TP V ∧
      ∀ (F : Type) [Fintype F] (R : F → Matrix (Fin 4) (Fin 3) ℂ), TP R → ∃ i,
        C * ((quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent)^g <
          traceSize (push R (push V (ρ i)) - ρ i)

def three_mode_determinant : Prop :=
  ∀ (u v w : ℂ), Complex.normSq u = 1 → Complex.normSq v = 1 → Complex.normSq w = 1 →
    ((∀ a b c x y z X Y Z : ℝ, 0 < a → 0 < b → 0 < c → 0 ≤ x → 0 ≤ y → 0 ≤ z →
      x ≤ X → y ≤ Y → z ≤ Z →
      0 < (triadTest u v w a b c x y z).det.re →
      0 < (triadTest u v w a b c X Y Z).det.re →
      (triadTest u v w a b c x y z).det.re⁻¹ ≤ (triadTest u v w a b c X Y Z).det.re⁻¹) ↔
    0 ≤ (u*v*w).re)

def canonical_bunching_recovery : Prop :=
  ∀ (I X Y E : Type) [Fintype I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (s : J → I) (_x : X) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (u : J → ℂ),
    Function.Surjective s → (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → 
    (∀ j, Complex.normSq (u j) = 1 / Fintype.card J) → TP V →
    (port u (opticalGram ρ s)).re ≤ (port u (opticalGram (outputs V ρ) s)).re ∧
    ((port u (opticalGram ρ s)).re = (port u (opticalGram (outputs V ρ) s)).re ↔
      ∃ R : E ⊕ Y → Matrix X Y ℂ, TP R ∧ ∀ i, push R (push V (ρ i)) = ρ i)

def reciprocal_determinant_recovery : Prop :=
  ∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ) (z v : I → ℝ),
    (∀ i, (ρ i).PosSemidef) → a ∈ Set.Ioo (0:ℝ) 1 → (∀ i, 0 < z i) → TP V →
    inside (Matrix.diagonal z * quantumArray a (outputs V ρ)) v →
    ((1 - Matrix.diagonal z * quantumArray a ρ).det⁻¹ =
      (1 - Matrix.diagonal z * quantumArray a (outputs V ρ)).det⁻¹ ↔
      ∃ R : E ⊕ Y → Matrix X Y ℂ, TP R ∧ ∀ i, push R (push V (ρ i)) = ρ i)

def finite_rotation_envelope : Prop :=
  ∀ (s : ℝ) (n : ℕ),
    let r := ∏ k ∈ range (n+1), rotationTerm s k
    0 < r ∧ r ≤ 1/(1+4*s^2) ∧ (r = 1 ↔ s = 0)

def dominated_reference_tail : Prop :=
  ∀ (X : Type) [Fintype X] (p s : X → ℝ) (v w : ℝ), Law p →
    (∀ i, 0 ≤ s i) → 0 < v → 0 < w → (∀ i, w*p i ≤ s i) →
    v^2 * (∑ i, s i * (p i/(p i+v*s i))^2) ≤ ∑ i, p i^2 / s i ∧
    ∑ i, p i^2/s i ≤ 1/w

def marked_triangle_bound : Prop :=
  ∀ a b c d e f A B C D E F : ℝ,
    0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e → 0 ≤ f →
    a ≤ A → b ≤ B → c ≤ C → d ≤ D → e ≤ E → f ≤ F →
    A*B ≤ 1 → C*D ≤ 1 → E*F ≤ 1 →
    let δ := (triple A B C D E F).permanent - (triple a b c d e f).permanent
    (A-a)*(B-b)*max (A*B) (E*F)*max (A*B) (C*D) ≤ δ^2

def ternary_character_antitone : Prop :=
  ∀ x y z X Y Z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x ≤ X → y ≤ Y → z ≤ Z →
    X ≤ 1 → Y ≤ 1 → Z ≤ 1 →
    foldSum X Y Z ≤ foldSum x y z

def localization_remainder : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 →
    let H := cutH
    let L := cutL t
    let G := cutG t
    0 < H.det ∧ 0 < L.det ∧
    L - t • H = Matrix.diagonal ![1,-2*t] ∧ H * L ≠ L * H ∧
    G 0 0 - ((L 0 0)^2 + 2*L 0 0 * H 0 0) = t^2 + 2*t ∧
    G ≠ L * L ∧ t * (L 0 0 + H 0 0)^2 ≤ 9 * G 0 0

def unique_minimal_normal : Prop :=
  ∀ (G D : Type) [Group G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]
    (U : G →* unitary (Matrix D D ℂ)), irreducible U → (¬∀ g, U g = 1) → (∀ g, g ≠ 1 → charReal U g ≤ 0) →
    ∃ N : Subgroup G, N.Normal ∧ (∃ g ∈ N, g ≠ 1) ∧
      (∀ g, g ∈ N ↔ charReal U g ≠ 0) ∧
      ∀ K : Subgroup G, K.Normal → (∃ k ∈ K, k ≠ 1) → N ≤ K

def exceptional_normal_characters : Prop :=
  ∀ (G D : Type) [Group G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]
    (U : G →* unitary (Matrix D D ℂ)), irreducible U → ∀ N : Subgroup G, N.Normal →
    (∃ g ∈ N, U g ≠ 1) → (Fintype.card G : ℝ) * ((Fintype.card N : ℝ)-1) =
      (Fintype.card N : ℝ) * (realMultiplicity U * (Fintype.card D : ℝ)^2) →
    ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (V : G →* unitary (Matrix J J ℂ)),
    irreducible V → ((∃ g ∈ N, V g ≠ 1) ↔
      (∀ g, character V g = character U g) ∨ (∀ g, character V g = star (character U g)))

def simultaneous_capped : Prop :=
  ∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (_j : I × Y) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a b : ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → a ∈ Set.Ioo (0:ℝ) 1 → TP V →
    0 ≤ b → (∀ i k, i ≠ k → gain a V (ρ i) (ρ k) ≤ b) →
    let n := ((Fintype.card I).choose 2 : ℝ)
    let D := (quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent
    let K := 2 * Real.sqrt (2 * transferConst a)
    ∃ R : DecoderSpace I Y E → Matrix X Y ℂ, TP R ∧ ∀ i,
      traceSize (push R (push V (ρ i)) - ρ i) ≤ min 2 (min (K * Real.sqrt n * b ^ (1/4:ℝ)) (K * n ^ (3/8:ℝ) * D ^ (1/8:ℝ)))

def faithful_two_obstruction : Prop :=
  ∀ (a g C : ℝ), a ∈ Set.Ioo (0:ℝ) 1 →
    1/4 < g → 0 ≤ C →
    faithfulFamily (Fin 2) a g C

def faithful_three_obstruction : Prop :=
  ∀ (a g C : ℝ), a ∈ Set.Ioo (0:ℝ) 1 →
    1/5 < g → 0 ≤ C →
    faithfulFamily (Fin 3) a g C

def faithful_many_obstruction : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (a g C : ℝ), 4 ≤ Fintype.card I → a ∈ Set.Ioo (0:ℝ) 1 →
    1/8 < g → 0 ≤ C →
    faithfulFamily I a g C

def ordered_gap_obstruction : Prop :=
  ∀ a g C : ℝ, a ∈ Set.Ioo (0:ℝ) 1 → 1/4 < g → 0 ≤ C →
    ∃ (η : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) (b : ℝ),
      (∀ i, (η i).PosSemidef) ∧ (∀ i, (η i).trace = 1) ∧ TP forgetFlag ∧ 0 < b ∧
      (∀ i j, gain a forgetFlag (η i) (η j) ≤ b) ∧
      ∀ (F : Type) [Fintype F] (R : F → Matrix (Fin 4) (Fin 3) ℂ), TP R → ∃ i,
        C * b^g < traceSize (push R (push forgetFlag (η i)) - η i)

def root_fidelity_data_processing : Prop :=
  ∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (A B : Matrix X X ℂ) (V : E → Matrix Y X ℂ),
    A.PosSemidef → B.PosSemidef → TP V → fidelity A B ≤ fidelity (push V A) (push V B)

def root_fidelity_increase : Prop :=
  ∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)),
    irreducible U → (fidelityIncreasing U ↔ ∀ g : H, U g = 1)

def root_fidelity_corners : Prop :=
  ∀ (I O : Type) [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (H : Subgroup (Perm I)) (l : I → O) (c : H → ℂ), (∀ g h : H, g*h = h*g) →
    (∀ i j, l i = l j ↔ ∃ g : H, g.val i = j) → (∀ k, (fiber l k).card ≤ 3) →
    (fidelityAntitone c ↔ ∀ x y : O → ℝ, (∀ k, x k = 0 ∨ x k = 1) → (∀ k, y k = 0 ∨ y k = 1) →
      (∀ k, x k ≤ y k) → orbitPoly l (fun g => (c g).re) y ≤ orbitPoly l (fun g => (c g).re) x)

def classical_arrow_criterion : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    (classicalDecreasing a c ↔ ∀ (X : Type) [Fintype X] (P : Matrix I X ℝ), 
    Stoch P → localSigns a c (overlaps a P))

def quantum_arrow_criterion : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    (quantumDecreasing a c ↔
    ∀ (X : Type) [Fintype X] [DecidableEq X] (ρ : I → Matrix X X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → localSigns a c (quantumArray a ρ))

def fidelity_edge_criterion : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ),
    (fidelityDecreasing c ↔
    ∀ (X : Type) [Fintype X] [DecidableEq X] (ρ : I → Matrix X X ℂ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → localSigns (1/2) c (fidelityArray ρ))

def trace_norm_formula : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (Z : Matrix X X ℂ),
    traceSize Z = (root (Zᴴ*Z)).trace.re

def binary_quarter : Prop :=
  ∀ (X Y E : Type) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (ρ : Fin 2 → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → a ∈ Set.Ioo (0:ℝ) 1 → TP V →
    ∃ R : BinarySpace X Y E → Matrix X Y ℂ, TP R ∧ ∀ i,
      traceSize (push R (push V (ρ i)) - ρ i) ≤
      (10*transferConst a+2*Real.sqrt (2*transferConst a)) *
        ((quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent) ^ (1/4:ℝ)

def phased_permanent_growth : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (A B : Matrix I I ℝ),
    u.IsHermitian → phaseCondition 1 u → A.IsSymm → B.IsSymm →
    (∀ i j, 0 ≤ A i j) → (∀ i j, A i j ≤ B i j) →
    (covariance u A).permanent.re ≤ (covariance u B).permanent.re ∧
    ∀ i j, i ≠ j → u i j ≠ 0 → A i j < B i j → (covariance u A).permanent.re < (covariance u B).permanent.re

def phased_bunching_recovery : Prop :=
  ∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] (_x : X)
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (u : Matrix I I ℂ),
    (∀ i, (ρ i).PosSemidef) → TP V → u.IsHermitian → phaseCondition 1 u →
    let A := quantumArray (1/2) ρ
    let B := quantumArray (1/2) (outputs V ρ)
    (∀ i j, u i j = 0 → A i j = B i j) →
    (covariance u A).permanent.re ≤ (covariance u B).permanent.re ∧
    ((covariance u A).permanent.re = (covariance u B).permanent.re ↔
    ∃ R : E ⊕ Y → Matrix X Y ℂ, TP R ∧ ∀ i, push R (push V (ρ i)) = ρ i)

def signed_gaussian_growth : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (A B : Matrix I I ℝ) (b : ℝ) (z : I → ℝ),
    (∀ i, 0 < z i) → b ≠ 0 → u.IsHermitian → phaseCondition b u → A.IsSymm → B.IsSymm →
    (∀ i j, 0 ≤ A i j) → (∀ i j, A i j ≤ B i j) →
    (gaussianTest b z u A).PosDef → (gaussianTest b z u B).PosDef →
    (gaussianTest b z u A).det.re⁻¹ ≤ (gaussianTest b z u B).det.re⁻¹ ∧
    ∀ i j, i ≠ j → u i j ≠ 0 → A i j < B i j → (gaussianTest b z u A).det.re⁻¹ < (gaussianTest b z u B).det.re⁻¹

def gaussian_equality_recovery : Prop :=
  ∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] (_x : X)
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (u : Matrix I I ℂ) (b : ℝ) (z : I → ℝ),
    (∀ i, (ρ i).PosSemidef) → TP V → u.IsHermitian → b ≠ 0 → phaseCondition b u →
    (∀ i, 0 < z i) →
    let A := quantumArray (1/2) ρ
    let B := quantumArray (1/2) (outputs V ρ)
    (∀ i j, u i j = 0 → A i j = B i j) →
    (gaussianTest b z u A).PosDef → (gaussianTest b z u B).PosDef →
    (gaussianTest b z u A).det.re⁻¹ ≤ (gaussianTest b z u B).det.re⁻¹ ∧
    ((gaussianTest b z u A).det.re⁻¹ = (gaussianTest b z u B).det.re⁻¹ ↔
    ∃ R : E ⊕ Y → Matrix X Y ℂ, TP R ∧ ∀ i, push R (push V (ρ i)) = ρ i)

def permanent_cycle_criterion : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ),
    u.IsHermitian → (universalBunch u ↔ phaseCondition 1 u)

def gaussian_cycle_criterion : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (b : ℝ),
    u.IsHermitian → (b = 1 ∨ b = -1) → (universalGaussian b u ↔ phaseCondition b u)

def classical_rational_rows : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    (classicalDecreasing a c ↔
    ∀ (X : Type) [Fintype X] (Z : I → X → ℚ), (∀ i, 1/2 < rowMass (realFactor Z i)) →
    localSigns a c (overlaps a (fromRowsReal (realFactor Z))))

def quantum_rational_rows : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    (quantumDecreasing a c ↔
    ∀ (X : Type) [Fintype X] [DecidableEq X] (Z : I → X → X → ℚ × ℚ),
    (∀ i, 1/2 < hs (rationalFactor Z i)) →
    localSigns a c (quantumArray a (fun i => rowState (rationalFactor Z i))))

def fidelity_rational_rows : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ),
    (fidelityDecreasing c ↔
    ∀ (X : Type) [Fintype X] [DecidableEq X] (Z : I → X → X → ℚ × ℚ),
    (∀ i, 1/2 < hs (rationalFactor Z i)) →
    localSigns (1/2) c (fidelityArray (fun i => rowState (rationalFactor Z i))))

def decreasing_immanant_iff : Prop :=
  ∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    (H : Subgroup (Perm I)) (U : H →* unitary (Matrix D D ℂ)) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    (characterDecrease a U ↔ (a ≠ 1/2 → ∀ g, (character U g).im = 0) ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] (Z : I → X → X → ℚ × ℚ),
    (∀ i, 1/2 < hs (rationalFactor Z i)) →
    localSigns a (fun g => (character U g).re)
        (quantumArray a (fun i => rowState (rationalFactor Z i))))

def unrotated_mixture_rate : Prop :=
  ∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (x₀ : X) (_j : I × Y) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (p : I → ℝ) (a : ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → TP V → a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, 0 < p i) → (∑ i, p i) = 1 →
    let D := (quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent
    let K := Real.sqrt (6 * Real.sqrt (2 * transferConst a) * ((Fintype.card I).choose 2 : ℝ) ^ (3/8:ℝ))
    let R := complete x₀ (petzStack V (mix p ρ))
    TP R ∧ ∀ i, push R (push V (ρ i)) = petz V (mix p ρ) (push V (ρ i)) ∧
      p i * traceSize (push R (push V (ρ i)) - ρ i) ≤ K * D ^ (1/16:ℝ) ∧
      p i * traceSize (push R (push V (ρ i)) - ρ i) ≤ max 2 K * D ^ (1/24:ℝ)

def weighted_observable_contraction : Prop :=
  ∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (A : Matrix X X ℂ) (V : E → Matrix Y X ℂ) (U : Matrix Y Y ℂ),
    TP V → A.PosSemidef → balance A (pull V U) ≤ balance (push V A) U

def rotated_mixture_rate : Prop :=
  ∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (x₀ : X) (_j : I × Y) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (p : I → ℝ) (a t : ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → TP V → a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, 0 < p i) → (∑ i, p i) = 1 →
    let D := (quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent
    let K := Real.sqrt (6 * Real.sqrt (2 * transferConst a) * ((Fintype.card I).choose 2 : ℝ) ^ (3/8:ℝ))
    let R := rotatedChannel x₀ V (mix p ρ) t
    TP R ∧ ∀ i,
      p i * traceSize (push R (push V (ρ i)) - ρ i) ≤
        2 * Real.cosh (Real.pi*t) * (K * D ^ (1/16:ℝ)) ∧
      p i * traceSize (push R (push V (ρ i)) - ρ i) ≤
        2 * Real.cosh (Real.pi*t) * (max 1 K * D ^ (1/24:ℝ))

def complex_mellin_normalization : Prop :=
  ∀ t : ℝ, 0 < rotationCoeff t ∧
    (∫ v : ℝ in Set.Ioi 0, phaseFactor t v * (layer (1/2) 1 1 v : ℂ)) = (rotationCoeff t : ℂ)

def averaged_mixture_rate : Prop :=
  ∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (x₀ : X) (_j : I × Y) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (p : I → ℝ) (a : ℝ) (i : I),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → TP V → a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, 0 < p i) → (∑ i, p i) = 1 →
    let D := (quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent
    let K := Real.sqrt (6 * Real.sqrt (2 * transferConst a) * ((Fintype.card I).choose 2 : ℝ) ^ (3/8:ℝ))
    let R := rotatedChannel x₀ V (mix p ρ)
    let A := rotationAverage (fun t => push (R t) (push V (ρ i)))
    p i * traceSize (A - ρ i) ≤ Real.pi * (max 1 K * D ^ (1/24:ℝ))

def rotation_probability : Prop :=
  (∀ t, 0 < rotationDensity t) ∧ (∫ t : ℝ, rotationDensity t) = 1 ∧
    (∫ t : ℝ, rotationDensity t * Real.cosh (Real.pi*t)) = Real.pi / 2

def all_moment_cycle_criterion : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ),
    u.IsHermitian → (universalMoments u ↔ phaseCondition 1 u)

def repeated_moment_recovery : Prop :=
  ∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] (_x : X)
    (J : Type) [Fintype J] [DecidableEq J] (f : J → I)
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (u : Matrix I I ℂ),
    (∀ i, (ρ i).PosSemidef) → TP V → u.IsHermitian → phaseCondition 1 u →
    let A := quantumArray (1/2) ρ
    let B := quantumArray (1/2) (outputs V ρ)
    Function.Surjective f → (∀ i j, u i j = 0 → A i j = B i j) →
    repeatedMoment u f A ≤ repeatedMoment u f B ∧
    (repeatedMoment u f A = repeatedMoment u f B ↔
    ∃ R : E ⊕ Y → Matrix X Y ℂ, TP R ∧ ∀ i, push R (push V (ρ i)) = ρ i)

def inverse_moment_criterion : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (s : I → ℝ),
    u.IsHermitian → (∀ i, s i ∈ Set.Ioo (0:ℝ) 1) → (universalInverse s u ↔ phaseCondition (-1) u)

def inverse_moment_recovery : Prop :=
  ∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] (_x : X)
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (u : Matrix I I ℂ) (s : I → ℝ),
    (∀ i, (ρ i).PosSemidef) → TP V → u.IsHermitian → phaseCondition (-1) u → (∀ i, 0 < s i) →
    let A := quantumArray (1/2) ρ
    let B := quantumArray (1/2) (outputs V ρ)
    (covariance u A).PosSemidef → (covariance u B).PosSemidef →
    (∀ i j, u i j = 0 → A i j = B i j) →
    inverseMoment s u A ≠ ⊤ →
    inverseMoment s u A ≤ inverseMoment s u B ∧
    (inverseMoment s u A = inverseMoment s u B ↔
    ∃ R : E ⊕ Y → Matrix X Y ℂ, TP R ∧ ∀ i, push R (push V (ρ i)) = ρ i)

def elementary_normal_support : Prop :=
  ∀ (G D : Type) [Group G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]
    (U : G →* unitary (Matrix D D ℂ)), irreducible U → (¬∀ g, U g = 1) → (∀ g, g ≠ 1 → charReal U g ≤ 0) →
    ∃ (N : Subgroup G) (p : ℕ), N.Normal ∧ p.Prime ∧ (∃ g ∈ N, g ≠ 1) ∧
      (∀ g, g ∈ N ↔ charReal U g ≠ 0) ∧
      (∀ x : N, x^p = 1) ∧ (∀ x y : N, x*y = y*x) ∧
      ∀ K : Subgroup G, K.Normal → (∃ k ∈ K, k ≠ 1) → N ≤ K

def exceptional_character_test : Prop :=
  ∀ (G D : Type) [Group G] [Fintype G] [Fintype D] [DecidableEq D] [Nonempty D]
    (U : G →* unitary (Matrix D D ℂ)), irreducible U → (¬∀ g, U g = 1) →
    ((∀ g, g ≠ 1 → charReal U g ≤ 0) ↔
    ∃ N : Subgroup G, N.Normal ∧ (∃ g ∈ N, g ≠ 1) ∧
    exceptionalOnly U N)

def three_column_cancellation : Prop :=
  ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (A B C : Matrix X X ℂ), A.PosSemidef → B.PosSemidef → C.PosSemidef →
    B.trace.re = 1 → C.trace.re = 1 →
    ∀ t : ℝ, 0 ≤ t → (root A * root B).trace.re ≤ t^5 →
    (root A * root C).trace.re ≤ t^5 →
    ∀ T U V : Matrix X Y ℂ, shortMap T → shortMap U → shortMap V →
    nuclear (A*T) ≤ nuclear (A*T+B*U+C*V) + 6*t^2

def two_sided_residual : Prop :=
  ∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (A B : Matrix X X ℂ) (V : E → Matrix Y X ℂ) (U : Matrix Y Y ℂ) (a : ℝ),
    A.PosSemidef → B.PosSemidef → TP V → a ∈ Set.Ioo (0:ℝ) 1 →
    (residue V A B * U).trace.re^4 ≤ transferConst a^4 * (gain a V A B * gain a V B A) *
      (charge (push V A) U * charge (push V B) Uᴴ)

def triple_fifth : Prop :=
  ∀ (X Y E : Type) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (ρ : Fin 3 → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → a ∈ Set.Ioo (0:ℝ) 1 → TP V →
    ∃ R : E ⊕ Y → Matrix X Y ℂ, TP R ∧ ∀ i,
      traceSize (push R (push V (ρ i)) - ρ i) ≤
      4*(2*tripleB (transferConst a))^(8/5:ℝ) *
        ((quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent) ^ (1/5:ℝ)

def optical_sector_pair : Prop :=
  ∀ (I D X : Type) [Fintype X] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)),
    irreducible U → ∀ u v : I → X → ℂ,
    wordPair (sector U (word u)) (sector U (word v)) =
      sectorFactor H D * ∑ g, character U g * term (innerArray u v) g.val

def optical_sector_probability : Prop :=
  ∀ (I D X : Type) [Fintype X] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)),
    irreducible U → ∀ v : I → X → ℂ, (∀ i, ∑ x, Complex.normSq (v i x) = 1) →
    (((∑ w, Complex.normSq (sector U (word v) w) : ℝ):ℂ) =
      sectorFactor H D * ∑ g, character U g * term (innerArray v v) g.val) ∧
    ∑ w, Complex.normSq (sector U (word v) w) ≤ 1

def seven_photon_obstruction : Prop :=
  ∀ z : ℂ, IsPrimitiveRoot z 5 →
    let v := sevenVector z
    let A := innerArray v v
    let B := innerArray (doubleVector v) (doubleVector v)
    A.permanent = 45 ∧ B.permanent = 6185/128 ∧
    ∀ u : Fin 7 → ℂ, (∀ i, Complex.normSq (u i) = 1/7) →
      port u B - port u A = (425:ℂ)/(128*7^7)

def binary_word_necessity : Prop :=
  ∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (a : ℝ),
    irreducible U → a ∈ Set.Ioo (0:ℝ) 1 → classicalDecreasing a (charReal U) →
    ∃ v : I → I, seen U v ∧ (letters v).card ≤ 2

def symmetric_group_classification : Prop :=
  ∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]
    (U : (⊤ : Subgroup (Perm I)) →* unitary (Matrix D D ℂ)) (a : ℝ),
    irreducible U → a ∈ Set.Ioo (0:ℝ) 1 → 
    (characterDecrease a U ↔ smallTable U) ∧
    (classicalDecreasing a (charReal U) ↔ smallTable U) ∧
    (fidelityDecreasing (charReal U) ↔ smallTable U)

def involution_generators : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (g : H),
    g*g = 1 → g ∈ Subgroup.closure {k : H | basicMatch k}

def abelian_matching_necessity : Prop :=
  ∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (a : ℝ),
    irreducible U → a ∈ Set.Ioo (0:ℝ) 1 → (∀ x y : H, x*y = y*x) →
    classicalDecreasing a (charReal U) → independentMatches U

def exponent_two_classification : Prop :=
  ∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (a : ℝ),
    irreducible U → a ∈ Set.Ioo (0:ℝ) 1 → (∀ g : H, g*g = 1) →
    (characterDecrease a U ↔ independentMatches U) ∧
    (classicalDecreasing a (charReal U) ↔ independentMatches U) ∧
    (fidelityDecreasing (charReal U) ↔ independentMatches U)

def matching_factorization : Prop :=
  ∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)), irreducible U → (∀ x y : H, x*y = y*x) →
    independentMatches U → ∀ A : Matrix I I ℝ, (∀ i, A i i = 1) →
    ∑ g ∈ matchSet H univ, charReal U g * term A g.val =
      ∏ k ∈ matchBasis H univ, (1-term A k.val)

def abelian_directed_classification : Prop :=
  ∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (a : ℝ),
    irreducible U → a ∈ Set.Ioo (0:ℝ) 1 → (∀ x y : H, x*y = y*x) → a ≠ 1/2 →
    (characterDecrease a U ↔ (∀ g : H, g*g = 1) ∧ independentMatches U)

def abelian_two_group_classification : Prop :=
  ∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)),
    irreducible U → 
    (∀ x y : H, x*y = y*x) → ∀ n : ℕ, Fintype.card H = 2^n →
    let good := independentMatches U ∧ ∀ g : H, g*g ≠ 1 → classWeight U g = 0
    (characterDecrease (1/2) U ↔ good) ∧
    (classicalDecreasing (1/2) (charReal U) ↔ good) ∧
    (fidelityDecreasing (charReal U) ↔ good)

def abelian_prime_divisors : Prop :=
  ∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (a : ℝ),
    irreducible U → a ∈ Set.Ioo (0:ℝ) 1 → (∀ x y : H, x*y = y*x) →
    classicalDecreasing a (charReal U) → ∀ p : ℕ, p.Prime → p ∣ Fintype.card H → p ≤ 3

def alphabet_compression : Prop :=
  ∀ (I X : Type) [Fintype I] [Fintype X] (P : Matrix I X ℝ) (a : ℝ),
    0 < a → Stoch P → ∃ Q : Matrix I (Fin (alphabetSize I a)) ℝ,
    Stoch Q ∧ overlaps a Q = overlaps a P

def finite_alphabet_rows : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    (classicalDecreasing a c ↔
    ∀ (Z : I → Fin (alphabetSize I a) → ℚ), (∀ i, 1/2 < rowMass (realFactor Z i)) →
    localSigns a c (overlaps a (fromRowsReal (realFactor Z))))

def classical_arithmetic_test : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (H : Subgroup (Perm I)) (c : H → ℝ) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    (classicalDecreasing a c ↔ classicalRows a c (∑ g, |c g|))

def quantum_arithmetic_test : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    (quantumDecreasing a c ↔ overlapRows a c (∑ g, |c g|))

def fidelity_arithmetic_test : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ),
    (fidelityDecreasing c ↔ fidelityRows c (∑ g, |c g|))

def character_arithmetic_test : Prop :=
  ∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 → 
    (characterDecrease a U ↔ (a ≠ 1/2 → ∀ g, (character U g).im = 0) ∧
      overlapRows a (charReal U) (Fintype.card H))

def cube_polynomial_average : Prop :=
  ∀ (J K : Type) [Fintype J] [Fintype K] (c : K → ℝ) (n : K → J → ℕ),
    (∫ x in rowCube J, ∑ k, c k * ∏ j, (x j)^(n k j)) / 2^(Fintype.card J) =
    ∑ k, c k * ∏ j, cubeMoment (n k j)

def power_tail_control : Prop :=
  ∀ (a x : ℝ) (m : ℕ), a ∈ Set.Ioo (0:ℝ) 1 → x ∈ Set.Icc (0:ℝ) 1 →
    0 ≤ x^a - powerApprox a m x ∧ x^a - powerApprox a m x ≤ remainderFactor a m

def five_letter_classification : Prop :=
  ∀ (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] (H : Subgroup (Perm I))
    (U : H →* unitary (Matrix D D ℂ)) (a : ℝ),
    irreducible U → a ∈ Set.Ioo (0:ℝ) 1 → Fintype.card I ≤ 5 →
    (characterDecrease a U ↔ (a ≠ 1/2 → ∀ g, (character U g).im = 0) ∧ fiveCases U) ∧
    (classicalDecreasing a (charReal U) ↔ fiveCases U) ∧
    (fidelityDecreasing (charReal U) ↔ fiveCases U)

def finite_census_certificates : Prop :=
  ∃ (book : ℕ → ℕ) (table : ℕ → ℕ) (inventory : List ℕ) (joins : ℕ → List (ℕ × ℕ × ℕ × List ℕ)) (sizes : ℕ → ℕ) (clist : ℕ → List ℕ) (colour : ℕ → ℕ) (ctable : ℕ → List ℕ),
    Nat.Prime 601 ∧
    (7:ℕ)^600 % 601 = 1 ∧ (7:ℕ)^300 % 601 ≠ 1 ∧
    (7:ℕ)^200 % 601 ≠ 1 ∧ (7:ℕ)^120 % 601 ≠ 1 ∧
    (List.range 120).all (ccValidateCode book table) = true ∧
    inventory.Nodup ∧ 1 ∈ inventory ∧
    inventory.all (ccInventoryRule book table inventory joins sizes) = true ∧ inventory.all (ccCheckClasses book table clist colour ctable) = true ∧
    (List.range 5).map (ccCensusLine inventory sizes ctable) =
      [[1,1,1,1,0,0,0,0,1],[2,2,3,1,1,0,1,0,2],[6,4,13,1,6,0,6,0,5],
       [30,11,95,1,31,3,44,16,21],[156,19,617,1,121,45,369,81,97]]

def sample_sylvester : Prop :=
  control_sylvester

def sample_whitening : Prop :=
  control_whitening

def sample_collision : Prop :=
  control_collision

def sample_flag : Prop :=
  control_flag

def sample_small_state : Prop :=
  control_small_state

def sample_posterior : Prop :=
  control_posterior

def sample_three_letters : Prop :=
  control_three_letters

def sample_coverage : Prop :=
  control_coverage

def sample_four_letters : Prop :=
  control_four_letters

def sample_binomial : Prop :=
  control_binomial

def sample_extensions : Prop :=
  control_extensions

def sample_eight_letters : Prop :=
  control_eight_letters

def sample_gaussian : Prop :=
  control_gaussian

def sample_reciprocal : Prop :=
  control_reciprocal

def sample_mixed_optics : Prop :=
  control_mixed_optics

def sample_cut : Prop :=
  control_cut

def sample_prior : Prop :=
  control_prior

def sample_seven_port : Prop :=
  control_seven_port

def grid_series : Prop :=
  companion_series

def grid_path_coefficients : Prop :=
  companion_path_coefficients

def grid_marked_grid : Prop :=
  companion_marked_grid

def grid_port_grid : Prop :=
  companion_port_grid

def grid_fold_grid : Prop :=
  companion_fold_grid

def gaussian_normalization : Prop :=
  ∀ (I : Type) [Fintype I], (∫ x : I → ℂ, complexGaussian x) = 1

def gaussian_transform_integral : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (A : Matrix I I ℝ) (b : ℝ) (z : I → ℝ),
    (covariance u A).PosSemidef → (∀ i, 0 ≤ z i) → (b = 1 ∨ b = -1) →
    (gaussianTest b z u A).PosDef →
    intensityTransform b z (covariance u A) = (gaussianTest b z u A).det.re⁻¹

def gaussian_inverse_integral : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (A : Matrix I I ℝ) (s : I → ℝ),
    (covariance u A).PosSemidef → (∀ i, 0 < s i) →
    intensityInverseMoment s (covariance u A) = inverseMoment s u A

def gaussian_wick_integral : Prop :=
  ∀ (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (f : J → I) (H : Matrix I I ℂ), H.PosSemidef →
    (intensityMoment f H : ℂ) = (copyMatrix f H).permanent

def prior_deficit_estimate : Prop :=
  ∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (p : I → ℝ) (a : ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → TP V → a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, 0 < p i) → (∑ i, p i) = 1 →
    referenceLoss p V ρ a ≤ transferConst a * (((Fintype.card I).choose 2 : ℝ) ^ (3/4:ℝ) *
      ((quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent) ^ (1/4:ℝ))

def prescribed_petz_constant : Prop :=
  ∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (x₀ : X) (_j : I × Y) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (p : I → ℝ) (a : ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → TP V → a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, 0 < p i) → (∑ i, p i) = 1 →
    let R := rotatedChannel x₀ V (mix p ρ)
    let b := fun i => referenceBound (p i) (referenceKappa (referenceLoss p V ρ a) (p i))
    (∀ t, TP (R t)) ∧ ∀ i,
      (∀ t, traceSize (push (R t) (push V (ρ i)) - ρ i) ≤ Real.cosh (Real.pi*t) * b i) ∧
      traceSize (rotationAverage (fun t => push (R t) (push V (ρ i))) - ρ i) ≤ Real.pi / 2 * b i

def root_fidelity_affinity : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (A B : Matrix X X ℂ),
    A.PosSemidef → B.PosSemidef → A.trace = 1 → B.trace = 1 →
    fidelity A B ^ 2 ≤ qOverlap (1/2) A B

def negative_unphased_criterion : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (G : SimpleGraph I),
    phaseCondition (-1) (graphPhases G) ↔ G.IsBipartite

def mixed_photon_law : Prop :=
  ∀ (I X : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    (ρ : I → Matrix X X ℂ), (∀ i, (ρ i).PosSemidef) → ∀ u : I → ℂ, (∀ i, Complex.normSq (u i) = 1 / Fintype.card I) →
    mixedPort u ρ = (∑ g, mixedTerm ρ g) / (Fintype.card I : ℂ)^Fintype.card I ∧
    ∀ g, (modePermutation g * independentInput ρ).trace = mixedTerm ρ g

def mixed_photon_bounds : Prop :=
  ∀ (I X : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    (ρ : I → Matrix X X ℂ), (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) →
    let K := Matrix.of fun i j => Real.sqrt (qOverlap (1/2) (ρ i) (ρ j))
    1 ≤ (∑ g, mixedTerm ρ g).re ∧
      (∑ g, mixedTerm ρ g).re ≤ (fidelityArray ρ).permanent ∧
      (fidelityArray ρ).permanent ≤ K.permanent ∧ K.permanent ≤ (Fintype.card I).factorial

def entries_iff_common_recovery : Prop :=
  ∀ (I X Y E : Type) [Fintype I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] (_x : X) (ρ : I → Matrix X X ℂ)
    (V : E → Matrix Y X ℂ) (a : ℝ), a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, (ρ i).PosSemidef) → TP V →
    (quantumArray a ρ = quantumArray a (outputs V ρ) ↔
    ∃ R : E ⊕ Y → Matrix X Y ℂ, TP R ∧ ∀ i, push R (push V (ρ i)) = ρ i)

def singleton_recovery : Prop :=
  ∀ (I X Y E : Type) [Fintype I] [Subsingleton I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E] (_x : X) (ρ : I → Matrix X X ℂ)
    (V : E → Matrix Y X ℂ),
    (∀ i, (ρ i).PosSemidef) → TP V →
    ∃ R : E ⊕ Y → Matrix X Y ℂ, TP R ∧ ∀ i, push R (push V (ρ i)) = ρ i

def classical_posterior_control : Prop :=
  ∀ (I X Y : Type) [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
    (P : Matrix I X ℝ) (T : Matrix X Y ℝ) (w : I → ℝ) (c : I) (a : ℝ),
    0 < a → a < 1 → (∀ i, 0 < w i) → Stoch P → Stoch T →
    let R := posterior w c P T
    Stoch R ∧ (overlaps a (P*T) = overlaps a P → P*T*R = P) ∧
      ∀ i, w i * min a (1-a) * distance (P i) ((P*T*R) i)^2 ≤
        ((Fintype.card I - 1 : ℕ) : ℝ) *
          ∑ j ∈ univ.erase i, 4*w j * pairLoss (overlaps a P) (overlaps a (P*T)) i j

def complete_support_transitivity : Prop :=
  ∀ (I : Type) (H : Subgroup (Perm I)),
    (∀ i j : I, covered H (fun x y => x ≠ y) i j) ↔
      ∀ i j : I, ∃ g : H, g.val i = j

def group_character_counts : Prop :=
  subgroupTally 1 = (1,1) ∧ subgroupTally 2 = (2,3) ∧ subgroupTally 3 = (6,13) ∧
      subgroupTally 4 = (30,95) ∧ subgroupTally 5 = (156,617)

def group_character_totals : Prop :=
  ((subgroupTally 1).1+(subgroupTally 2).1+(subgroupTally 3).1+
      (subgroupTally 4).1+(subgroupTally 5).1 = 195) ∧
    ((subgroupTally 1).2+(subgroupTally 2).2+(subgroupTally 3).2+
      (subgroupTally 4).2+(subgroupTally 5).2 = 729)

def quantum_orbit_rows : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ) (D : I → I → Prop) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    orbitCover a c D →
    (quantumDecreasing a c ↔
    ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (l : ℕ), 1 ≤ l →
    orbitRows D a c (∑ g, |c g|) (overlapAllowance X a)
      (fun m (x : I × X × X × Bool → ℝ) => approxB a m (cubeBlocks l x)))

def classical_orbit_rows : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (H : Subgroup (Perm I)) (c : H → ℝ) (D : I → I → Prop) (a : ℝ),
    a ∈ Set.Ioo (0:ℝ) 1 →
    orbitCover a c D →
    (classicalDecreasing a c ↔
    let X := Fin (alphabetSize I a)
    ∀ l : ℕ, 1 ≤ l →
    orbitRows D a c (∑ g, |c g|) (overlapAllowance X a)
      (fun m (x : I × X × Bool → ℝ) => approxB a m (cubeBlocks l (insertDiagonal x))))

def fidelity_orbit_rows : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (Perm I)) (c : H → ℝ) (D : I → I → Prop),
    orbitCover (1/2) c D →
    (fidelityDecreasing c ↔
    ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (l : ℕ), 1 ≤ l →
    orbitRows D (1/2) c (∑ g, |c g|) (fidelityAllowance X)
      (fun m (x : I × X × X × Bool → ℝ) => approxF m (cubeBlocks l x)))

def photon_factorial_moments : Prop :=
  ∀ (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (f : J → I) (H : Matrix I I ℂ), H.PosSemidef →
    (opticalCountTest H (fun n => ∏ i, ((n i).descFactorial (Fintype.card {j // f j = i}) : ℝ)) : ℂ) = (copyMatrix f H).permanent

def photon_generating_function : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (A : Matrix I I ℝ) (b : ℝ) (z : I → ℝ),
    (covariance u A).PosSemidef → (∀ i, 0 ≤ z i) → (b = 1 ∨ b = -1) →
    (gaussianTest b z u A).PosDef →
    opticalCountTest (covariance u A) (fun n => ∏ i, (1+b*z i)^(n i)) = (gaussianTest b z u A).det.re⁻¹

def faithful_ordered_gap : Prop :=
  ∀ a g C : ℝ, a ∈ Set.Ioo (0:ℝ) 1 → 1/4 < g → 0 ≤ C →
    ∃ (ρ : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) (b δ : ℝ),
      (∀ i, (ρ i).PosSemidef) ∧ (∀ i, (ρ i).trace = 1) ∧ TP forgetFlag ∧ 0 < b ∧ 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ →
      let η := perturbed ρ t
      (∀ i, (η i).PosDef) ∧ (∀ i, (η i).trace = 1) ∧
      (∀ i j, gain a forgetFlag (η i) (η j) ≤ b) ∧
      ∀ (F : Type) [Fintype F] (R : F → Matrix (Fin 4) (Fin 3) ℂ), TP R → ∃ i,
        C * b^g < traceSize (push R (push forgetFlag (η i)) - η i)

def interior_spectral_radius : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (B : Matrix I I ℝ),
    (∀ i j, 0 ≤ B i j) → (spectralRadius ℂ (B.map Complex.ofRealHom) < 1 ↔ ∃ v, inside B v)

def one_point_recovery : Prop :=
  ∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ),
    (∀ i, (ρ i).PosSemidef) → a ∈ Set.Ioo (0:ℝ) 1 → TP V →
    ((∃ z : I → ℝ, (∀ i, 0 < z i) ∧
      spectralRadius ℂ ((Matrix.diagonal z * quantumArray a ρ).map Complex.ofRealHom) < 1 ∧
      spectralRadius ℂ ((Matrix.diagonal z * quantumArray a (outputs V ρ)).map Complex.ofRealHom) < 1 ∧
      (1 - Matrix.diagonal z * quantumArray a ρ).det⁻¹ =
        (1 - Matrix.diagonal z * quantumArray a (outputs V ρ)).det⁻¹) ↔
      ∃ R : E ⊕ Y → Matrix X Y ℂ, TP R ∧ ∀ i, push R (push V (ρ i)) = ρ i)

def logarithmic_bound : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (M N : Matrix I I ℝ),
    (∀ i j, 0 ≤ M i j) → (∀ i, M i i = 1) → (∀ i j, M i j ≤ N i j) → (∀ i j, N i j ≤ 1) →
    let l := Real.log (N.permanent / M.permanent)
    1 ≤ M.permanent ∧ M.permanent ≤ N.permanent ∧
    N.permanent ≤ (Fintype.card I).factorial ∧
    N.permanent - M.permanent ≤ (Fintype.card I).factorial * (1 - Real.exp (-l))

def simultaneous_weighted_cap : Prop :=
  ∀ (I X Y E : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype E]
    (_x : X) (_j : I × Y) (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ) (a : ℝ) (p : I → ℝ),
    (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → a ∈ Set.Ioo (0:ℝ) 1 →
    (∀ i, 0 < p i) → (∑ i, p i) = 1 → TP V →
    ∃ R : DecoderSpace I Y E → Matrix X Y ℂ, TP R ∧
      ∑ i, p i * traceSize (push R (push V (ρ i)) - ρ i)^2 ≤
      min 4 (4 * transferConst a * ∑ i, ∑ k ∈ univ.erase i, Real.sqrt (p i * p k) *
        Real.sqrt (min (gain a V (ρ i) (ρ k)) (gain a V (ρ k) (ρ i))))

def fidelity_preserving_readout : Prop :=
  ∀ m : ℕ,
    let ρ : BitWord m → Matrix (BitWord m) (BitWord m) ℂ := fun i => ray (wordAmp i)
    let V := readout (X := BitWord m)
    (∀ i, (ρ i).PosSemidef) ∧ (∀ i, (ρ i).trace = 1) ∧ TP V ∧
    fidelityArray ρ = fidelityArray (outputs V ρ) ∧
    (fidelityArray ρ).permanent = (fidelityArray (outputs V ρ)).permanent ∧
    ∀ (E : Type) [Fintype E] (R : E → Matrix (BitWord m) (BitWord m) ℂ), TP R →
      ∃ i, 2*(1-readoutRate^m) ≤ traceSize (push R (push V (ρ i)) - ρ i)

def readout_threshold : Prop :=
  (1.99:ℝ) < 2*(1-readoutRate^80) ∧
    Filter.Tendsto (fun m : ℕ => 2*(1-readoutRate^m)) Filter.atTop (nhds 2)

def pure_output_criterion : Prop :=
  ∀ (I X Y : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (_y : Y) (P : I → Matrix X Unit ℂ) (Q : I → Matrix Y Unit ℂ),
    (∀ i, (P i)ᴴ * P i = 1) → (∀ i, (Q i)ᴴ * Q i = 1) →
    ((∃ (F : Type) (iF : Fintype F), letI : Fintype F := iF; ∃ V : F → Matrix Y X ℂ, TP V ∧
      ∀ i, push V (projectColumn (P i)) = projectColumn (Q i)) ↔
    (∃ (F : Type) (iF : Fintype F), letI : Fintype F := iF; ∃ w : I → F → ℂ,
      (∀ i, environmentPair w i i = 1) ∧
      ∀ i j, pureGram P i j = environmentPair w i j * pureGram Q i j))

def nonnegative_output_growth : Prop :=
  ∀ (I X Y : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (E : Type) [Fintype E] (P : I → Matrix X Unit ℂ) (Q : I → Matrix Y Unit ℂ) (V : E → Matrix Y X ℂ),
    (∀ i, (P i)ᴴ * P i = 1) → (∀ i, (Q i)ᴴ * Q i = 1) →
    TP V → (∀ i, push V (projectColumn (P i)) = projectColumn (Q i)) →
    (∀ g : Perm I, 0 ≤ term (pureGram Q) g) →
    ∀ u : I → ℂ, (port u (pureGram P)).re ≤ (port u (pureGram Q)).re

def seven_state_channel : Prop :=
  ∀ z : ℂ, IsPrimitiveRoot z 5 →
    let v := sevenVector z
    let A := innerArray v v
    let B := innerArray (doubleVector v) (doubleVector v)
    (∀ i, A i i = 1) ∧ (∀ i, B i i = 1) ∧
    ∃ V : Fin 2 ⊕ (Fin 2 × Fin 2) → Matrix (Fin 2) (Fin 2 × Fin 2) ℂ, TP V ∧
      ∀ i, push V (projectColumn (asColumn (doubleVector v i))) =
        projectColumn (asColumn (v i))

def intensity_transform_criterion : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (b : ℝ),
    u.IsHermitian → (b = 1 ∨ b = -1) →
    ((∀ z : I → ℝ, (∀ i, 0 < z i) →
      universalObservation u (fun A B =>
        (gaussianTest b z u A).PosDef → (gaussianTest b z u B).PosDef →
        intensityTransform b z (covariance u A) ≤ intensityTransform b z (covariance u B))) ↔
      phaseCondition b u)

def intensity_moment_criterion : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ),
    u.IsHermitian →
    ((∀ (J : Type) [Fintype J] [DecidableEq J] (f : J → I),
      universalObservation u (fun A B =>
        intensityMoment f (covariance u A) ≤ intensityMoment f (covariance u B))) ↔
      phaseCondition 1 u)

def intensity_inverse_criterion : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (u : Matrix I I ℂ) (s : I → ℝ),
    u.IsHermitian → (∀ i, s i ∈ Set.Ioo (0:ℝ) 1) →
    (universalObservation u (fun A B =>
      intensityInverseMoment s (covariance u A) ≤ intensityInverseMoment s (covariance u B)) ↔
      phaseCondition (-1) u)

def resolvent_constant : Prop :=
  ∀ a : ℝ, a ∈ Set.Ioo (0:ℝ) 1 →
    0 < paperMellin a ∧ paperMellin (1/2) = Real.pi ∧
    paperMellin a = paperMellin (1-a) ∧
    transferConst a = Real.sqrt (paperMellin a * (1/a + 1/(1-a))) / paperMellin (1/2)

end QuantumImmanantPetz.SpecGate
