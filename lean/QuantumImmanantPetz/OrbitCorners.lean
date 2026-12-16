module

public import QuantumImmanantPetz.SmallOrbits

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {H : Subgroup (Perm I)} {l : I → O}

def lump (l : I → O) (b : O → ℝ) (i : I) : I ⊕ O :=
  if b (l i) = 1 then Sum.inr (l i) else Sum.inl i

def cornerRows (l : I → O) (b : O → ℝ) : Matrix I (I ⊕ O) ℝ := Matrix.of fun i => atom (lump l b i)

theorem lump_channel {b d : O → ℝ} (hd : ∀ k, d k = 0 ∨ d k = 1) (h : ∀ k, b k ≤ d k)
    (l : I → O) : ∃ T : Matrix (I ⊕ O) (I ⊕ O) ℝ, Stoch T ∧ cornerRows l b * T = cornerRows l d := by
  let f := Sum.elim (lump l d) (Sum.inr : O → I ⊕ O)
  refine ⟨Matrix.of fun k => atom (f k),fun _ => atom_law _,?_⟩
  have e (i : I) : f (lump l b i) = lump l d i := by
    by_cases hb : b (l i) = 1
    · have e' : d (l i) = 1 := (hd _).resolve_left fun he => by
        have he' := h (l i)
        rw [hb,he] at he'
        exact one_pos.not_ge he'
      rw [lump, ite_eq_left hb, lump, ite_eq_left e']
      rfl
    · rw [lump, ite_eq_right hb]
      rfl
  ext i k
  simp only [Matrix.mul_apply, cornerRows, Matrix.of_apply, atom, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ↓reduceIte]
  rw [e]

theorem corner_term (hl : ∀ i j, l i = l j ↔ ∃ g : H, g.val i = j)
    {b : O → ℝ} (hb : ∀ k, b k = 0 ∨ b k = 1) (g : H) :
    term (overlaps (1/2) (cornerRows l b)) g.val = ∏ k ∈ moved l g, b k := by
  let M := overlaps (1/2) (cornerRows l b)
  have he (i : I) : M i (g.val i) = atom (lump l b i) (lump l b (g.val i)) :=
    atom_overlap (by norm_num) (by norm_num) _ _
  by_cases e : ∀ k ∈ moved l g, b k = 1
  · rw [prod_eq_one e]
    refine prod_eq_one fun i _ => ?_
    change M i (g.val i) = 1
    rw [he]
    by_cases hi : g.val i = i
    · rw [hi]
      exact ite_eq_left rfl
    · have h := e (l i) (mem_filter.mpr ⟨mem_univ _,i,rfl,hi⟩)
      have hg : l i = l (g.val i) := (hl _ _).mpr ⟨g,rfl⟩
      simp only [atom,lump,← hg,h,↓reduceIte]
  · push Not at e
    obtain ⟨k,hk,hne⟩ := e
    rw [prod_eq_zero hk ((hb k).resolve_right hne)]
    obtain ⟨i,hi,hg⟩ := (mem_filter.mp hk).2
    apply prod_eq_zero (mem_univ i)
    change M i (g.val i) = 0
    rw [he]
    have hgi : l (g.val i) = k := ((hl _ _).mpr ⟨g,rfl⟩).symm.trans hi
    simp [lump,hi,hgi,hne,atom,hg.symm]

theorem corner_eval (hl : ∀ i j, l i = l j ↔ ∃ g : H, g.val i = j) (c : H → ℂ)
    {b : O → ℝ} (hb : ∀ k, b k = 0 ∨ b k = 1) :
    (statistic c (overlaps (1/2) (cornerRows l b))).re = orbitPoly l (fun g => (c g).re) b := by
  rw [statistic_re]
  exact sum_congr rfl fun g _ => by rw [corner_term hl hb]

theorem qOverlap_le_one {X : Type} [Fintype X] [DecidableEq X] {A B : Matrix X X ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hA : A.trace = 1) (hB : B.trace = 1)
    {a : ℝ} (h : a ∈ Set.Ioo (0:ℝ) 1) : qOverlap a A B ≤ 1 := by
  let V := eraseTo (Y := X) ()
  have hv : TP V := eraseTo_tp ()
  have he : push V A = push V B := by
    have e : (push V A).trace = (push V B).trace := by rw [push_trace hv,push_trace hv,hA,hB]
    ext i j
    obtain rfl := Subsingleton.elim i ()
    obtain rfl := Subsingleton.elim j ()
    simpa only [Matrix.trace,Fintype.sum_unique,Matrix.diag_apply] using e
  have ht := quantum_dpi ha hb hv h
  rw [he,qOverlap_self (push_psd V hb),push_trace hv,hB,Complex.one_re] at ht
  exact ht

def midAntitone (c : H → ℂ) : Prop :=
  ∀ (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E]
    (ρ : I → Matrix X X ℂ) (V : E → Matrix Y X ℂ), (∀ i, (ρ i).PosSemidef) →
    (∀ i, (ρ i).trace = 1) → TP V →
    (statistic c (quantumArray (1/2) (outputs V ρ))).re ≤ (statistic c (quantumArray (1/2) ρ)).re

theorem abelian_corners (hc : ∀ g h : H, g*h = h*g)
    (hl : ∀ i j, l i = l j ↔ ∃ g : H, g.val i = j) (hs : ∀ k, (fiber l k).card ≤ 3) (c : H → ℂ) :
    midAntitone c ↔ ∀ x y : O → ℝ, (∀ k, x k = 0 ∨ x k = 1) → (∀ k, y k = 0 ∨ y k = 1) →
      (∀ k, x k ≤ y k) → orbitPoly l (fun g => (c g).re) y ≤ orbitPoly l (fun g => (c g).re) x := by
  constructor
  · intro h x y hx hy hxy
    obtain ⟨T,ht,he⟩ := lump_channel hy hxy l
    have hp : Stoch (cornerRows l x) := fun _ => atom_law _
    have e := h _ _ _ (fun i => diagonalState (cornerRows l x i)) (stochasticKraus T)
      (fun i => diagonal_psd (hp i)) (fun i => diagonal_trace (hp i)) (stochastic_tp ht)
    rw [diagonal_output hp ht, diagonal_array hp, he, corner_eval hl c hy, corner_eval hl c hx] at e
    exact e
  · intro h X Y E _ _ _ _ _ ρ V hr ht hv
    have hhalf : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
    have ho (i : I) := push_psd V (hr i)
    have ht' (i : I) : (push V (ρ i)).trace = 1 := (push_trace hv _).trans (ht i)
    have da (i : I) : qOverlap (1/2) (ρ i) (ρ i) = 1 := by
      rw [qOverlap_self (hr i), ht, Complex.one_re]
    have db (i : I) : qOverlap (1/2) (push V (ρ i)) (push V (ρ i)) = 1 := by
      rw [qOverlap_self (ho i), ht', Complex.one_re]
    obtain ⟨x,y,hx,hy,hxy,ex,ey⟩ := orbit_factor hc hl hs (midpoint_symmetric ρ)
      (midpoint_symmetric (outputs V ρ)) da db
      (fun i j => qOverlap_nonneg (hr i) (hr j) _)
      (fun i j => quantum_dpi (hr i) (hr j) hv hhalf)
      (fun i j => qOverlap_le_one (ho i) (ho j) (ht' i) (ht' j) hhalf)
    rw [statistic_re,statistic_re]
    simp_rw [ex,ey]
    exact corner_antitone (orbitPoly_linear l (fun g => (c g).re)) h hx hy hxy

end QuantumImmanantPetz
