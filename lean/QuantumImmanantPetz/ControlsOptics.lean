module

public import Mathlib

@[expose] public section

namespace QuantumImmanantPetz

/-! Rational identities and rejected variations, numbered as in the companion program. -/

set_option maxHeartbeats 32000000
set_option maxRecDepth 16000

private def permsAux2_optics {α β : Type _} (t : α) (ts : List α) (r : List β) :
    List α → (List α → β) → List α × List β
  | [], _ => (ts, r)
  | y :: ys, f =>
    let p := permsAux2_optics t ts r ys (fun x => f (y :: x))
    (y :: p.1, f (t :: y :: p.1) :: p.2)

private theorem permsAux2_optics_eq_optics {α β : Type _} (t : α) (ts : List α) (r : List β) :
    ∀ (ys : List α) (f : List α → β), List.permutationsAux2 t ts r ys f = permsAux2_optics t ts r ys f
  | [], _ => by simp [List.permutationsAux2, permsAux2_optics]
  | y :: ys, f => by
    simp only [List.permutationsAux2, permsAux2_optics, permsAux2_optics_eq_optics t ts r ys (fun x => f (y :: x))]

private def permsAuxFuel_optics {α : Type _} : ℕ → List α → List α → List (List α)
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | n + 1, t :: ts, is =>
    List.foldr (fun y r => (permsAux2_optics t ts r y id).2)
      (permsAuxFuel_optics n ts (t :: is)) (is :: permsAuxFuel_optics n is [])

private theorem permsAux_eq_fuel_optics {α : Type _} (l₁ l₂ : List α) :
    ∀ n, (l₁.length + l₂.length) * (l₁.length + l₂.length + 1) + l₁.length < n →
      List.permutationsAux l₁ l₂ = permsAuxFuel_optics n l₁ l₂ := by
  induction l₁, l₂ using List.permutationsAux.rec with
  | H0 is =>
    intro n hn
    cases n with
    | zero => omega
    | succ n => simp [List.permutationsAux_nil, permsAuxFuel_optics]
  | H1 t ts is ih1 ih2 =>
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [List.permutationsAux_cons, List.permutations, permsAuxFuel_optics]
      have h1 : (ts.length + (t :: is).length) * (ts.length + (t :: is).length + 1) + ts.length < n := by
        simp only [List.length_cons] at hn ⊢; nlinarith
      have h2 : (is.length + ([] : List α).length) * (is.length + ([] : List α).length + 1) + is.length < n := by
        simp only [List.length_cons, List.length_nil, add_zero] at hn ⊢; nlinarith
      rw [ih1 n h1, ih2 n h2]
      congr 1
      funext y r
      rw [permsAux2_optics_eq_optics]

private theorem permutations_eq_fuel_optics {α : Type _} (l : List α) :
    l.permutations = l :: permsAuxFuel_optics (l.length * (l.length + 1) + l.length + 1) l [] := by
  rw [List.permutations, permsAux_eq_fuel_optics l [] (l.length * (l.length + 1) + l.length + 1) (by simp)]


/-! NC-71 odd cycle no-count increase
NC-72 frustrated triad permanent increase
NC-73 delete reverse orientation in full moment
NC-74 omit quadratic closing term
NC-75 odd cycle sign independent of transform
NC-76 zero real long cycle removes pair detection
NC-77 negative transform universally decreases
NC-78 lift diagonal order to all matrix tests
NC-79 reverse full covariance order
NC-80 partial mode reads omitted edge
NC-81 every phase choice preserves positivity
NC-82 include singular boundary as positive interior -/

def control_gaussian : Prop :=
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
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
    baselineQ.all id = true ∧ mutationsQ.length = 12 ∧ mutationsQ.all Bool.not = true

theorem control_gaussian_verified : control_gaussian := by
  unfold control_gaussian
  simp_rw [permutations_eq_fuel_optics]
  decide +kernel

/-! NC-83 single edge phase is invariant
NC-84 pair magnitudes determine triad
NC-85 purely imaginary phase contributes linearly
NC-86 forget repetition factorials
NC-87 symmetrize directed cycle coefficients
NC-88 marginal exponents guarantee joint integrability
NC-89 unitary permanent has constant modulus
NC-90 inverse endpoint bounded by determinant moment -/

def control_reciprocal : Prop :=
    let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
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
    baselineQ.all id = true ∧ mutationsQ.length = 8 ∧ mutationsQ.all Bool.not = true

theorem control_reciprocal_verified : control_reciprocal := by
  unfold control_reciprocal
  simp_rw [permutations_eq_fuel_optics]
  decide +kernel

/-! NC-91 mixed always below canonical
NC-92 mixed always above canonical
NC-93 mixed universally increases under dephasing
NC-94 mixed universally decreases under erasure
NC-95 apply noise to only one purification half
NC-96 replace specified balanced port by any port
NC-97 count two input permutations as orthogonal after bunching
NC-98 dimension rather than squared dimension on normalized sector
NC-99 balanced port probability equals symmetric sector
NC-100 binary tensor has alternating component
NC-101 Poisson ordinary powers are factorial powers
NC-102 no count probability equals reciprocal of permanent -/

def control_mixed_optics : Prop :=
    let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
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
    baselineQ.all id = true ∧ mutationsQ.length = 12 ∧ mutationsQ.all Bool.not = true

theorem control_mixed_optics_verified : control_mixed_optics := by
  unfold control_mixed_optics
  simp_rw [permutations_eq_fuel_optics]
  decide +kernel

end QuantumImmanantPetz
