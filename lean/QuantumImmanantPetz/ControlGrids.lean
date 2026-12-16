module

public import Mathlib

@[expose] public section

namespace QuantumImmanantPetz

/-! Finite families in the companion program. For the reciprocal
series each permanent is evaluated both by inclusion and exclusion
and directly on the repeated labels. The path enumeration keeps
only permutations that can have a nonzero term. -/

set_option maxHeartbeats 48000000
set_option maxRecDepth 16000

private def permsAux2 {α β : Type _} (t : α) (ts : List α) (r : List β) :
    List α → (List α → β) → List α × List β
  | [], _ => (ts, r)
  | y :: ys, f =>
    let p := permsAux2 t ts r ys (fun x => f (y :: x))
    (y :: p.1, f (t :: y :: p.1) :: p.2)

private theorem permsAux2_eq {α β : Type _} (t : α) (ts : List α) (r : List β) :
    ∀ (ys : List α) (f : List α → β), List.permutationsAux2 t ts r ys f = permsAux2 t ts r ys f
  | [], _ => by simp [List.permutationsAux2, permsAux2]
  | y :: ys, f => by
    simp only [List.permutationsAux2, permsAux2, permsAux2_eq t ts r ys (fun x => f (y :: x))]

private def permsAuxFuel {α : Type _} : ℕ → List α → List α → List (List α)
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | n + 1, t :: ts, is =>
    List.foldr (fun y r => (permsAux2 t ts r y id).2)
      (permsAuxFuel n ts (t :: is)) (is :: permsAuxFuel n is [])

private theorem permsAux_eq_fuel {α : Type _} (l₁ l₂ : List α) :
    ∀ n, (l₁.length + l₂.length) * (l₁.length + l₂.length + 1) + l₁.length < n →
      List.permutationsAux l₁ l₂ = permsAuxFuel n l₁ l₂ := by
  induction l₁, l₂ using List.permutationsAux.rec with
  | H0 is =>
    intro n hn
    cases n with
    | zero => omega
    | succ n => simp [List.permutationsAux_nil, permsAuxFuel]
  | H1 t ts is ih1 ih2 =>
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [List.permutationsAux_cons, List.permutations, permsAuxFuel]
      have h1 : (ts.length + (t :: is).length) * (ts.length + (t :: is).length + 1) + ts.length < n := by
        simp only [List.length_cons] at hn ⊢; nlinarith
      have h2 : (is.length + ([] : List α).length) * (is.length + ([] : List α).length + 1) + is.length < n := by
        simp only [List.length_cons, List.length_nil, add_zero] at hn ⊢; nlinarith
      rw [ih1 n h1, ih2 n h2]
      congr 1
      funext y r
      rw [permsAux2_eq]

private theorem permutations_eq_fuel {α : Type _} (l : List α) :
    l.permutations = l :: permsAuxFuel (l.length * (l.length + 1) + l.length + 1) l [] := by
  rw [List.permutations, permsAux_eq_fuel l [] (l.length * (l.length + 1) + l.length + 1) (by simp)]


def companion_series : Prop :=
    let qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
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
    checksQ.all id = true

private def cs_qTable (t : List (List ℚ)) (i j : ℕ) : ℚ := (t.getD i []).getD j 0
private def cs_qId (i j : ℕ) : ℚ := if i = j then 1 else 0
private def cs_qEdge (A : ℕ → ℕ → ℚ) (x y : ℕ) (z : ℚ) (i j : ℕ) :=
  if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then z else A i j
private def cs_qTriangle (a b c : ℚ) := cs_qEdge (cs_qEdge (cs_qEdge cs_qId 0 1 a) 1 2 b) 0 2 c
private def cs_qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
private def cs_qPerms (n : ℕ) := (List.range n).permutations
private def cs_qSign (g : List ℕ) : ℚ :=
  (-1)^(((List.range g.length).map fun i => ((g.drop (i+1)).filter fun j => decide (j < cs_qIdx g i)).length).sum)
private def cs_qMono (A : ℕ → ℕ → ℚ) (g : List ℕ) :=
  ((List.range g.length).map fun i => A i (cs_qIdx g i)).prod
private def cs_qStat (A : ℕ → ℕ → ℚ) (G : List (List ℕ)) (f : List ℕ → ℚ) :=
  (G.map fun g => f g * cs_qMono A g).sum
private def cs_qPer (n : ℕ) (A : ℕ → ℕ → ℚ) := cs_qStat A (cs_qPerms n) (fun _ => 1)
private def cs_qDet (n : ℕ) (A : ℕ → ℕ → ℚ) := cs_qStat A (cs_qPerms n) cs_qSign
private def cs_qReciprocal (n : ℕ) (A : ℕ → ℕ → ℚ) (lab : List ℕ) (i j : ℕ) :=
  if i < n ∧ j < n then A (cs_qIdx lab i) (cs_qIdx lab j) else 0
private def cs_closedQ := cs_qTriangle (1/8) (1/8) (1/1024)
private def cs_directedQ := cs_qTable [[1,1/8,0],[1/4,1,1/5],[1/10,1/6,1]]
private def cs_listsQ := fun n : ℕ => (List.range n).flatMap fun x => (List.range n).flatMap fun y =>
  (List.range n).map fun z => List.replicate x 0 ++ List.replicate y 1 ++ List.replicate z (2:ℕ)
private def cs_ryserQ := fun (A : ℕ → ℕ → ℚ) (u : List ℕ) =>
  (u.sublists.map fun s => (-1:ℚ)^(u.length-s.length) *
    (u.map fun i => (s.map (A i)).sum).prod).sum
private def cs_coeffQ := fun A (u : List ℕ) =>
  cs_ryserQ A u / (((List.range 3).map fun i => Nat.factorial (u.count i)).prod : ℚ)
private def cs_testQ := fun A (u : List ℕ) =>
  let admissible := (cs_listsQ 2).filter fun s => s.all fun i => u.contains i
  let convolutionQ := (admissible.map fun s =>
    let v := s.foldl (fun l i => l.erase i) u
    (-1:ℚ)^s.length * cs_qDet s.length (cs_qReciprocal s.length A s) * cs_coeffQ A v).sum
  (convolutionQ == if u.isEmpty then 1 else 0) &&
    (cs_ryserQ A u == cs_qPer u.length (cs_qReciprocal u.length A u))
private def cs_checksQ : List Bool :=
  [((cs_listsQ 3).length == 27),
   ((cs_listsQ 3).all (cs_testQ cs_closedQ)),
   ((cs_listsQ 3).all (cs_testQ cs_directedQ))]

private theorem list_sum_flatMap {α : Type _} (l : List α) (f : α → List ℚ) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem finset_sum_fin_succ {n : ℕ} (F : Finset (Fin (n + 1)) → ℚ) :
    (∑ S : Finset (Fin (n + 1)), F S) =
      (∑ S : Finset (Fin n), F (S.map (Fin.succEmb n))) +
      (∑ S : Finset (Fin n), F (insert 0 (S.map (Fin.succEmb n)))) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin (n + 1))))
        (fun S => (0 : Fin (n + 1)) ∉ S)]
  have hpre_mem : ∀ (S : Finset (Fin (n + 1))) (j : Fin n),
      j ∈ (S.erase 0).preimage Fin.succ (Fin.succ_injective n).injOn ↔ j.succ ∈ S := by
    intro S j
    rw [Finset.mem_preimage, Finset.mem_erase]
    exact ⟨fun h => h.2, fun h => ⟨Fin.succ_ne_zero j, h⟩⟩
  have hrec0 : ∀ S : Finset (Fin (n + 1)), (0 : Fin (n + 1)) ∉ S →
      ((S.erase 0).preimage Fin.succ (Fin.succ_injective n).injOn).map (Fin.succEmb n) = S := by
    intro S h0
    ext x
    rw [Finset.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact (hpre_mem S j).mp hj
    · intro hx
      refine Fin.cases ?_ ?_ x hx
      · intro h; exact (h0 h).elim
      · intro j hj
        exact ⟨j, (hpre_mem S j).mpr hj, rfl⟩
  have hrec1 : ∀ S : Finset (Fin (n + 1)), (0 : Fin (n + 1)) ∈ S →
      insert 0 (((S.erase 0).preimage Fin.succ (Fin.succ_injective n).injOn).map (Fin.succEmb n)) = S := by
    intro S h0
    ext x
    rw [Finset.mem_insert, Finset.mem_map]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact h0
      · exact (hpre_mem S j).mp hj
    · intro hx
      refine Fin.cases ?_ ?_ x hx
      · intro _; exact Or.inl rfl
      · intro j hj
        exact Or.inr ⟨j, (hpre_mem S j).mpr hj, rfl⟩
  congr 1
  · refine Finset.sum_nbij' (fun S => (S.erase 0).preimage Fin.succ (Fin.succ_injective n).injOn)
      (fun S => S.map (Fin.succEmb n)) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro S _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      rintro ⟨j, _, hj⟩
      exact Fin.succ_ne_zero j hj
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact hrec0 S hS
    · intro S _
      ext j
      rw [hpre_mem, Finset.mem_map]
      exact ⟨fun ⟨k, hk, hkj⟩ => Fin.succ_injective _ hkj ▸ hk, fun hj => ⟨j, hj, rfl⟩⟩
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rw [hrec0 S hS]
  · refine Finset.sum_nbij' (fun S => (S.erase 0).preimage Fin.succ (Fin.succ_injective n).injOn)
      (fun S => insert 0 (S.map (Fin.succEmb n))) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_insert, true_or]
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hS
      exact hrec1 S hS
    · intro S _
      ext j
      rw [hpre_mem, Finset.mem_insert, Finset.mem_map]
      constructor
      · rintro (h0 | ⟨k, hk, hkj⟩)
        · exact (Fin.succ_ne_zero j h0).elim
        · exact Fin.succ_injective _ hkj ▸ hk
      · intro hj; exact Or.inr ⟨j, hj, rfl⟩
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hS
      rw [hrec1 S hS]

private theorem cs_ryserGen_eq_finset (A : ℕ → ℕ → ℚ) (u : List ℕ) :
    ∀ (l : List ℕ) (c : ℕ → ℚ),
      (l.sublists.map fun s => (-1:ℚ)^(l.length - s.length) *
        (u.map fun i => c i + (s.map (A i)).sum).prod).sum =
      ∑ S : Finset (Fin l.length), (-1:ℚ)^(l.length - S.card) *
        (u.map fun i => c i + ∑ j ∈ S, A i (l.getD j.1 0)).prod
  | [], c => by
    symm
    rw [Finset.sum_eq_single (∅ : Finset (Fin [].length))]
    · simp [List.sublists_nil]
    · intro S _ hS
      exact (hS (Finset.eq_empty_iff_forall_notMem.mpr fun x => Fin.elim0 x)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  | a :: l', c => by
    rw [List.sublists_cons, List.bind_eq_flatMap, List.map_flatMap, list_sum_flatMap]
    have hsplit : ∀ s ∈ l'.sublists,
        ([s, a :: s].map fun t => (-1:ℚ)^((a :: l').length - t.length) *
          (u.map fun i => c i + (t.map (A i)).sum).prod).sum =
        (-1:ℚ) * ((-1:ℚ)^(l'.length - s.length) * (u.map fun i => c i + (s.map (A i)).sum).prod) +
        ((-1:ℚ)^(l'.length - s.length) * (u.map fun i => (c i + A i a) + (s.map (A i)).sum).prod) := by
      intro s hs
      have hlen : s.length ≤ l'.length := (List.mem_sublists.mp hs).length_le
      have hsub1 : (a :: l').length - s.length = (l'.length - s.length) + 1 := by
        simp only [List.length_cons]; omega
      have hsub2 : (a :: l').length - (a :: s).length = l'.length - s.length := by
        simp only [List.length_cons]; omega
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hsub1, hsub2, pow_succ]
      have hadd : ∀ i, c i + (A i a + (s.map (A i)).sum) = (c i + A i a) + (s.map (A i)).sum := by
        intro i; ring
      simp only [hadd]
      ring
    rw [List.map_congr_left hsplit, List.sum_map_add]
    have hneg : (l'.sublists.map fun s => (-1:ℚ) * ((-1:ℚ)^(l'.length - s.length) *
          (u.map fun i => c i + (s.map (A i)).sum).prod)).sum =
        (-1:ℚ) * (l'.sublists.map fun s => (-1:ℚ)^(l'.length - s.length) *
          (u.map fun i => c i + (s.map (A i)).sum).prod).sum := by
      rw [← List.sum_map_mul_left]
    rw [hneg, cs_ryserGen_eq_finset A u l' c, cs_ryserGen_eq_finset A u l' (fun i => c i + A i a)]
    symm
    change (∑ S : Finset (Fin (l'.length + 1)), (-1:ℚ)^((l'.length + 1) - S.card) *
        (u.map fun i => c i + ∑ j ∈ S, A i ((a :: l').getD j.1 0)).prod) = _
    rw [finset_sum_fin_succ]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hcard : S.card ≤ l'.length := by
        simpa using S.card_le_univ
      have hsub : (l'.length + 1) - (S.map (Fin.succEmb l'.length)).card = (l'.length - S.card) + 1 := by
        simp only [Finset.card_map]; omega
      rw [hsub, pow_succ]
      have hget : ∀ i, (∑ j ∈ S.map (Fin.succEmb l'.length), A i ((a :: l').getD j.1 0)) =
          ∑ j ∈ S, A i (l'.getD j.1 0) := by
        intro i
        rw [Finset.sum_map]
        rfl
      simp only [hget]
      ring
    · refine Finset.sum_congr rfl fun S _ => ?_
      have hnotmem : (0 : Fin (l'.length + 1)) ∉ S.map (Fin.succEmb l'.length) := by
        simp [Fin.succ_ne_zero]
      have hsub : (l'.length + 1) - (insert (0 : Fin (l'.length + 1)) (S.map (Fin.succEmb l'.length))).card =
          l'.length - S.card := by
        rw [Finset.card_insert_of_notMem hnotmem, Finset.card_map]
        omega
      rw [hsub]
      have hget : ∀ i, c i + ∑ j ∈ insert (0 : Fin (l'.length + 1)) (S.map (Fin.succEmb l'.length)),
            A i ((a :: l').getD j.1 0) =
          (c i + A i a) + ∑ j ∈ S, A i (l'.getD j.1 0) := by
        intro i
        rw [Finset.sum_insert hnotmem, Finset.sum_map]
        change c i + (A i a + ∑ j ∈ S, A i (l'.getD j.1 0)) = _
        ring
      simp only [hget]

private theorem list_prod_eq_fin_prod (u : List ℕ) (f : ℕ → ℚ) :
    (u.map f).prod = ∏ k : Fin u.length, f (u.getD k.1 0) := by
  induction u with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Fin.prod_univ_succ]
    rw [ih]
    rfl

private theorem finset_ryser_eq_perm (n : ℕ) (M : Fin n → Fin n → ℚ) :
    (∑ S : Finset (Fin n), (-1:ℚ)^(n - S.card) * ∏ i : Fin n, ∑ j ∈ S, M i j) =
    ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M i (σ i) := by
  classical
  have h1 : ∀ S : Finset (Fin n),
      (∏ i : Fin n, ∑ j ∈ S, M i j) =
      ∑ f : Fin n → Fin n, if Finset.image f Finset.univ ⊆ S then ∏ i : Fin n, M i (f i) else 0 := by
    intro S
    have hattach : (∏ i : Fin n, ∑ j ∈ S, M i j) = ∏ i : Fin n, ∑ j : S, M i j.1 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      exact (Finset.sum_coe_sort S (M i)).symm
    rw [hattach, Fintype.prod_sum, ← Finset.sum_filter]
    refine Finset.sum_bij (fun (f : Fin n → S) _ => fun i => (f i).1) ?_ ?_ ?_ ?_
    · intro f _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact (f i).2
    · intro f₁ _ f₂ _ h
      funext i
      exact Subtype.ext (congrFun h i)
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      exact ⟨fun i => ⟨g i, hg (Finset.mem_image_of_mem g (Finset.mem_univ i))⟩, Finset.mem_univ _, rfl⟩
    · intro f _
      rfl
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ f : Fin n → Fin n,
      (∑ S : Finset (Fin n), (-1:ℚ)^(n - S.card) *
        if Finset.image f Finset.univ ⊆ S then ∏ i : Fin n, M i (f i) else 0) =
      (if Function.Surjective f then ∏ i : Fin n, M i (f i) else 0) := by
    intro f
    have hfactor : ∀ S : Finset (Fin n),
        (-1:ℚ)^(n - S.card) * (if Finset.image f Finset.univ ⊆ S then ∏ i : Fin n, M i (f i) else 0) =
        (if Finset.image f Finset.univ ⊆ S then (-1:ℚ)^(n - S.card) else 0) * (∏ i : Fin n, M i (f i)) := by
      intro S; split_ifs <;> ring
    simp_rw [hfactor, ← Finset.sum_mul, ← Finset.sum_filter]
    set T := Finset.image f Finset.univ
    have hcompl : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => T ⊆ S), (-1:ℚ)^(n - S.card)) =
        ∑ R ∈ (Finset.univ \ T).powerset, (-1:ℚ)^R.card := by
      refine Finset.sum_nbij' (fun S => Finset.univ \ S) (fun R => Finset.univ \ R) ?_ ?_ ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hS
      · intro R hR
        rw [Finset.mem_powerset] at hR
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro x hx
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ x, fun hxR => ?_⟩
        exact (Finset.mem_sdiff.mp (hR hxR)).2 hx
      · intro S _; exact Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)
      · intro R _; exact Finset.sdiff_sdiff_eq_self (Finset.subset_univ R)
      · intro S _
        congr 1
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
        simp only [Finset.card_univ, Fintype.card_fin] at h
        omega
    rw [hcompl]
    have hpow : (∑ R ∈ (Finset.univ \ T).powerset, (-1:ℚ)^R.card) =
        if Finset.univ \ T = ∅ then 1 else 0 := by
      have hbin : (∑ R ∈ (Finset.univ \ T).powerset, (-1:ℚ)^R.card) =
          ((-1:ℚ) + 1)^((Finset.univ \ T).card) := by
        rw [Finset.sum_powerset_apply_card, add_pow]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [one_pow, mul_one]
        ring
      rw [neg_add_cancel] at hbin
      rw [hbin]
      by_cases hE : Finset.univ \ T = ∅
      · simp [hE]
      · have hpos : 0 < (Finset.univ \ T).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hE)
        have hne : (Finset.univ \ T).card ≠ 0 := Nat.ne_of_gt hpos
        simp [hE, zero_pow hne]
    rw [hpow]
    have hsurj : (Finset.univ \ T = ∅) ↔ Function.Surjective f := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      constructor
      · intro h y
        have hy : y ∈ T := h (Finset.mem_univ y)
        rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
        exact ⟨x, rfl⟩
      · intro h y _
        rcases h y with ⟨x, rfl⟩
        exact Finset.mem_image_of_mem f (Finset.mem_univ x)
    by_cases hs : Function.Surjective f
    · have hE : Finset.univ \ T = ∅ := hsurj.mpr hs
      simp [hE, hs]
    · have hE : Finset.univ \ T ≠ ∅ := fun h => hs (hsurj.mp h)
      simp [hE, hs]
  simp_rw [h2, ← Finset.sum_filter]
  refine Finset.sum_nbij'
    (fun f => if hf : Function.Bijective f then Equiv.ofBijective f hf else Equiv.refl (Fin n))
    (fun σ => (σ : Fin n → Fin n)) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro σ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact σ.surjective
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hbij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hf, hf⟩
    simp only [hbij, ↓reduceDIte]
    rfl
  · intro σ _
    have hbij : Function.Bijective (σ : Fin n → Fin n) := σ.bijective
    simp only [hbij, ↓reduceDIte]
    ext x
    rfl
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hbij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hf, hf⟩
    simp only [hbij, ↓reduceDIte]
    rfl

private theorem list_map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  refine List.ext_getElem ?_ ?_
  · simp
  · intro i hi1 hi2
    simp

private theorem cs_qPer_eq_perm (A : ℕ → ℕ → ℚ) (u : List ℕ) :
    cs_qPer u.length (cs_qReciprocal u.length A u) =
    ∑ σ : Equiv.Perm (Fin u.length), ∏ i : Fin u.length, A (u.getD i.1 0) (u.getD (σ i).1 0) := by
  classical
  set n := u.length
  unfold cs_qPer cs_qStat cs_qPerms
  have hnodup : (List.range n).permutations.Nodup := List.nodup_permutations (List.range n) List.nodup_range
  rw [← List.sum_toFinset _ hnodup]
  refine Finset.sum_nbij'
    (fun g =>
      if hg : g.Perm (List.range n) then
        Equiv.ofBijective
          (fun i : Fin n => ⟨g.getD i.1 0, by
            have hlen : g.length = n := by rw [hg.length_eq, List.length_range]
            have hi : i.1 < g.length := by omega
            have hmem : g.getD i.1 0 ∈ g := by
              rw [List.getD_eq_getElem _ _ hi]
              exact List.getElem_mem hi
            exact List.mem_range.mp (hg.subset hmem)⟩)
          (by
            have hlen : g.length = n := by rw [hg.length_eq, List.length_range]
            have hnd : g.Nodup := hg.nodup_iff.mpr List.nodup_range
            have hinj : Function.Injective (fun i : Fin n => (⟨g.getD i.1 0, by
                have hi : i.1 < g.length := by omega
                have hmem : g.getD i.1 0 ∈ g := by
                  rw [List.getD_eq_getElem _ _ hi]
                  exact List.getElem_mem hi
                exact List.mem_range.mp (hg.subset hmem)⟩ : Fin n)) := by
              intro i j hij
              have hij' : g.getD i.1 0 = g.getD j.1 0 := congrArg Fin.val hij
              have hi : i.1 < g.length := by omega
              have hj : j.1 < g.length := by omega
              rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hij'
              exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij')
            exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)
      else Equiv.refl (Fin n))
    (fun σ => (List.finRange n).map fun i => (σ i).1) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro σ _
    rw [List.mem_toFinset, List.mem_permutations]
    have hperm_fin : ((List.finRange n).map σ).Perm (List.finRange n) := by
      refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map σ.injective) (List.nodup_finRange n)).mpr ?_
      intro x
      simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨σ.symm x, by simp⟩
    have hmap := hperm_fin.map Fin.val
    rw [List.map_map, list_map_val_finRange] at hmap
    exact hmap
  · intro g hg
    rw [List.mem_toFinset, List.mem_permutations] at hg
    have hlen : g.length = n := by rw [hg.length_eq, List.length_range]
    refine List.ext_getElem ?_ ?_
    · simp [hlen]
    · intro i hi1 hi2
      simp only [hg, ↓reduceDIte, List.getElem_map, List.getElem_finRange]
      change g.getD i 0 = g[i]
      exact List.getD_eq_getElem _ _ hi2
  · intro σ _
    have hperm : ((List.finRange n).map fun i => (σ i).1).Perm (List.range n) := by
      have hperm_fin : ((List.finRange n).map σ).Perm (List.finRange n) := by
        refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map σ.injective) (List.nodup_finRange n)).mpr ?_
        intro x
        simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
        exact ⟨σ.symm x, by simp⟩
      have hmap := hperm_fin.map Fin.val
      rw [List.map_map, list_map_val_finRange] at hmap
      exact hmap
    ext i
    simp only [hperm, ↓reduceDIte]
    have hi : i.1 < ((List.finRange n).map fun i => (σ i).1).length := by simp
    change ((List.finRange n).map fun i => (σ i).1).getD i.1 0 = (σ i).1
    rw [List.getD_eq_getElem _ _ hi]
    simp
  · intro g hg
    rw [List.mem_toFinset, List.mem_permutations] at hg
    have hlen : g.length = n := by rw [hg.length_eq, List.length_range]
    simp only [one_mul, cs_qMono, hlen, hg, ↓reduceDIte]
    rw [list_prod_eq_fin_prod]
    refine Finset.prod_nbij'
      (fun i : Fin (List.range n).length => ⟨i.1, lt_of_lt_of_eq i.2 List.length_range⟩)
      (fun i : Fin n => ⟨i.1, lt_of_lt_of_eq i.2 List.length_range.symm⟩) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _; exact Finset.mem_univ _
    · intro i _; exact Fin.ext rfl
    · intro i _; exact Fin.ext rfl
    · intro i _
      have hi : i.1 < n := lt_of_lt_of_eq i.2 List.length_range
      have hri : (List.range n).getD i.1 0 = i.1 := by
        rw [List.getD_eq_getElem _ _ i.2, List.getElem_range]
      have hgi : g.getD i.1 0 < n := by
        have hi' : i.1 < g.length := by omega
        have hmem : g.getD i.1 0 ∈ g := by
          rw [List.getD_eq_getElem _ _ hi']
          exact List.getElem_mem hi'
        exact List.mem_range.mp (hg.subset hmem)
      simp only [cs_qReciprocal, cs_qIdx, hri, hi, hgi, and_self, ↓reduceIte]
      rfl

private theorem cs_ryser_eq_qPer (A : ℕ → ℕ → ℚ) (u : List ℕ) :
    cs_ryserQ A u = cs_qPer u.length (cs_qReciprocal u.length A u) := by
  have h1 := cs_ryserGen_eq_finset A u u (fun _ => 0)
  simp only [zero_add] at h1
  unfold cs_ryserQ
  rw [h1]
  have h2 : (∑ S : Finset (Fin u.length), (-1:ℚ)^(u.length - S.card) *
      (u.map fun i => ∑ j ∈ S, A i (u.getD j.1 0)).prod) =
      ∑ S : Finset (Fin u.length), (-1:ℚ)^(u.length - S.card) *
      ∏ k : Fin u.length, ∑ j ∈ S, A (u.getD k.1 0) (u.getD j.1 0) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [list_prod_eq_fin_prod]
  rw [h2, finset_ryser_eq_perm, cs_qPer_eq_perm]

private def cs_convCheck (A : ℕ → ℕ → ℚ) (u : List ℕ) : Bool :=
  let admissible := (cs_listsQ 2).filter fun s => s.all fun i => u.contains i
  let convolutionQ := (admissible.map fun s =>
    let v := s.foldl (fun l i => l.erase i) u
    (-1:ℚ)^s.length * cs_qDet s.length (cs_qReciprocal s.length A s) * cs_coeffQ A v).sum
  convolutionQ == if u.isEmpty then 1 else 0

private theorem cs_len_ok : ((cs_listsQ 3).length == 27) = true := by
  decide +kernel

private theorem cs_conv_closed_ok : (cs_listsQ 3).all (cs_convCheck cs_closedQ) = true := by
  unfold cs_listsQ cs_convCheck cs_closedQ cs_qTriangle cs_qEdge cs_qId cs_qDet cs_qStat cs_qPerms
    cs_qSign cs_qMono cs_qIdx cs_qReciprocal cs_coeffQ cs_ryserQ
  try simp_rw [permutations_eq_fuel]
  decide +kernel

private theorem cs_conv_directed_ok : (cs_listsQ 3).all (cs_convCheck cs_directedQ) = true := by
  unfold cs_listsQ cs_convCheck cs_directedQ cs_qTable cs_qDet cs_qStat cs_qPerms
    cs_qSign cs_qMono cs_qIdx cs_qReciprocal cs_coeffQ cs_ryserQ
  try simp_rw [permutations_eq_fuel]
  decide +kernel

private theorem cs_all_testQ_of_conv (A : ℕ → ℕ → ℚ)
    (h : (cs_listsQ 3).all (cs_convCheck A) = true) :
    (cs_listsQ 3).all (cs_testQ A) = true := by
  rw [List.all_eq_true] at h ⊢
  intro u hu
  have hc := h u hu
  unfold cs_testQ
  have hr : (cs_ryserQ A u == cs_qPer u.length (cs_qReciprocal u.length A u)) = true :=
    beq_iff_eq.mpr (cs_ryser_eq_qPer A u)
  rw [Bool.and_eq_true]
  exact ⟨hc, hr⟩

private theorem cs_main : cs_checksQ.all id = true := by
  rw [cs_checksQ, List.all_cons, List.all_cons, List.all_cons, List.all_nil,
      id_eq, id_eq, id_eq, cs_len_ok,
      cs_all_testQ_of_conv cs_closedQ cs_conv_closed_ok,
      cs_all_testQ_of_conv cs_directedQ cs_conv_directed_ok]
  rfl

theorem companion_series_verified : companion_series :=
  cs_main

def companion_path_coefficients : Prop :=
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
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
    checksQ.all id = true

theorem companion_path_coefficients_verified : companion_path_coefficients := by
  unfold companion_path_coefficients
  try simp_rw [permutations_eq_fuel]
  decide +kernel

def companion_marked_grid : Prop :=
    let qIdx (g : List ℕ) (i : ℕ) := g.getD i 0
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
    checksQ.all id = true

theorem companion_marked_grid_verified : companion_marked_grid := by
  unfold companion_marked_grid
  try simp_rw [permutations_eq_fuel]
  decide +kernel

def companion_port_grid : Prop :=
    let qId (i j : ℕ) : ℚ := if i = j then 1 else 0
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
    checksQ.all id = true

theorem companion_port_grid_verified : companion_port_grid := by
  unfold companion_port_grid
  try simp_rw [permutations_eq_fuel]
  decide +kernel

def companion_fold_grid : Prop :=
    let qSum (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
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
    checksQ.all id = true

theorem companion_fold_grid_verified : companion_fold_grid := by
  unfold companion_fold_grid
  try simp_rw [permutations_eq_fuel]
  decide +kernel

end QuantumImmanantPetz
