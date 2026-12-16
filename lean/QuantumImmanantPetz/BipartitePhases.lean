module

public import QuantumImmanantPetz.Wick

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! With unit phase on every observed edge, the negative-sign test
reduces to two-colorability. A repeated vertex splits a closed walk
into two shorter closed walks. The simple case uses its cyclic list. -/

open Equiv.Perm

variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I)

def graphPhases : Matrix I I ℂ := Matrix.of fun i j => if G.Adj i j then 1 else 0

theorem coloring_sign (h : G.IsBipartite) (c : Perm I) (hc : ∀ i ∈ c.support, G.Adj i (c i)) :
    (-1:ℝ) ^ c.support.card = 1 := by
  obtain ⟨f⟩ := h
  let s := fun i => if f i = 0 then (1:ℝ) else -1
  have hn : ∏ i, s i ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => by unfold s; split <;> norm_num
  have he (i : I) : s (c i) = (if i ∈ c.support then (-1:ℝ) else 1) * s i := by
    by_cases hi : i ∈ c.support
    · have hne := f.valid (hc i hi)
      rw [ite_eq_left hi]
      have h : ∀ x y : Fin 2, x ≠ y → (if y = 0 then (1:ℝ) else -1) =
          -1 * (if x = 0 then 1 else -1) := by
        intro x y
        fin_cases x <;> fin_cases y <;> norm_num
      exact h _ _ hne
    · have heq : c i = i := not_ne_iff.mp (mt mem_support.mpr hi)
      rw [ite_eq_right hi,heq,one_mul]
  have k := Equiv.prod_comp c s
  simp_rw [he] at k
  rw [prod_mul_distrib,Finset.prod_ite_mem _ _ (fun _ => (-1:ℝ)),univ_inter,prod_const] at k
  exact mul_right_cancel₀ hn (k.trans (one_mul _).symm)

theorem graph_phase_of_coloring (h : G.IsBipartite) : phaseCondition (-1) (graphPhases G) := by
  intro c _ _
  by_cases he : ∀ i ∈ c.support, G.Adj i (c i)
  · have hp : ∏ i ∈ c.support, graphPhases G i (c i) = 1 :=
      prod_eq_one fun i hi => ite_eq_left (he i hi)
    rw [cycleCoefficient,coloring_sign G h c he,hp,Complex.one_re,one_mul]
    exact zero_le_one
  · push Not at he
    obtain ⟨i,hi,hf⟩ := he
    have hp : graphPhases G i (c i) = 0 := ite_eq_right hf
    rw [cycleCoefficient,prod_eq_zero hi hp,Complex.zero_re,mul_zero]

theorem distinct_loop_even (h : phaseCondition (-1) (graphPhases G)) {n : ℕ}
    (hn : 3 ≤ n) (f : ℕ → I) (hc : f n = f 0) (ha : ∀ i < n, G.Adj (f i) (f (i+1)))
    (hi : ∀ i < n, ∀ j < n, i < j → f i ≠ f j) : Even n := by
  let l := List.ofFn (fun i : Fin n => f i.val)
  have hl : l.length = n := List.length_ofFn
  have hnd : l.Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j e
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hlt|he|hgt
    · exact (hi i i.isLt j j.isLt hlt e).elim
    · exact he
    · exact (hi j j.isLt i i.isLt hgt e.symm).elim
  have he : l.formPerm.support = l.toFinset :=
    List.support_formPerm_of_nodup l hnd (by
      intro x hx
      rw [hx,List.length_singleton] at hl
      omega)
  have hk : l.formPerm.support.card = n := by rw [he,List.toFinset_card_of_nodup hnd,hl]
  have hp : ∏ i ∈ l.formPerm.support, graphPhases G i (l.formPerm i) = 1 := by
    apply prod_eq_one
    intro i hmem
    rw [he,List.mem_toFinset] at hmem
    obtain ⟨k,hk',rfl⟩ := List.getElem_of_mem hmem
    rw [List.formPerm_apply_getElem l hnd k hk']
    apply ite_eq_left
    have ef (j : ℕ) (hj : j < l.length) : l[j] = f j := by simp only [l,List.getElem_ofFn]
    rw [ef,ef]
    have k₀ : k < n := by omega
    rw [hl]
    rcases lt_or_eq_of_le (Nat.succ_le_iff.mpr k₀) with hlt|heq
    · rw [Nat.mod_eq_of_lt hlt]
      exact ha k k₀
    · have e := ha k k₀
      have heq' : k + 1 = n := heq
      rw [heq',Nat.mod_self,← hc,← heq']
      exact e
  have hz := h l.formPerm (List.isCycle_formPerm hnd (by omega)) (by omega)
  rw [cycleCoefficient,hp,hk,Complex.one_re,mul_one] at hz
  by_contra hodd
  rw [(Nat.not_even_iff_odd.mp hodd).neg_one_pow] at hz
  norm_num at hz

theorem graph_loop_even (h : phaseCondition (-1) (graphPhases G)) (n : ℕ)
    (f : ℕ → I) (hc : f n = f 0) (ha : ∀ i < n, G.Adj (f i) (f (i+1))) : Even n := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hn : 3 ≤ n
    · by_cases hi : ∀ i < n, ∀ j < n, i < j → f i ≠ f j
      · exact distinct_loop_even G h hn f hc ha hi
      push Not at hi
      obtain ⟨i,hi,j,hj,hij,he⟩ := hi
      let a := fun k => f (i+k)
      let b := fun k => if k < i then f k else f (j+(k-i))
      have ea : a (j-i) = a 0 := by unfold a; rw [Nat.add_sub_of_le hij.le,add_zero,he]
      have ha' (k : ℕ) (hk : k < j-i) : G.Adj (a k) (a (k+1)) := by
        unfold a
        rw [← add_assoc]
        exact ha _ (by omega)
      have h₀ (k : ℕ) (hk : k ≤ i) : b k = f k := by
        rcases hk.eq_or_lt with rfl|hlt
        · unfold b
          rw [ite_eq_right (lt_irrefl _),Nat.sub_self,add_zero,he]
        · exact ite_eq_left hlt
      have eb : b (n-(j-i)) = b 0 := by
        rw [h₀ 0 (Nat.zero_le _)]
        unfold b
        rw [ite_eq_right (by omega : ¬ n-(j-i) < i),
          show j+(n-(j-i)-i) = n by omega,hc]
      have hb' (k : ℕ) (hk : k < n-(j-i)) : G.Adj (b k) (b (k+1)) := by
        rcases lt_or_ge k i with hlt|hge
        · rw [h₀ k hlt.le,h₀ (k+1) hlt]
          exact ha _ (by omega)
        · unfold b
          rw [ite_eq_right (not_lt.mpr hge),ite_eq_right (by omega : ¬ k+1 < i),
            show j+(k+1-i) = j+(k-i)+1 by omega]
          exact ha _ (by omega)
      have e := (ih (j-i) (by omega) a ea ha').add (ih (n-(j-i)) (by omega) b eb hb')
      rwa [Nat.add_sub_of_le (by omega : j-i ≤ n)] at e
    · have h₁ : n ≠ 1 := by
        intro he
        subst n
        exact (ha 0 (by decide)).ne hc.symm
      rw [Nat.even_iff]
      omega

theorem graph_negative_iff :
    phaseCondition (-1) (graphPhases G) ↔ G.IsBipartite := by
  refine ⟨fun h => ?_,graph_phase_of_coloring G⟩
  apply SimpleGraph.two_colorable_iff_forall_loop_even.mpr
  intro i w
  exact graph_loop_even G h w.length w.getVert (w.getVert_length.trans w.getVert_zero.symm)
    fun _ hk => w.adj_getVert_succ hk

end QuantumImmanantPetz
