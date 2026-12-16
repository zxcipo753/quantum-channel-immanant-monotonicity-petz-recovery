module

public import QuantumImmanantPetz.TripleScale

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {i j k : Fin 3}

theorem third_index (h : i ≠ j) : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide

theorem three_sum {G : Type} [AddCommMonoid G] (f : Fin 3 → G)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ l, f l = f i + f j + f k := by
  have he : ({i,j,k} : Finset (Fin 3)) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [hij,hik,hjk]
  rw [← he,sum_insert (by simp [hij,hik]),sum_insert (by simp [hjk]),sum_singleton,add_assoc]

def readTriple (M : Matrix (Fin 3) (Fin 3) ℝ) (i j k : Fin 3) :=
  triple (M i j) (M j i) (M j k) (M k j) (M k i) (M i k)

theorem read_permanent (M : Matrix (Fin 3) (Fin 3) ℝ) (hd : ∀ l, M l l = 1)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (readTriple M i j k).permanent = M.permanent := by
  rw [readTriple,triple_sum,perm_three,hd,hd,hd]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl|rfl|rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl|rfl|rfl <;>
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl|rfl|rfl <;>
    first | exact (hij rfl).elim | exact (hik rfl).elim | exact (hjk rfl).elim | ring

def edgePeak (B : Matrix (Fin 3) (Fin 3) ℝ) (i j k : Fin 3) :=
  max (B i j*B j i) (B i k*B k i)

theorem edge_peak_bound {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (ha : ∀ l m, 0 ≤ A l m) (hab : ∀ l m, A l m ≤ B l m) (hb : ∀ l m, B l m ≤ 1)
    (da : ∀ l, A l l = 1) (db : ∀ l, B l l = 1)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let g := (B i j-A i j)*(B j i-A j i)
    let d := B.permanent-A.permanent
    g ≤ d ∧ g*edgePeak B i j k*edgePeak B j i k ≤ d^2 := by
  intro g d
  have sqb (p q : Fin 3) : B p q * B q p ≤ 1 :=
    (mul_le_of_le_one_right ((ha p q).trans (hab p q)) (hb q p)).trans (hb p q)
  refine ⟨?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (sub_le_self _ (ha j i))
      (sub_nonneg.mpr (hab i j))).trans ((gap_times_reverse ha hab i j).trans
        (pair_le_loss ha hab da db hij))
  · have he := incident_bound (ha i j) (ha j i) (ha j k) (ha k j) (ha k i) (ha i k)
      (hab i j) (hab j i) (hab j k) (hab k j) (hab k i) (hab i k)
      (sqb i j) (sqb j k) (sqb k i)
    unfold d edgePeak
    rw [← read_permanent B db hij hik hjk,← read_permanent A da hij hik hjk,
      mul_comm (B i k) (B k i),mul_comm (B j i) (B i j)]
    exact he

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

def totalColumn (σ : Fin 3 → Matrix X X ℂ) (T : Fin 3 → Matrix X J ℂ) :=
  ∑ i, σ i*T i

theorem column_bound {σ : Fin 3 → Matrix X X ℂ} {T : Fin 3 → Matrix X J ℂ}
    (hp : ∀ l, (σ l).PosSemidef) (ht : ∀ l, (σ l).trace = 1) (hs : ∀ l, shortMap (T l))
    (a : ℝ) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let B := quantumArray a σ
    let t := edgePeak B i j k ^ (1/10:ℝ)
    nuclear (σ i*T i) ≤ nuclear (totalColumn σ T) + 6*t^2 := by
  intro B t
  have hm : 0 ≤ edgePeak B i j k := (mul_nonneg (qOverlap_nonneg (hp i) (hp j) a)
    (qOverlap_nonneg (hp j) (hp i) a)).trans (le_max_left _ _)
  have h₂ : B i k * B k i ≤ edgePeak B i j k := le_max_right _ _
  rw [totalColumn,three_sum _ hij hik hjk]
  exact cancel_three (hp i) (hp j) (hp k) (by rw [ht,Complex.one_re]) (by rw [ht,Complex.one_re])
    (show 0 ≤ t by unfold t; positivity)
    (midpoint_tenth (hp i) (hp j) (a := a) (show B i j*B j i ≤ edgePeak B i j k from
      le_max_left _ _)) (midpoint_tenth (hp i) (hp k) (a := a) h₂) (hs i) (hs j) (hs k)

end QuantumImmanantPetz
