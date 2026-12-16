module

public import QuantumImmanantPetz.SectorOptics

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Row expansion for the permanent. Small fixed arities keep the
minor calculations independent of enumeration of permutations. -/

def photonMinor {n : ℕ} (M : Matrix (Fin 7) (Fin 7) ℂ) (r c : Fin n → Fin 7) :=
  (M.submatrix r c).permanent

theorem photon_row {n : ℕ} (M : Matrix (Fin 7) (Fin 7) ℂ) (r c : Fin (n+2) → Fin 7) :
    photonMinor M r c =
      ∑ j : Fin (n+2), M (r 0) (c j) * photonMinor M (r ∘ Fin.succ) (c ∘ j.succAbove) := by
  rw [photonMinor,permanent_sum,← Perm.decomposeFin'.symm.sum_comp
    (term (M.submatrix r c)), Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [photonMinor,permanent_sum,mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [term,Fin.prod_univ_succ]
  rfl

theorem photon_one (M : Matrix (Fin 7) (Fin 7) ℂ) (i j : Fin 7) :
    photonMinor M ![i] ![j] = M i j := by
  rw [photonMinor,Matrix.permanent_unique]
  rfl

theorem photon_expand_2 (M : Matrix (Fin 7) (Fin 7) ℂ)
    (r0 r1 c0 c1 : Fin 7) :
    photonMinor M ![r0,r1] ![c0,c1] =
    M r0 c0 * photonMinor M ![r1] ![c1] +
    M r0 c1 * photonMinor M ![r1] ![c0] := by
  have hr : ((![r0,r1] : Fin 2 → Fin 7) ∘ Fin.succ) = ![r1] := by
    funext j
    fin_cases j
    rfl
  have h0 : ((![c0,c1] : Fin 2 → Fin 7) ∘ (0 : Fin 2).succAbove) =
      ![c1] := by
    funext j
    fin_cases j
    rfl
  have h1 : ((![c0,c1] : Fin 2 → Fin 7) ∘ (Fin.succ (0 : Fin 1)).succAbove) =
      ![c0] := by
    funext j
    fin_cases j
    rfl
  rw [photon_row,hr]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rw [h0,h1]
  rfl

theorem photon_expand_3 (M : Matrix (Fin 7) (Fin 7) ℂ)
    (r0 r1 r2 c0 c1 c2 : Fin 7) :
    photonMinor M ![r0,r1,r2] ![c0,c1,c2] =
    M r0 c0 * photonMinor M ![r1,r2] ![c1,c2] +
    (M r0 c1 * photonMinor M ![r1,r2] ![c0,c2] +
    M r0 c2 * photonMinor M ![r1,r2] ![c0,c1]) := by
  have hr : ((![r0,r1,r2] : Fin 3 → Fin 7) ∘ Fin.succ) = ![r1,r2] := by
    funext j
    fin_cases j <;> rfl
  have h0 : ((![c0,c1,c2] : Fin 3 → Fin 7) ∘ (0 : Fin 3).succAbove) =
      ![c1,c2] := by
    funext j
    fin_cases j <;> rfl
  have h1 : ((![c0,c1,c2] : Fin 3 → Fin 7) ∘ (Fin.succ (0 : Fin 2)).succAbove) =
      ![c0,c2] := by
    funext j
    fin_cases j <;> rfl
  have h2 : ((![c0,c1,c2] : Fin 3 → Fin 7) ∘ (Fin.succ (Fin.succ (0 : Fin 1))).succAbove) =
      ![c0,c1] := by
    funext j
    fin_cases j <;> rfl
  rw [photon_row,hr]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rw [h0,h1,h2]
  rfl

theorem photon_expand_4 (M : Matrix (Fin 7) (Fin 7) ℂ)
    (r0 r1 r2 r3 c0 c1 c2 c3 : Fin 7) :
    photonMinor M ![r0,r1,r2,r3] ![c0,c1,c2,c3] =
    M r0 c0 * photonMinor M ![r1,r2,r3] ![c1,c2,c3] +
    (M r0 c1 * photonMinor M ![r1,r2,r3] ![c0,c2,c3] +
    (M r0 c2 * photonMinor M ![r1,r2,r3] ![c0,c1,c3] +
    M r0 c3 * photonMinor M ![r1,r2,r3] ![c0,c1,c2])) := by
  have hr : ((![r0,r1,r2,r3] : Fin 4 → Fin 7) ∘ Fin.succ) = ![r1,r2,r3] := by
    funext j
    fin_cases j <;> rfl
  have h0 : ((![c0,c1,c2,c3] : Fin 4 → Fin 7) ∘ (0 : Fin 4).succAbove) =
      ![c1,c2,c3] := by
    funext j
    fin_cases j <;> rfl
  have h1 : ((![c0,c1,c2,c3] : Fin 4 → Fin 7) ∘ (Fin.succ (0 : Fin 3)).succAbove) =
      ![c0,c2,c3] := by
    funext j
    fin_cases j <;> rfl
  have h2 : ((![c0,c1,c2,c3] : Fin 4 → Fin 7) ∘ (Fin.succ (Fin.succ (0 : Fin 2))).succAbove) =
      ![c0,c1,c3] := by
    funext j
    fin_cases j <;> rfl
  have h3 : ((![c0,c1,c2,c3] : Fin 4 → Fin 7) ∘
      (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1)))).succAbove) =
      ![c0,c1,c2] := by
    funext j
    fin_cases j <;> rfl
  rw [photon_row,hr]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rw [h0,h1,h2,h3]
  rfl

theorem photon_expand_5 (M : Matrix (Fin 7) (Fin 7) ℂ)
    (r0 r1 r2 r3 r4 c0 c1 c2 c3 c4 : Fin 7) :
    photonMinor M ![r0,r1,r2,r3,r4] ![c0,c1,c2,c3,c4] =
    M r0 c0 * photonMinor M ![r1,r2,r3,r4] ![c1,c2,c3,c4] +
    (M r0 c1 * photonMinor M ![r1,r2,r3,r4] ![c0,c2,c3,c4] +
    (M r0 c2 * photonMinor M ![r1,r2,r3,r4] ![c0,c1,c3,c4] +
    (M r0 c3 * photonMinor M ![r1,r2,r3,r4] ![c0,c1,c2,c4] +
    M r0 c4 * photonMinor M ![r1,r2,r3,r4] ![c0,c1,c2,c3]))) := by
  have hr : ((![r0,r1,r2,r3,r4] : Fin 5 → Fin 7) ∘ Fin.succ) = ![r1,r2,r3,r4] := by
    funext j
    fin_cases j <;> rfl
  have h0 : ((![c0,c1,c2,c3,c4] : Fin 5 → Fin 7) ∘ (0 : Fin 5).succAbove) =
      ![c1,c2,c3,c4] := by
    funext j
    fin_cases j <;> rfl
  have h1 : ((![c0,c1,c2,c3,c4] : Fin 5 → Fin 7) ∘ (Fin.succ (0 : Fin 4)).succAbove) =
      ![c0,c2,c3,c4] := by
    funext j
    fin_cases j <;> rfl
  have h2 : ((![c0,c1,c2,c3,c4] : Fin 5 → Fin 7) ∘ (Fin.succ (Fin.succ (0 : Fin 3))).succAbove) =
      ![c0,c1,c3,c4] := by
    funext j
    fin_cases j <;> rfl
  have h3 : ((![c0,c1,c2,c3,c4] : Fin 5 → Fin 7) ∘
      (Fin.succ (Fin.succ (Fin.succ (0 : Fin 2)))).succAbove) =
      ![c0,c1,c2,c4] := by
    funext j
    fin_cases j <;> rfl
  have h4 : ((![c0,c1,c2,c3,c4] : Fin 5 → Fin 7) ∘
      (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))))).succAbove) =
      ![c0,c1,c2,c3] := by
    funext j
    fin_cases j <;> rfl
  rw [photon_row,hr]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rw [h0,h1,h2,h3,h4]
  rfl

theorem photon_expand_6 (M : Matrix (Fin 7) (Fin 7) ℂ)
    (r0 r1 r2 r3 r4 r5 c0 c1 c2 c3 c4 c5 : Fin 7) :
    photonMinor M ![r0,r1,r2,r3,r4,r5] ![c0,c1,c2,c3,c4,c5] =
    M r0 c0 * photonMinor M ![r1,r2,r3,r4,r5] ![c1,c2,c3,c4,c5] +
    (M r0 c1 * photonMinor M ![r1,r2,r3,r4,r5] ![c0,c2,c3,c4,c5] +
    (M r0 c2 * photonMinor M ![r1,r2,r3,r4,r5] ![c0,c1,c3,c4,c5] +
    (M r0 c3 * photonMinor M ![r1,r2,r3,r4,r5] ![c0,c1,c2,c4,c5] +
    (M r0 c4 * photonMinor M ![r1,r2,r3,r4,r5] ![c0,c1,c2,c3,c5] +
    M r0 c5 * photonMinor M ![r1,r2,r3,r4,r5] ![c0,c1,c2,c3,c4])))) := by
  have hr : ((![r0,r1,r2,r3,r4,r5] : Fin 6 → Fin 7) ∘ Fin.succ) = ![r1,r2,r3,r4,r5] := by
    funext j
    fin_cases j <;> rfl
  have h0 : ((![c0,c1,c2,c3,c4,c5] : Fin 6 → Fin 7) ∘ (0 : Fin 6).succAbove) =
      ![c1,c2,c3,c4,c5] := by
    funext j
    fin_cases j <;> rfl
  have h1 : ((![c0,c1,c2,c3,c4,c5] : Fin 6 → Fin 7) ∘ (Fin.succ (0 : Fin 5)).succAbove) =
      ![c0,c2,c3,c4,c5] := by
    funext j
    fin_cases j <;> rfl
  have h2 : ((![c0,c1,c2,c3,c4,c5] : Fin 6 → Fin 7) ∘
      (Fin.succ (Fin.succ (0 : Fin 4))).succAbove) =
      ![c0,c1,c3,c4,c5] := by
    funext j
    fin_cases j <;> rfl
  have h3 : ((![c0,c1,c2,c3,c4,c5] : Fin 6 → Fin 7) ∘
      (Fin.succ (Fin.succ (Fin.succ (0 : Fin 3)))).succAbove) =
      ![c0,c1,c2,c4,c5] := by
    funext j
    fin_cases j <;> rfl
  have h4 : ((![c0,c1,c2,c3,c4,c5] : Fin 6 → Fin 7) ∘
      (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 2))))).succAbove) =
      ![c0,c1,c2,c3,c5] := by
    funext j
    fin_cases j <;> rfl
  have h5 : ((![c0,c1,c2,c3,c4,c5] : Fin 6 → Fin 7) ∘
      (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1)))))).succAbove) =
      ![c0,c1,c2,c3,c4] := by
    funext j
    fin_cases j <;> rfl
  rw [photon_row,hr]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rw [h0,h1,h2,h3,h4,h5]
  rfl

theorem photon_expand_7 (M : Matrix (Fin 7) (Fin 7) ℂ)
    (r0 r1 r2 r3 r4 r5 r6 c0 c1 c2 c3 c4 c5 c6 : Fin 7) :
    photonMinor M ![r0,r1,r2,r3,r4,r5,r6] ![c0,c1,c2,c3,c4,c5,c6] =
    M r0 c0 * photonMinor M ![r1,r2,r3,r4,r5,r6] ![c1,c2,c3,c4,c5,c6] +
    (M r0 c1 * photonMinor M ![r1,r2,r3,r4,r5,r6] ![c0,c2,c3,c4,c5,c6] +
    (M r0 c2 * photonMinor M ![r1,r2,r3,r4,r5,r6] ![c0,c1,c3,c4,c5,c6] +
    (M r0 c3 * photonMinor M ![r1,r2,r3,r4,r5,r6] ![c0,c1,c2,c4,c5,c6] +
    (M r0 c4 * photonMinor M ![r1,r2,r3,r4,r5,r6] ![c0,c1,c2,c3,c5,c6] +
    (M r0 c5 * photonMinor M ![r1,r2,r3,r4,r5,r6] ![c0,c1,c2,c3,c4,c6] +
    M r0 c6 * photonMinor M ![r1,r2,r3,r4,r5,r6] ![c0,c1,c2,c3,c4,c5]))))) := by
  have hr : ((![r0,r1,r2,r3,r4,r5,r6] : Fin 7 → Fin 7) ∘ Fin.succ) = ![r1,r2,r3,r4,r5,r6] := by
    funext j
    fin_cases j <;> rfl
  have h0 : ((![c0,c1,c2,c3,c4,c5,c6] : Fin 7 → Fin 7) ∘ (0 : Fin 7).succAbove) =
      ![c1,c2,c3,c4,c5,c6] := by
    funext j
    fin_cases j <;> rfl
  have h1 : ((![c0,c1,c2,c3,c4,c5,c6] : Fin 7 → Fin 7) ∘ (Fin.succ (0 : Fin 6)).succAbove) =
      ![c0,c2,c3,c4,c5,c6] := by
    funext j
    fin_cases j <;> rfl
  have h2 : ((![c0,c1,c2,c3,c4,c5,c6] : Fin 7 → Fin 7) ∘
      (Fin.succ (Fin.succ (0 : Fin 5))).succAbove) =
      ![c0,c1,c3,c4,c5,c6] := by
    funext j
    fin_cases j <;> rfl
  have h3 : ((![c0,c1,c2,c3,c4,c5,c6] : Fin 7 → Fin 7) ∘
      (Fin.succ (Fin.succ (Fin.succ (0 : Fin 4)))).succAbove) =
      ![c0,c1,c2,c4,c5,c6] := by
    funext j
    fin_cases j <;> rfl
  have h4 : ((![c0,c1,c2,c3,c4,c5,c6] : Fin 7 → Fin 7) ∘
      (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 3))))).succAbove) =
      ![c0,c1,c2,c3,c5,c6] := by
    funext j
    fin_cases j <;> rfl
  have h5 : ((![c0,c1,c2,c3,c4,c5,c6] : Fin 7 → Fin 7) ∘
      (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 2)))))).succAbove) =
      ![c0,c1,c2,c3,c4,c6] := by
    funext j
    fin_cases j <;> rfl
  have h6 : ((![c0,c1,c2,c3,c4,c5,c6] : Fin 7 → Fin 7) ∘
      (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))))))).succAbove) =
      ![c0,c1,c2,c3,c4,c5] := by
    funext j
    fin_cases j <;> rfl
  rw [photon_row,hr]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  rfl

theorem photon_all (M : Matrix (Fin 7) (Fin 7) ℂ) :
    photonMinor M ![0,1,2,3,4,5,6] ![0,1,2,3,4,5,6] = M.permanent := by
  have h : (![0,1,2,3,4,5,6] : Fin 7 → Fin 7) = id := by
    funext i
    fin_cases i <;> rfl
  rw [h,photonMinor]
  rfl

end QuantumImmanantPetz
