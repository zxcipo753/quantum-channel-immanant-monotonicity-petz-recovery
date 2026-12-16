module

public import QuantumImmanantPetz.TripleIncident

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

variable {X Y J E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype J] [DecidableEq J] [Fintype E]
  {ρ : Fin 3 → Matrix X X ℂ} {V : E → Matrix Y X ℂ} {a : ℝ}
  {T : Fin 3 → Matrix Y J ℂ}

def tripleDeficit (a : ℝ) (V : E → Matrix Y X ℂ) (ρ : Fin 3 → Matrix X X ℂ) :=
  (quantumArray a (outputs V ρ)).permanent - (quantumArray a ρ).permanent

theorem marked_edge_scale (hr : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1)
    (hv : TP V) (h : a ∈ Set.Ioo (0:ℝ) 1) (hs : ∀ i, shortMap (T i))
    {i j : Fin 3} (hij : i ≠ j) :
    let σ := outputs V ρ
    transferConst a^4*(gain a V (ρ i) (ρ j)*gain a V (ρ j) (ρ i))*
      (nuclear (σ i*T i)*nuclear (σ j*T j))^3 ≤
      (localScale (transferConst a) (tripleDeficit a V ρ) (nuclear (totalColumn σ T)))^8 := by
  intro σ
  let A := quantumArray a ρ
  let B := quantumArray a σ
  have hp (l : Fin 3) : (σ l).PosSemidef := push_psd V (hr l)
  have hq (l : Fin 3) : (σ l).trace = 1 := (push_trace hv _).trans (ht l)
  have ha (l m : Fin 3) : 0 ≤ A l m := qOverlap_nonneg (hr l) (hr m) a
  have hab (l m : Fin 3) : A l m ≤ B l m := quantum_dpi (hr l) (hr m) hv h
  have hb (l m : Fin 3) : B l m ≤ 1 := qOverlap_le_one (hp l) (hp m) (hq l) (hq m) h
  have hb' (l m : Fin 3) : 0 ≤ B l m := (ha l m).trans (hab l m)
  have da (l : Fin 3) : A l l = 1 := by
    change qOverlap a (ρ l) (ρ l) = 1
    rw [qOverlap_self (hr l),ht,Complex.one_re]
  have db (l : Fin 3) : B l l = 1 := by
    change qOverlap a (σ l) (σ l) = 1
    rw [qOverlap_self (hp l),hq,Complex.one_re]
  obtain ⟨k,hik,hjk⟩ := third_index hij
  have e := edge_peak_bound ha hab hb da db hij hik hjk
  have he (l m : Fin 3) : 0 ≤ edgePeak B l m k :=
    (mul_nonneg (hb' l m) (hb' m l)).trans (le_max_left _ _)
  have hn (l : Fin 3) : nuclear (σ l*T l) ≤ 1 := by
    apply (nuclear_right _ (hs l)).trans
    rw [nuclear_square,traceSize_positive (hp l),hq,Complex.one_re]
  have hg := mul_nonneg (sub_nonneg.mpr (hab i j)) (sub_nonneg.mpr (hab j i))
  refine scale_inequality (transferConst_nonneg a) hg e.1 (nuclear_nonneg _)
    (nuclear_nonneg _) (nuclear_nonneg _) (hn i) (hn j)
    (column_bound hp hq hs a hij hik hjk) (column_bound hp hq hs a hij.symm hjk hik) ?_
  rw [ten_root (he i j),ten_root (he j i)]
  exact e.2

theorem compressed_edge (hr : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1)
    (hv : TP V) (h : a ∈ Set.Ioo (0:ℝ) 1) (hs : ∀ i, shortMap (T i))
    {Z : Matrix J J ℂ} (hz : Z.PosSemidef) {u : ℝ} (hu : 0 ≤ u)
    (he : ∀ i, (Z-columnWeight u (outputs V ρ i) (T i)).PosSemidef)
    {i j : Fin 3} (hij : i ≠ j) :
    let σ := outputs V ρ
    let M := fun l => root (σ l)*T l
    |u * (invRoot Z*invRoot Z*((M i)ᴴ*residue V (ρ i) (ρ j)*M j)).trace.re| ≤
      (localScale (transferConst a) (tripleDeficit a V ρ) (nuclear (totalColumn σ T)))^2 :=
  localized_pair (hr i) (hr j) hv h (hs i) (hs j) hz hu (he i) (he j)
    (marked_edge_scale hr ht hv h hs hij)

end QuantumImmanantPetz
