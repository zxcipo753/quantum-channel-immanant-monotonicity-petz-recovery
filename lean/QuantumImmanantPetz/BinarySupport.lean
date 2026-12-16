module

public import QuantumImmanantPetz.SharedSector

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

/-! Every universally decreasing real character statistic must
occur on a binary alphabet. The same channel works for every power
strictly between zero and one. -/

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Nonempty D] {H : Subgroup (Perm I)} {U : H →* unitary (Matrix D D ℂ)}
    {v : I → I} {a b c : I} {t : ℝ}

theorem power_pair (hu : irreducible U) (P : Matrix I I ℝ) (t : ℝ) :
    (wordPair (sector U (word (powerRows P t))) (sector U (word (powerRows P (1-t))))).re =
    ((Fintype.card D : ℝ)^2/(Fintype.card H : ℝ))*polynomial (charReal U) (overlaps t P) := by
  have he (i j : I) : innerArray (powerRows P t) (powerRows P (1-t)) i j =
      (overlaps t P i j : ℂ) := by
    simp only [innerArray,powerRows,overlaps,Matrix.of_apply,overlap,ker,Complex.star_def,
      Complex.conj_ofReal,Complex.ofReal_sum,Complex.ofReal_mul]
  have hm (g : H) : term (innerArray (powerRows P t) (powerRows P (1-t))) g.val =
      ((term (overlaps t P) g.val : ℝ) : ℂ) := by
    simp only [term,he,Complex.ofReal_prod]
  rw [sector_identity hu]
  simp_rw [hm]
  have hf : sectorFactor H D = (↑((Fintype.card D : ℝ)^2/(Fintype.card H : ℝ)) : ℂ) := by
    rw [sectorFactor,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_natCast]
  rw [hf,Complex.re_ofReal_mul]
  exact congrArg (_ * ·) (statistic_re (character U) (overlaps t P))

theorem shared_strict_gain (hu : irreducible U) (hv : seen U v) (hm : minimalLetter U v c)
    (ha : a ∈ letters v) (hb : b ∈ letters v) (hc : c ∈ letters v)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    polynomial (charReal U) (overlaps t (splitInput a b c v)) <
      polynomial (charReal U) (overlaps t (splitInput a b c v * sharedChannel a b c)) := by
  have h₁ : 0 < (Fintype.card D : ℝ)^2/(Fintype.card H : ℝ) := by positivity
  apply lt_of_mul_lt_mul_left _ h₁.le
  rw [← power_pair hu,← power_pair hu,before_zero hu hm ha hb hc hab hac hbc ht.1,
    after_image hu hm ha hb hc hab hac hbc ht.1,
    after_image hu hm ha hb hc hab hac hbc (sub_pos.mpr ht.2)]
  let R := sector U (word (sharedLetter a b c ∘ v))
  have he : R v = sector U (basisWord v) v := by
    unfold R
    rw [sector,sector]
    exact congrArg (_ * ·) (sum_congr rfl fun g _ => by rw [shared_triangular hac hbc])
  have hp : 0 < ∑ w, Complex.normSq (R w) := by
    apply lt_of_lt_of_le _ (single_le_sum (f := fun w => Complex.normSq (R w))
      (fun w _ => Complex.normSq_nonneg _) (mem_univ v))
    rw [he]
    exact Complex.normSq_pos.mpr hv
  have hpair (s r : ℝ) : (wordPair ((s:ℂ) • R) ((r:ℂ) • R)).re =
      s*r*∑ w, Complex.normSq (R w) := by
    have e : wordPair ((s:ℂ) • R) ((r:ℂ) • R) = (↑(s*r):ℂ) * wordPair R R := by
      rw [wordPair,wordPair,mul_sum,Complex.ofReal_mul]
      refine sum_congr rfl fun w _ => ?_
      rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,star_mul,
        Complex.star_def,Complex.conj_ofReal]
      ring
    rw [e,word_norm,Complex.re_ofReal_mul,Complex.ofReal_re]
  rw [hpair]
  have z (f : (I → I) → ℂ) : wordPair 0 f = 0 := by simp [wordPair]
  rw [z,Complex.zero_re]
  exact mul_pos (shared_product_pos hac hbc v ht) hp

theorem binary_support (hu : irreducible U) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (h : classicalDecreasing t (charReal U)) :
    ∃ v : I → I, seen U v ∧ (letters v).card ≤ 2 := by
  rcases sparse_word U with e|⟨v,a,b,c,hv,hm,ha,hb,hc,hab,hac,hbc⟩
  · exact e
  exact ((shared_strict_gain hu hv hm ha hb hc hab hac hbc ht).not_ge
    (h I I _ _ (split_law a b c v) (shared_law a b c))).elim

end QuantumImmanantPetz
