/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import BayesianNetworks.Network

/-!
# Weighing evidence

The likelihood ratio of an event `E` for `H` against `H'` is `P(E | H) / P(E | H')`. By Bayes' rule
it is the factor by which `E` changes the odds of `H` against `H'`.

* `posterior_odds`: the odds after `E` are the odds before `E` times the likelihood ratio.
* `Network.likelihoodRatio_reports`: if a hypothesis variable is the only parent of each of several
  reports, then their likelihood ratios multiply.
* `likelihoodRatio_copies`: reports that all repeat one source have together the likelihood ratio of
  that source.
* `likelihoodRatio_copies_ne_prod`: so multiplying the ratios of two or more such copies gives a
  wrong result, unless the source is irrelevant or excluded by one of the hypotheses.

Division by zero gives zero in Lean. The theorems say where that matters.

## References

* I. J. Good, *Probability and the Weighing of Evidence*, Griffin, 1950
* J. Pearl, *Probabilistic Reasoning in Intelligent Systems*, Morgan Kaufmann, 1988, chapter 2
-/

@[expose] public section

namespace BayesianNetworks

section General

variable {Ω R : Type*} [Fintype Ω] [Field R]

/-- The likelihood ratio of `E` for `H` against `H'`. If `P(E | H') = 0`, or if one of the two
hypotheses has probability zero, then it is zero by convention. -/
def likelihoodRatio (p : Ω → R) (E H H' : Ω → Prop) [DecidablePred E] [DecidablePred H]
    [DecidablePred H'] : R :=
  condProb p E H / condProb p E H'

variable {p : Ω → R} {E F H H' : Ω → Prop} [DecidablePred E] [DecidablePred F] [DecidablePred H]
  [DecidablePred H']

/-- The probability of an event depends only on the outcomes of nonzero weight. -/
theorem prob_congr_of_ne_zero (h : ∀ ω, p ω ≠ 0 → (E ω ↔ F ω)) : prob p E = prob p F := by
  simp only [prob_eq_sum_ite]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : p ω = 0
  · simp [hω]
  · simp [h ω hω]

/-- A conditional probability depends only on the outcomes of nonzero weight. -/
theorem condProb_congr_of_ne_zero (h : ∀ ω, p ω ≠ 0 → (E ω ↔ F ω)) :
    condProb p E H = condProb p F H := by
  unfold condProb
  rw [prob_congr_of_ne_zero fun ω hω => and_congr_left fun _ => h ω hω]

/-- Two pieces of evidence that differ only on outcomes of weight zero have the same likelihood
ratio. -/
theorem likelihoodRatio_congr (h : ∀ ω, p ω ≠ 0 → (E ω ↔ F ω)) :
    likelihoodRatio p E H H' = likelihoodRatio p F H H' := by
  unfold likelihoodRatio
  rw [condProb_congr_of_ne_zero h, condProb_congr_of_ne_zero h]

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- Bayes' rule in the form of odds: evidence multiplies the odds by its likelihood ratio. This
holds without exception. If `P(E)`, `P(H)` or `P(H')` is zero then both sides are zero. -/
theorem posterior_odds (hp : 0 ≤ p) : condProb p H E / condProb p H' E =
    prob p H / prob p H' * likelihoodRatio p E H H' := by
  have h1 : prob p (fun ω => H ω ∧ E ω) = condProb p E H * prob p H := by
    rw [condProb_mul hp]; exact prob_congr fun _ => and_comm
  have h2 : prob p (fun ω => H' ω ∧ E ω) = condProb p E H' * prob p H' := by
    rw [condProb_mul hp]; exact prob_congr fun _ => and_comm
  by_cases hE : prob p E = 0
  · have : condProb p E H = 0 := by
      rw [condProb, prob_eq_zero_of_imp hp (fun _ h => h.1) hE, zero_div]
    simp [condProb_eq_zero_of_prob_eq_zero hE, likelihoodRatio, this]
  · rw [condProb, condProb, div_div_div_cancel_right₀ hE, h1, h2, likelihoodRatio,
      mul_div_mul_comm, mul_comm]

end General

section Variables

variable {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]
  [∀ v, DecidableEq (α v)] {R : Type*} [Field R]

section Copies

variable [DecidableEq V] {p : (∀ v, α v) → R} {H H' : (∀ v, α v) → Prop} [DecidablePred H]
  [DecidablePred H'] {x : ∀ v, α v} {s : V} {T : Finset V}

/-- Reports that repeat one source. Suppose that, except on outcomes of weight zero, each report in
`T` has its value in `x` exactly if the source `s` has its value in `x`. Then all reports together
have the likelihood ratio of the source. -/
theorem likelihoodRatio_copies (hT : T.Nonempty)
    (hcopy : ∀ r ∈ T, ∀ y, p y ≠ 0 → (y r = x r ↔ y s = x s)) :
    likelihoodRatio p (Agree T x) H H' = likelihoodRatio p (fun y => y s = x s) H H' :=
  likelihoodRatio_congr fun y hy =>
    ⟨fun h => let ⟨r, hr⟩ := hT; (hcopy r hr y hy).mp (h r hr),
      fun h r hr => (hcopy r hr y hy).mpr h⟩

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- For two or more copies of one source, the product of the likelihood ratios is not the likelihood
ratio of the reports together, unless the ratio of the source is zero or one. -/
theorem likelihoodRatio_copies_ne_prod (hp : 0 ≤ p) (hT : 1 < T.card)
    (hcopy : ∀ r ∈ T, ∀ y, p y ≠ 0 → (y r = x r ↔ y s = x s))
    (h0 : likelihoodRatio p (fun y => y s = x s) H H' ≠ 0)
    (h1 : likelihoodRatio p (fun y => y s = x s) H H' ≠ 1) :
    likelihoodRatio p (Agree T x) H H' ≠
      ∏ r ∈ T, likelihoodRatio p (fun y => y r = x r) H H' := by
  rw [likelihoodRatio_copies (Finset.card_pos.mp (by omega)) hcopy,
    Finset.prod_congr rfl fun r hr => likelihoodRatio_congr (hcopy r hr), Finset.prod_const]
  have hpos : 0 ≤ likelihoodRatio p (fun y => y s = x s) H H' :=
    div_nonneg (div_nonneg (prob_nonneg hp) (prob_nonneg hp))
      (div_nonneg (prob_nonneg hp) (prob_nonneg hp))
  intro h
  obtain ⟨n, hn⟩ : ∃ n, T.card = n + 2 := ⟨T.card - 2, by omega⟩
  rw [hn, pow_succ, eq_comm, mul_eq_right₀ h0] at h
  exact h1 ((pow_eq_one_iff_of_nonneg hpos n.succ_ne_zero).mp h)

end Copies

namespace Network

variable [DecidableEq V] [LinearOrder R] {N : Network α R} {h : V}
  {T : Finset V}

private theorem prob_hypothesis (hh : ∀ u, ¬ N.graph.Adj u h) (x : ∀ v, α v) :
    prob N.joint (fun y => y h = x h) = N.factor h x := by
  have := N.prob_agree (W := {h}) (fun u v huv hv => by
    obtain rfl : v = h := by simpa using hv
    exact (hh u huv).elim) x
  rw [Finset.prod_singleton] at this
  rw [← this]
  exact prob_congr fun y => agree_singleton.symm

/-- Reports whose only parent is the hypothesis variable `h` are independent given the hypothesis:
the probability of the reports in `x`, given the value of `h` in `x`, is the product of their table
entries. -/
theorem condProb_reports (hh : ∀ u, ¬ N.graph.Adj u h) (hT : ∀ r ∈ T, ∀ u, N.graph.Adj u r ↔ u = h)
    (x : ∀ v, α v) (h0 : prob N.joint (fun y => y h = x h) ≠ 0) :
    condProb N.joint (Agree T x) (fun y => y h = x h) = ∏ r ∈ T, N.factor r x := by
  have hhT : h ∉ T := fun hm => hh h ((hT h hm h).mpr rfl)
  have hW : IsAncestral N.graph (insert h T : Finset V) := by
    intro u v huv hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact (hh u huv).elim
    · exact Finset.mem_insert.mpr (.inl ((hT v hv u).mp huv))
  rw [condProb, div_eq_iff h0, prob_hypothesis hh, mul_comm,
    ← Finset.prod_insert (f := fun r => N.factor r x) hhT,
    ← N.prob_agree hW]
  exact prob_congr fun y => by rw [agree_insert, and_comm]

/-- The likelihood ratios of independent reports multiply. The reports in `T` have the hypothesis
variable `h` as their only parent, `h` has no parents, and both values `a` and `a'` of `h` have
positive probability. If one of the reports is impossible given `a'` then both sides are zero by
convention. -/
theorem likelihoodRatio_reports (hh : ∀ u, ¬ N.graph.Adj u h)
    (hT : ∀ r ∈ T, ∀ u, N.graph.Adj u r ↔ u = h) (x : ∀ v, α v) {a a' : α h}
    (ha : prob N.joint (fun y => y h = a) ≠ 0) (ha' : prob N.joint (fun y => y h = a') ≠ 0) :
    likelihoodRatio N.joint (Agree T x) (fun y => y h = a) (fun y => y h = a') =
      ∏ r ∈ T, likelihoodRatio N.joint (fun y => y r = x r) (fun y => y h = a)
        (fun y => y h = a') := by
  have key (a : α h) (ha : prob N.joint (fun y => y h = a) ≠ 0) (U : Finset V) (hU : U ⊆ T) :
      condProb N.joint (Agree U x) (fun y => y h = a) =
        ∏ r ∈ U, N.factor r (Function.update x h a) := by
    have := N.condProb_reports (T := U) hh (fun r hr => hT r (hU hr)) (Function.update x h a)
      (by simpa using ha)
    rw [← this]
    simp only [Function.update_self]
    refine condProb_congr_of_ne_zero fun y _ => forall₂_congr fun r hr => ?_
    rw [Function.update_of_ne]
    rintro rfl
    exact hh r ((hT r (hU hr) r).mpr rfl)
  have single (a : α h) (ha : prob N.joint (fun y => y h = a) ≠ 0) (r : V) (hr : r ∈ T) :
      condProb N.joint (fun y => y r = x r) (fun y => y h = a) =
        N.factor r (Function.update x h a) := by
    rw [← Finset.prod_singleton (fun r => N.factor r (Function.update x h a)) r,
      ← key a ha {r} (by simpa using hr)]
    exact condProb_congr_of_ne_zero fun y _ => agree_singleton.symm
  unfold likelihoodRatio
  rw [key a ha T subset_rfl, key a' ha' T subset_rfl, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun r hr => by rw [single a ha r hr, single a' ha' r hr]

end Network

end Variables

end BayesianNetworks
