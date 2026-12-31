/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import BayesianNetworks.Graph
public import BayesianNetworks.Probability
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Bayesian networks

A Bayesian network over a finite family of finite variables is a directed acyclic graph with a
conditional probability table for each variable: for all values of its parents, a probability
distribution on its own values. The joint weight of an assignment is the product of the table
entries.

* `Network.prob_agree`: the values on an ancestral set have as probability the product of the table
  entries of that set.
* `Network.isDistribution_joint`: the joint weights form a probability distribution.
* `Network.condIndep_of_dSeparated`: d-separation is sound. If `S` d-separates `A` from `B` in the
  graph then `A` and `B` are independent given `S`.

That the tables are conditional probabilities of the joint distribution, and that a distribution
with the Markov properties of a graph comes from a network, is in `BayesianNetworks.Markov`.

## References

* J. Pearl, *Probabilistic Reasoning in Intelligent Systems*, Morgan Kaufmann, 1988, chapter 3
* T. Verma and J. Pearl, *Causal networks: semantics and expressiveness*, Conference on Uncertainty
  in Artificial Intelligence (1988)
* S. L. Lauritzen, A. P. Dawid, B. N. Larsen and H.-G. Leimer, *Independence properties of directed
  Markov fields*, Networks 20 (1990)
-/

@[expose] public section

namespace BayesianNetworks

open Relation

variable {V : Type*} {α : V → Type*} [∀ v, Fintype (α v)]
  {R : Type*} [Field R] [LinearOrder R]

variable (α R) in
/-- A Bayesian network with variables `V`, values `α v` and probabilities in `R`. -/
structure Network where
  /-- An edge `u → v` makes `u` a parent of `v`. -/
  graph : Digraph V
  /-- The graph has no directed cycle; see `wellFounded_adj_iff`. -/
  acyclic : WellFounded graph.Adj
  /-- The probability of a value of `v`, given values of the parents of `v`. -/
  table : (v : V) → (∀ u : {u // graph.Adj u v}, α u) → α v → R
  /-- Probabilities are not negative. -/
  table_nonneg : ∀ v parents a, 0 ≤ table v parents a
  /-- For given values of the parents, the probabilities add up to one. -/
  table_sum : ∀ v parents, ∑ a, table v parents a = 1

namespace Network

variable (N : Network α R) in
/-- The table entry of the variable `v` for the values in `x`. -/
def factor (v : V) (x : ∀ v, α v) : R :=
  N.table v (fun u => x u) (x v)

variable {N : Network α R}

/-- No table entry is negative. -/
theorem factor_nonneg (v : V) (x : ∀ v, α v) : 0 ≤ N.factor v x :=
  N.table_nonneg _ _ _

/-- The table entry of `v` depends only on the values of `v` and of its parents. -/
theorem factor_congr {v : V} {x y : ∀ v, α v} (h : x v = y v)
    (h' : ∀ u, N.graph.Adj u v → x u = y u) : N.factor v x = N.factor v y := by
  have : (fun u : {u // N.graph.Adj u v} => x u) =
      fun u : {u // N.graph.Adj u v} => y u := funext fun u => h' u u.2
  unfold factor
  rw [this, h]

variable [DecidableEq V]

private theorem factor_update {v w : V} (x : ∀ v, α v) (a : α w) (hv : v ≠ w)
    (h : ¬ N.graph.Adj w v) : N.factor v (Function.update x w a) = N.factor v x :=
  factor_congr (by simp [hv]) fun u hu => by
    have : u ≠ w := fun h' => h (h' ▸ hu)
    simp [this]

private theorem sum_factor_update (v : V) (x : ∀ v, α v) :
    ∑ a, N.factor v (Function.update x v a) = 1 := by
  rw [← N.table_sum v fun u => x u]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : (fun u : {u // N.graph.Adj u v} => Function.update x v a u) =
      fun u : {u // N.graph.Adj u v} => x u :=
    funext fun u => by
      have : u.1 ≠ v := fun h => not_adj_of_reaches N.acyclic .refl (by simpa [h] using u.2)
      simp [this]
  unfold factor
  rw [this, Function.update_self]

variable [Fintype V]

variable (N : Network α R) in
/-- The joint weight of an assignment: the product of its table entries. -/
def joint (x : ∀ v, α v) : R :=
  ∏ v, N.factor v x

omit [DecidableEq V] in
/-- No joint weight is negative. -/
theorem joint_nonneg [IsStrictOrderedRing R] : 0 ≤ N.joint := fun x =>
  Finset.prod_nonneg fun v _ => factor_nonneg v x

variable [∀ v, DecidableEq (α v)]

/-- The probability of given values on an ancestral set is the product of the table entries of that
set. -/
theorem prob_agree {W : Finset V} (hW : IsAncestral N.graph (W : Set V)) (x : ∀ v, α v) :
    prob N.joint (Agree W x) = ∏ v ∈ W, N.factor v x := by
  induction hn : (Finset.univ \ W).card generalizing W x with
  | zero =>
    obtain rfl : W = Finset.univ := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hn
      exact Finset.univ_subset_iff.mp hn
    rw [prob_congr fun y => agree_univ, prob_eq_sum_ite, Finset.sum_ite_eq']
    simp [joint]
  | succ n ih =>
    have hne : ({v | v ∉ W} : Set V).Nonempty := by
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (hn ▸ n.succ_pos : 0 < (Finset.univ \ W).card)
      exact ⟨v, (Finset.mem_sdiff.mp hv).2⟩
    obtain ⟨v, hv, hmin⟩ := N.acyclic.has_min _ hne
    have hv : v ∉ W := hv
    have hpar : ∀ u, N.graph.Adj u v → u ∈ W := fun u hu => by_contra fun h => hmin u h hu
    have hW' : IsAncestral N.graph (insert v W : Finset V) := by
      intro u w huw hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Finset.mem_insert_of_mem (hpar u huw)
      · exact Finset.mem_insert_of_mem (hW huw hw)
    have hcard : (Finset.univ \ insert v W).card = n := by
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem (by simpa using hv), hn]
      rfl
    have step (a : α v) : prob N.joint (fun y => Agree W x y ∧ y v = a) =
        N.factor v (Function.update x v a) * ∏ w ∈ W, N.factor w x := by
      rw [← Finset.prod_congr rfl fun w hw => factor_update (N := N) x a
        (ne_of_mem_of_not_mem hw hv) fun h => hv (hW h hw),
        ← Finset.prod_insert (f := fun w => N.factor w (Function.update x v a)) hv,
        ← ih hW' _ hcard]
      refine prob_congr fun y => ?_
      rw [agree_insert, Function.update_self, and_comm]
      refine and_congr_right fun _ => forall₂_congr fun w hw => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hw hv)]
    rw [← sum_prob_and_eq fun y => y v, Finset.sum_congr rfl fun a _ => step a, ← Finset.sum_mul,
      sum_factor_update, one_mul]

variable [IsStrictOrderedRing R]

/-- The joint weights of a network form a probability distribution. -/
theorem isDistribution_joint : IsDistribution N.joint := by
  refine ⟨joint_nonneg, ?_⟩
  have hα (v : V) : Nonempty (α v) ∨ IsEmpty (∀ u : {u // N.graph.Adj u v}, α u) := by
    by_contra! h
    obtain ⟨h, ⟨x⟩⟩ := h
    have := N.table_sum v x
    simp at this
  have : Nonempty (∀ v, α v) := by
    rw [Classical.nonempty_pi]
    intro v
    induction v using N.acyclic.induction with
    | _ v ih => exact (hα v).resolve_right fun h => h.false fun u => (ih u u.2).some
  obtain ⟨x⟩ := this
  have h := N.prob_agree (W := ∅) (by intro _ _ _ h; simp at h) x
  rw [prob_congr fun y => iff_true_intro agree_empty, prob_true] at h
  simpa using h

/-- d-separation is sound: if `S` d-separates `A` from `B` in the graph of the network, then `A` and
`B` are independent given `S`. -/
theorem condIndep_of_dSeparated {A B S : Finset V} (h : DSeparated N.graph (A : Set V) B S) :
    CondIndep N.joint A B S := by
  classical
  have hm := h.moralSeparated N.acyclic
  set W : Set V := ancestors N.graph (A ∪ B ∪ S : Set V) with hWdef
  have hWanc : IsAncestral N.graph W := isAncestral_ancestors
  have hAW : ∀ a ∈ A, a ∈ W := fun a ha => subset_ancestors (.inl (.inl ha))
  have hBW : ∀ b ∈ B, b ∈ W := fun b hb => subset_ancestors (.inl (.inr hb))
  have hSW : ∀ s ∈ S, s ∈ W := fun s hs => subset_ancestors (.inr hs)
  -- the vertices that are joined to `A` in the moral graph outside of `S`
  let C : Set V := {v | v ∈ W ∧ ∃ a ∈ A, ∃ p : (moralGraph (restrict N.graph W)).Walk v a,
    ∀ s ∈ S, s ∉ p.support}
  have hCS : ∀ v ∈ C, v ∉ S := fun v ⟨_, _, _, p, hp⟩ hv => hp v hv (by simp)
  let C' : Finset V := {v | v ∈ C ∨ v ∈ S}
  let D : Finset V := {v | v ∈ W ∧ v ∉ C}
  have hCD : C' ∪ D = ({v | v ∈ W} : Finset V) := by
    ext v
    simp only [C', D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hv : v ∈ C
    · simp [hv, hv.1]
    · simp only [hv, false_or, not_false_eq_true, and_true]
      exact ⟨fun h => h.elim (hSW v) id, .inr⟩
  refine CondIndep.mono (A := C') (B := D) (condIndep_of_swap ?_ ?_ ?_ ?_) ?_ ?_
  · intro s hs; simp [C', hs]
  · intro s hs
    simpa [D] using ⟨hSW s hs, fun h => hCS s h hs⟩
  · intro v hv
    simp only [C', D, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hv.1.resolve_left hv.2.2
  · intro y z hyz
    have hW' : IsAncestral N.graph (({v | v ∈ W} : Finset V) : Set V) := by
      intro u v huv hv
      have hv : v ∈ W := by simpa using hv
      simpa using hWanc huv hv
    rw [hCD, prob_agree hW', prob_agree hW', prob_agree hW', prob_agree hW',
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v hv => ?_
    have hvW : v ∈ W := by simpa using hv
    -- either `v` and its parents all lie in `C ∪ S`, or none of them lies in `C`
    by_cases hc : ∃ c, (c = v ∨ N.graph.Adj c v) ∧ c ∈ C
    · obtain ⟨c, hcv, hcW, a, ha, p, hp⟩ := hc
      have hmem : ∀ u, (u = v ∨ N.graph.Adj u v) → u ∈ C' := by
        intro u huv
        simp only [C', Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases huS : u ∈ S
        · exact .inr huS
        have huW : u ∈ W := huv.elim (fun h => h ▸ hvW) fun h => hWanc h hvW
        refine .inl ⟨huW, a, ha, ?_⟩
        by_cases huc : u = c
        · subst huc; exact ⟨p, hp⟩
        have hadj : (moralGraph (restrict N.graph W)).Adj u c := by
          refine ⟨huc, ?_⟩
          rcases huv with rfl | huv <;> rcases hcv with rfl | hcv
          · exact (huc rfl).elim
          · exact .inr (.inl ⟨hcv, hcW, hvW⟩)
          · exact .inl ⟨huv, huW, hvW⟩
          · exact .inr (.inr ⟨v, ⟨huv, huW, hvW⟩, ⟨hcv, hcW, hvW⟩⟩)
        refine ⟨.cons hadj p, fun s hs hs' => ?_⟩
        rcases List.mem_cons.mp hs' with rfl | hs'
        exacts [huS hs, hp s hs hs']
      have e (y z : ∀ v, α v) : N.factor v (C'.piecewise y z) = N.factor v y :=
        factor_congr (by simp [hmem v (.inl rfl)]) fun u hu => by simp [hmem u (.inr hu)]
      rw [e, e]
    · have hmem : ∀ u, (u = v ∨ N.graph.Adj u v) → u ∈ C' → u ∈ S := by
        intro u huv hu
        simp only [C', Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact hu.resolve_left fun h => hc ⟨u, huv, h⟩
      have e {y z : ∀ v, α v} (hyz : Agree S y z) :
          N.factor v (C'.piecewise y z) = N.factor v z := by
        have (u : V) (hu : u = v ∨ N.graph.Adj u v) : C'.piecewise y z u = z u := by
          by_cases h : u ∈ C'
          · simp [h, hyz u (hmem u hu h)]
          · simp [h]
        exact factor_congr (this v (.inl rfl)) fun u hu => this u (.inr hu)
      rw [e hyz, e hyz.symm, mul_comm]
  · intro a ha
    simp only [C', Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases haS : a ∈ S
    · exact .inr haS
    · refine .inl ⟨hAW a ha, a, ha, .nil, fun s hs hs' => haS ?_⟩
      have : s = a := by simpa using hs'
      exact this ▸ hs
  · intro b hb
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hBW b hb, fun ⟨_, a, ha, p, hp⟩ => ?_⟩
    obtain ⟨s, hs, hs'⟩ := hm a ha b hb p.reverse
    exact hp s hs (by simpa using hs')

end Network

end BayesianNetworks
