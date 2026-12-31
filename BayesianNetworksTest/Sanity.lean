/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import BayesianNetworksTest.Models

/-! For each central definition a case where it holds and one where it fails, and models that
satisfy the hypotheses of the main theorems together. -/

namespace BayesianNetworksTest

open BayesianNetworks

/-! ### Distributions and independence -/

/-- Two fair coins. -/
def coins (_ : Fin 2 → Bool) : ℚ := 1 / 4

/-- Two coins that always show the same side. -/
def glued (x : Fin 2 → Bool) : ℚ := if x 0 = x 1 then 1 / 2 else 0

theorem isDistribution_coins : IsDistribution coins := ⟨by decide +kernel, by decide +kernel⟩

theorem isDistribution_glued : IsDistribution glued := ⟨by decide +kernel, by decide +kernel⟩

example : ¬ IsDistribution fun _ : Fin 2 → Bool => (1 : ℚ) :=
  fun h => absurd h.sum_eq_one (by decide +kernel)

example : ¬ IsDistribution fun x : Fin 1 → Bool => if x 0 then (2 : ℚ) else -1 :=
  fun h => absurd (h.nonneg fun _ => false) (by decide +kernel)

example : CondIndep coins {0} {1} ∅ := by decide +kernel

example : ¬ CondIndep glued {0} {1} ∅ := by decide +kernel

/-- A variable is independent of itself only if it is constant. This would be lost if the definition
used the same values for `A` and `B`. -/
example : ¬ CondIndep coins {0} {0} ∅ := by decide +kernel

/-- Everything is independent of `A` given `A`. -/
example : CondIndep glued {0} {1} {0} := by decide +kernel

/-- Two fair coins and their exclusive disjunction. -/
def xor3 (x : Fin 3 → Bool) : ℚ := if x 2 = (x 0 ^^ x 1) then 1 / 4 else 0

/-- The first and the third variable are independent, but the first two together determine the
third. -/
example : (∀ a b : Bool, prob xor3 (fun y => y 0 = a ∧ y 2 = b) =
      prob xor3 (fun y => y 0 = a) * prob xor3 (fun y => y 2 = b)) ∧
    prob xor3 (fun y => y 0 = true ∧ y 1 = true ∧ y 2 = true) ≠
      prob xor3 (fun y => y 0 = true ∧ y 1 = true) * prob xor3 (fun y => y 2 = true) := by
  decide +kernel

/-! ### Conditions of probability zero -/

/-- Given an impossible event the conditional probabilities add up to zero, not to one. -/
example : condProb glued (fun y => y 0 = true) (fun y => y 0 ≠ y 1) = 0 ∧
    condProb glued (fun y => y 0 = false) (fun y => y 0 ≠ y 1) = 0 := by
  decide +kernel

/-- The third variable is always `false`, and the first two are glued if it is `false`. -/
def gluedIfFalse (x : Fin 3 → Bool) : ℚ := if x 2 = false ∧ x 0 = x 1 then 1 / 2 else 0

/-- The impossible value `true` of the third variable satisfies the equations of `CondIndep` and
does not hide the dependence at the value `false`. -/
example : (∀ a b : Bool, prob gluedIfFalse (fun y => y 0 = a ∧ y 1 = b ∧ y 2 = true) *
      prob gluedIfFalse (fun y => y 2 = true) = prob gluedIfFalse (fun y => y 0 = a ∧ y 2 = true) *
        prob gluedIfFalse (fun y => y 1 = b ∧ y 2 = true)) ∧
    ¬ CondIndep gluedIfFalse {0} {1} {2} := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  exact absurd (h (fun _ => true) (fun _ => true) (fun _ => false)) (by decide +kernel)

/-! ### Trails -/

/-- `0 → 2 ← 1`, `2 → 3` -/
abbrev G : Digraph (Fin 4) := graphOf 4 [(0, 2), (1, 2), (2, 3)]

theorem wellFounded_G : WellFounded G.Adj := by decide +kernel

/-- The trail over the collider is active once its descendant is given. -/
example : ActiveTrail G {3} 0 1 [0, 2, 1] where
  head := rfl
  last := rfl
  chain := by decide
  nodup := by decide
  unblocked u m w h := by
    obtain ⟨rfl, rfl, rfl⟩ : u = 0 ∧ m = 2 ∧ w = 1 := by
      simpa using h.eq_of_length (by simp)
    exact ⟨fun _ => ⟨3, rfl, .single (by decide)⟩, fun hc => (hc ⟨by decide, by decide⟩).elim⟩
  head_notMem := by decide
  last_notMem := by decide

/-- So 3 does not separate 0 from 1, and neither does 2, while the empty set does. -/
example : ¬ DSeparated G ({0} : Finset (Fin 4)) ({1} : Finset (Fin 4)) ({3} : Finset (Fin 4)) ∧
    ¬ DSeparated G ({0} : Finset (Fin 4)) ({1} : Finset (Fin 4)) ({2} : Finset (Fin 4)) ∧
    DSeparated G ({0} : Finset (Fin 4)) ({1} : Finset (Fin 4)) ((∅ : Finset (Fin 4))) := by
  simp only [dSeparated_iff_separates wellFounded_G]
  decide +kernel

/-- A vertex is not separated from itself, unless it is given. -/
example : ¬ DSeparated G ({0} : Finset (Fin 4)) ({0} : Finset (Fin 4)) ({3} : Finset (Fin 4)) ∧
    DSeparated G ({0} : Finset (Fin 4)) ({0} : Finset (Fin 4)) ({0} : Finset (Fin 4)) := by
  simp only [dSeparated_iff_separates wellFounded_G]
  decide +kernel

/-- A graph with a cycle is not well-founded. -/
example : ¬ WellFounded (graphOf 3 [(0, 1), (1, 2), (2, 0)]).Adj := by decide +kernel

/-- The same with the decision procedure `decidableDSeparated`, for sets with two vertices: the
middle vertex 2 separates its parents from its child, and without it they are connected. -/
example : DSeparated G ({0, 1} : Finset (Fin 4)) ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) ∧
    ¬ DSeparated G ({0, 1} : Finset (Fin 4)) ({3} : Finset (Fin 4)) ((∅ : Finset (Fin 4))) := by
  constructor
  · exact @of_decide_eq_true _ (decidableDSeparated wellFounded_G {0, 1} {3} {2})
      (by decide +kernel)
  · exact @of_decide_eq_false _ (decidableDSeparated wellFounded_G {0, 1} {3} ∅) (by decide +kernel)

/-- An active walk may pass a vertex twice. The way from 0 over 2 to 3 and back over 2 to 1 is
active if 3 is given: 3 is a collider on it, and 2 is not. As a trail it is not allowed. -/
example : ActiveWalk G {3} 0 1 [0, 2, 3, 2, 1] ∧ ¬ ActiveTrail G {3} 0 1 [0, 2, 3, 2, 1] := by
  have h2 {u w : Fin 4} (h : ¬ (G.Adj u 2 ∧ G.Adj w 2)) : Unblocked G {3} u 2 w :=
    ⟨fun hc => (h hc).elim, fun _ => by decide⟩
  refine ⟨.cons (by decide) (h2 (by decide)) (.cons (by decide) ?_ (.cons (by decide)
    (h2 (by decide)) (.pair (by decide)))), fun h => absurd h.nodup (by decide)⟩
  exact ⟨fun _ => ⟨3, rfl, .refl⟩, fun hc => (hc ⟨by decide, by decide⟩).elim⟩

/-- The ends of an active walk may be given, which is not allowed for a trail. A given vertex in the
middle of a chain blocks both. -/
example : ActiveWalk G {0} 0 2 [0, 2] ∧ ¬ ActiveTrail G {0} 0 2 [0, 2] ∧
    ¬ ActiveWalk G {2} 0 3 [0, 2, 3] := by
  refine ⟨.pair (by decide), fun h => h.head_notMem rfl, fun h => ?_⟩
  exact h.unblocked.2 (fun hc => absurd hc.2 (by decide)) rfl

/-! ### The moral graph -/

instance (n : ℕ) (E : List (Fin n × Fin n)) : DecidableRel (moralGraph (graphOf n E)).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((graphOf n E).Adj u v ∨ (graphOf n E).Adj v u ∨
    ∃ c, (graphOf n E).Adj u c ∧ (graphOf n E).Adj v c)))

/-- The parents 0 and 1 of 2 are joined, and the directions are forgotten. -/
example : ∀ u v, (moralGraph G).Adj u v ↔
    s(u, v) ∈ [s(0, 1), s(0, 2), s(1, 2), s(2, 3)] := by decide +kernel

/-- In the subgraph on 0, 2, 3 the vertex 1 has lost its edge. -/
example : ∀ u v, (restrict G {0, 2, 3}).Adj u v ↔
    (u, v) ∈ [((0 : Fin 4), (2 : Fin 4)), (2, 3)] := by
  intro u v
  simp only [restrict, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert u v
  decide +kernel

/-- A set is ancestral if it is closed under parents: with 2 it contains 0 and 1. -/
example : IsAncestral G {0, 1, 2} ∧ IsAncestral G {0} ∧ IsAncestral G ∅ ∧
    ¬ IsAncestral G {0, 2} ∧ ¬ IsAncestral G {3} := by
  refine ⟨?_, ?_, fun u v _ h => h, fun h => ?_, fun h => ?_⟩
  · unfold IsAncestral; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide +kernel
  · unfold IsAncestral; simp only [Set.mem_singleton_iff]; decide +kernel
  · have := @h 1 2 (by decide) (by simp)
    simp at this
  · have := @h 2 3 (by decide) (by simp)
    simp at this

theorem mem_ancestors_iff (T : Finset (Fin 4)) (v : Fin 4) :
    v ∈ ancestors G (T : Set (Fin 4)) ↔ v ∈ ancestorsFinset G T := by
  rw [← coe_ancestorsFinset, Finset.mem_coe]

/-- Nothing given: the ancestral set of 0 and 1 leaves out their child, so they are not joined in
its moral graph, and they are separated. -/
example : MoralSeparated G {0} {1} ∅ := by
  have hset : ({0} ∪ {1} ∪ ∅ : Set (Fin 4)) = (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext v; revert v; simp [or_comm]
  have hadj : ∀ u v, ¬ (restrict G (ancestors G ({0} ∪ {1} ∪ ∅))).Adj u v := by
    simp only [hset, restrict, mem_ancestors_iff]
    decide +kernel
  rintro a rfl b rfl p
  cases p with
  | cons h _ =>
    obtain ⟨-, h | h | ⟨c, h, -⟩⟩ := h
    exacts [(hadj _ _ h).elim, (hadj _ _ h).elim, (hadj _ _ h).elim]

/-- If 3 is given, the ancestral set contains the common child 2. Then 0 and 1 are joined, and the
walk that consists of this edge avoids 3. -/
example : ¬ MoralSeparated G {0} {1} {3} := by
  intro h
  have hset : ({0} ∪ {1} ∪ {3} : Set (Fin 4)) = (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext v
    simp only [Set.mem_union, Set.mem_singleton_iff, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, or_assoc]
  have hadj : (moralGraph (restrict G (ancestors G ({0} ∪ {1} ∪ {3})))).Adj 0 1 := by
    simp only [hset, moralGraph, restrict, mem_ancestors_iff]
    decide +kernel
  obtain ⟨s, rfl, hs⟩ := h 0 rfl 1 rfl (.cons hadj .nil)
  exact absurd (show (3 : Fin 4) ∈ [0, 1] from hs) (by decide)

/-! ### Markov properties -/

/-- The graph with two vertices and no edge. -/
abbrev noEdge : Digraph (Fin 2) := graphOf 2 []

/-- The graph `0 → 1`. -/
abbrev oneEdge : Digraph (Fin 2) := graphOf 2 [(0, 1)]

/-- The network of two fair coins. -/
def coinNetwork : Network (fun _ : Fin 2 => Bool) ℚ :=
  boolNetwork [] (by decide +kernel) (fun _ _ => 1 / 2) (by intros; norm_num)

/-- Two coins form a network without edges. So the three Markov properties can hold. -/
theorem factorizes_coins : Factorizes noEdge coins := ⟨coinNetwork, rfl, by decide +kernel⟩

example : LocalMarkov noEdge coins ∧ GlobalMarkov noEdge coins :=
  ⟨(factorizes_iff_localMarkov (by decide +kernel) isDistribution_coins).mp factorizes_coins,
    factorizes_coins.globalMarkov⟩

/-- Glued coins do not form a network without edges. -/
example : ¬ Factorizes noEdge glued := fun h =>
  absurd (h.globalMarkov {0} {1} ∅
    ((dSeparated_iff_separates (by decide +kernel)).mpr (by decide +kernel))) (by decide +kernel)

/-- They do form a network with an edge. Both values of the parent have positive probability. -/
example : Factorizes oneEdge glued :=
  ⟨boolNetwork [(0, 1)] (by decide +kernel)
      (fun v x => match v with | 0 => 1 / 2 | 1 => if x 0 then 1 else 0)
      (by intro v x; fin_cases v <;> dsimp only <;> (try split_ifs) <;> norm_num),
    rfl, by decide +kernel⟩

/-- The network `0 → 1` in which 0 is never true. The number `q` is the table entry for this case.
-/
def neverTrue (q : ℚ) (hq : 0 ≤ q ∧ q ≤ 1) : Network (fun _ : Fin 2 => Bool) ℚ :=
  boolNetwork [(0, 1)] (by decide +kernel)
    (fun v x => match v with | 0 => 0 | 1 => if x 0 then q else 1 / 2)
    (by intro v x; fin_cases v <;> dsimp only <;> (try split_ifs) <;> first | exact hq | norm_num)

/-- If a value of the parent has probability zero, its row of the table is arbitrary: two different
networks have the same joint distribution. -/
example : (neverTrue 0 (by norm_num)).joint = (neverTrue 1 (by norm_num)).joint ∧
    (neverTrue 0 (by norm_num)).factor 1 (fun _ => true) ≠
      (neverTrue 1 (by norm_num)).factor 1 fun _ => true := by
  decide +kernel

/-- Soundness has no converse for a single distribution: the coins are independent and also form a
network with an edge, whose table ignores the parent. -/
example : Factorizes oneEdge coins ∧ CondIndep coins {0} {1} ∅ ∧
    separates oneEdge {0} {1} ∅ = false :=
  ⟨⟨boolNetwork [(0, 1)] (by decide +kernel) (fun _ _ => 1 / 2) (by intros; norm_num), rfl,
    by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-! ### Rules -/

/-- Symmetry, weak union and contraction applied to a network. -/
example (N : Network (fun _ : Fin 4 => Bool) ℚ) (h : CondIndep N.joint {0} ({1} ∪ {2}) {3}) :
    CondIndep N.joint {1} {0} ({2} ∪ {3}) ∧ CondIndep N.joint {0} ({1} ∪ {2}) {3} :=
  have h1 := h.weak_union N.joint_nonneg
  ⟨h1.symm, h1.contraction N.joint_nonneg (h.mono subset_rfl Finset.subset_union_right)⟩

/-- Independence and independence given a third variable do not imply each other. The two coins are
independent, but not given their exclusive disjunction. -/
example : prob xor3 (fun y => y 0 = true ∧ y 1 = true ∧ y 2 = true) *
    prob xor3 (fun y => y 2 = true) ≠
    prob xor3 (fun y => y 0 = true ∧ y 2 = true) *
      prob xor3 (fun y => y 1 = true ∧ y 2 = true) := by
  decide +kernel

end BayesianNetworksTest
