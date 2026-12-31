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
