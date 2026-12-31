/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import BayesianNetworksTest.Models

/-! Worked examples: chain, fork, collider, explaining away, the burglar alarm, medical tests,
reports from a common source. All numbers are computed exactly in `ℚ`. -/

namespace BayesianNetworksTest

open BayesianNetworks

/-! ### The three ways to join two edges -/

/-- `0 → 1 → 2` -/
abbrev chain : List (Fin 3 × Fin 3) := [(0, 1), (1, 2)]

/-- `0 ← 1 → 2` -/
abbrev fork : List (Fin 3 × Fin 3) := [(1, 0), (1, 2)]

/-- `0 → 1 ← 2` -/
abbrev collider : List (Fin 3 × Fin 3) := [(0, 1), (2, 1)]

/-- In a chain and in a fork the middle separates the ends, and without it they are connected. -/
example : ∀ E ∈ [chain, fork], WellFounded (graphOf 3 E).Adj ∧
    separates (graphOf 3 E) {0} {2} {1} = true ∧ separates (graphOf 3 E) {0} {2} ∅ = false := by
  decide +kernel

/-- In a collider it is the other way round. -/
example : separates (graphOf 3 collider) {0} {2} ∅ = true ∧
    separates (graphOf 3 collider) {0} {2} {1} = false := by
  decide +kernel

/-- The middle of a chain makes the ends independent, whatever the tables are. -/
example (N : Network (fun _ : Fin 3 => Bool) ℚ) (hN : N.graph = graphOf 3 chain) :
    CondIndep N.joint {0} {2} {1} := by
  refine N.condIndep_of_dSeparated ?_
  rw [hN]
  exact (dSeparated_iff_separates (by decide +kernel)).mpr (by decide +kernel)

/-- The causes in a collider are independent, whatever the tables are. -/
example (N : Network (fun _ : Fin 3 => Bool) ℚ) (hN : N.graph = graphOf 3 collider) :
    CondIndep N.joint {0} {2} ∅ := by
  refine N.condIndep_of_dSeparated ?_
  rw [hN]
  exact (dSeparated_iff_separates (by decide +kernel)).mpr (by decide +kernel)

/-! ### Explaining away: the sprinkler

The variables are: 0 cloudy, 1 sprinkler, 2 rain, 3 wet grass. The numbers are those of
K. Murphy's tutorial *A Brief Introduction to Graphical Models and Bayesian Networks* (1998). -/

/-- The sprinkler network. -/
def sprinkler : Network (fun _ : Fin 4 => Bool) ℚ :=
  boolNetwork [(0, 1), (0, 2), (1, 3), (2, 3)] (by decide +kernel)
    (fun v x => match v with
      | 0 => 1 / 2
      | 1 => if x 0 then 1 / 10 else 1 / 2
      | 2 => if x 0 then 8 / 10 else 2 / 10
      | 3 => if x 1 then (if x 2 then 99 / 100 else 9 / 10) else if x 2 then 9 / 10 else 0)
    (by intro v x; fin_cases v <;> dsimp only <;> (try split_ifs) <;> norm_num)

instance : DecidableRel sprinkler.graph.Adj :=
  inferInstanceAs (DecidableRel (graphOf 4 [(0, 1), (0, 2), (1, 3), (2, 3)]).Adj)

/-- All variables true. -/
def yes {n : ℕ} : Fin n → Bool := fun _ => true

/-- The grass is wet with probability 0.6471. -/
example : prob sprinkler.joint (Agree {3} yes) = 6471 / 10000 := by decide +kernel

/-- Given wet grass, the sprinkler was on with probability 0.430 and it rained with probability
0.708. -/
example : query sprinkler 1 {3} yes = 2781 / 6471 ∧ query sprinkler 2 {3} yes = 4581 / 6471 := by
  decide +kernel

/-- Rain explains the wet grass away: once it is known, the sprinkler becomes less probable. -/
example : query sprinkler 1 {3, 2} yes = 891 / 4581 ∧
    query sprinkler 1 {3, 2} yes < query sprinkler 1 {3} yes := by
  decide +kernel

/-- Given the clouds, sprinkler and rain are independent. Given also the wet grass, they are not. -/
example : CondIndep sprinkler.joint {1} {2} {0} ∧ ¬ CondIndep sprinkler.joint {1} {2} {0, 3} := by
  constructor
  · exact sprinkler.condIndep_of_dSeparated
      ((dSeparated_iff_separates (by decide +kernel)).mpr (by decide +kernel))
  · intro h
    exact absurd (h yes yes yes) (by decide +kernel)

/-! ### The burglar alarm

The variables are: 0 burglary, 1 earthquake, 2 alarm, 3 John calls, 4 Mary calls. The numbers are
those of S. Russell and P. Norvig, *Artificial Intelligence: A Modern Approach*. -/

/-- The burglar alarm network. -/
def alarm : Network (fun _ : Fin 5 => Bool) ℚ :=
  boolNetwork [(0, 2), (1, 2), (2, 3), (2, 4)] (by decide +kernel)
    (fun v x => match v with
      | 0 => 1 / 1000
      | 1 => 2 / 1000
      | 2 => if x 0 then (if x 1 then 95 / 100 else 94 / 100)
        else if x 1 then 29 / 100 else 1 / 1000
      | 3 => if x 2 then 90 / 100 else 5 / 100
      | 4 => if x 2 then 70 / 100 else 1 / 100)
    (by intro v x; fin_cases v <;> dsimp only <;> (try split_ifs) <;> norm_num)

instance : DecidableRel alarm.graph.Adj :=
  inferInstanceAs (DecidableRel (graphOf 5 [(0, 2), (1, 2), (2, 3), (2, 4)]).Adj)

/-- If both call, then there was a burglary with probability 0.284. -/
example : 2841 / 10000 < query alarm 0 {3, 4} yes ∧ query alarm 0 {3, 4} yes < 2842 / 10000 := by
  decide +kernel

/-- The two calls are dependent, and independent given the alarm. Burglary and earthquake are
independent, and dependent given a call: a call is a descendant of the collider. -/
example : separates alarm.graph {3} {4} ∅ = false ∧ separates alarm.graph {3} {4} {2} = true ∧
    separates alarm.graph {0} {1} ∅ = true ∧ separates alarm.graph {0} {1} {3} = false := by
  decide +kernel

/-! ### Medical tests -/

/-- Variable 0 is the disease, with probability 1/100. Variables 1 and 2 are the results of two
tests that find it with probability 9/10 and give a false alarm with probability 9/100. -/
def twoTests : Network (fun _ : Fin 3 => Bool) ℚ :=
  boolNetwork [(0, 1), (0, 2)] (by decide +kernel)
    (fun v x => match v with
      | 0 => 1 / 100
      | 1 | 2 => if x 0 then 9 / 10 else 9 / 100)
    (by intro v x; fin_cases v <;> dsimp only <;> (try split_ifs) <;> norm_num)

instance : DecidableRel twoTests.graph.Adj :=
  inferInstanceAs (DecidableRel (graphOf 3 [(0, 1), (0, 2)]).Adj)

/-- One positive test raises the probability from 1/100 to 10/109, two raise it to 100/199. -/
example : query twoTests 0 {1} yes = 10 / 109 ∧ query twoTests 0 {1, 2} yes = 100 / 199 := by
  decide +kernel

/-- Each test has likelihood ratio 10, and both together have 100. -/
example : likelihoodRatio twoTests.joint (Agree {1, 2} yes) (fun y => y 0 = true)
    (fun y => y 0 = false) = 10 * 10 := by
  rw [twoTests.likelihoodRatio_reports (by decide +kernel) (by decide +kernel) _
    (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-! ### Two newspapers that copy one agency -/

/-- Variable 0 is the hypothesis, variable 1 the report of the agency, with the same numbers as the
test above. Variables 2 and 3 are newspapers that print what the agency says. -/
def newspapers : Network (fun _ : Fin 4 => Bool) ℚ :=
  boolNetwork [(0, 1), (1, 2), (1, 3)] (by decide +kernel)
    (fun v x => match v with
      | 0 => 1 / 100
      | 1 => if x 0 then 9 / 10 else 9 / 100
      | 2 | 3 => if x 1 then 1 else 0)
    (by intro v x; fin_cases v <;> dsimp only <;> (try split_ifs) <;> norm_num)

/-- Both newspapers together have the likelihood ratio 10 of the agency, and not 100. The posterior
probability stays at 10/109. -/
example : likelihoodRatio newspapers.joint (Agree {2, 3} yes) (fun y => y 0 = true)
      (fun y => y 0 = false) = 10 ∧
    query newspapers 0 {2} yes = 10 / 109 ∧ query newspapers 0 {2, 3} yes = 10 / 109 := by
  decide +kernel

/-- The general theorem about copies applies. -/
example : likelihoodRatio newspapers.joint (Agree {2, 3} yes) (fun y => y 0 = true)
      (fun y => y 0 = false) ≠
    ∏ r ∈ {2, 3}, likelihoodRatio newspapers.joint (fun y => y r = yes r) (fun y => y 0 = true)
      (fun y => y 0 = false) :=
  likelihoodRatio_copies_ne_prod (s := 1) newspapers.joint_nonneg (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-! ### Conditioning can do harm: the M-graph -/

/-- `2 ← 0 → 3 ← 1 → 4`: vertices 2 and 4 are separated by nothing, and connected by 3. With 3, one
also needs 0 or 1. -/
example :
    let G := graphOf 5 [(0, 2), (0, 3), (1, 3), (1, 4)]
    separates G {2} {4} ∅ = true ∧ separates G {2} {4} {3} = false ∧
      separates G {2} {4} {3, 0} = true ∧ separates G {2} {4} {3, 1} = true := by
  decide +kernel

/-! ### The "Asia" network of Lauritzen and Spiegelhalter (1988)

0 visit to Asia, 1 smoking, 2 tuberculosis, 3 lung cancer, 4 bronchitis, 5 tuberculosis or cancer,
6 X-ray, 7 dyspnoea. -/

/-- Its graph. -/
abbrev asia : Digraph (Fin 8) :=
  graphOf 8 [(0, 2), (1, 3), (1, 4), (2, 5), (3, 5), (4, 7), (5, 6), (5, 7)]

/-- A visit to Asia is independent of smoking, but not given the X-ray. The X-ray is independent of
dyspnoea given 5, and not independent of bronchitis given dyspnoea. Tuberculosis is independent of
bronchitis given smoking, but not if dyspnoea is given too. -/
example : separates asia {0} {1} ∅ = true ∧ separates asia {0} {1} {6} = false ∧
    separates asia {6} {7} {5} = true ∧ separates asia {6} {4} {7} = false ∧
    separates asia {0, 2} {4} {1} = true ∧ separates asia {0, 2} {4} {1, 7} = false := by
  decide +kernel

end BayesianNetworksTest
