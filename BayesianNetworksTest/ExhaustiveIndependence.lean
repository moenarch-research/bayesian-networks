/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import BayesianNetworksTest.Models

/-! Independence computed from the tables agrees with d-separation, for all graphs on `0, 1, 2` with
edges from smaller to larger numbers and table entries in general position. One direction is the
soundness theorem. The other says that on these graphs d-separation misses no independence.

The comparison is run with `#guard`, which evaluates compiled code. The count is checked by the
kernel. -/

namespace BayesianNetworksTest

open BayesianNetworks

/-- Table entries without accidental equalities. -/
def generic (v : Fin 3) (x : Fin 3 → Bool) : ℚ :=
  match v with
  | 0 => 1 / 3
  | 1 => if x 0 then 1 / 5 else 3 / 4
  | 2 => (if x 0 then 1 / 7 else 3 / 5) * if x 1 then 1 / 2 else 6 / 7

theorem generic_mem (v : Fin 3) (x : Fin 3 → Bool) : 0 ≤ generic v x ∧ generic v x ≤ 1 := by
  fin_cases v <;> simp only [generic] <;> (try split_ifs) <;> norm_num

/-- The joint weights for the graph with edges `E`, written out as a product. -/
def weights (E : List (Fin 3 × Fin 3)) (x : Fin 3 → Bool) : ℚ :=
  let p (v : Fin 3) := generic v fun u => if (u, v) ∈ E then x u else false
  (if x 0 then p 0 else 1 - p 0) * (if x 1 then p 1 else 1 - p 1) * if x 2 then p 2 else 1 - p 2

/-- `weights` are the joint weights of the network with graph `E`. -/
theorem weights_eq (E : List (Fin 3 × Fin 3)) (hE : WellFounded (graphOf 3 E).Adj) :
    (boolNetwork E hE generic generic_mem).joint = weights E := by
  funext x
  simp only [Network.joint, Network.factor, boolNetwork, weights, Fin.prod_univ_three]
  rfl

/-- Independence of two variables, with the same values of `S` in all four events. For two-valued
variables it is enough to look at one value of each. -/
def independent (p : (Fin 3 → Bool) → ℚ) (a b : Fin 3) (S : Finset (Fin 3)) : Bool :=
  decide (∀ s : Fin 3 → Bool,
    prob p (fun y => y a = true ∧ y b = true ∧ Agree S s y) * prob p (Agree S s) =
      prob p (fun y => y a = true ∧ Agree S s y) * prob p (fun y => y b = true ∧ Agree S s y))

#guard (graphs 3 [(0, 1), (0, 2), (1, 2)]).all fun E =>
  [((0 : Fin 3), (1 : Fin 3), (∅ : Finset (Fin 3))), (0, 1, {2}), (0, 2, ∅), (0, 2, {1}),
    (1, 2, ∅), (1, 2, {0})].all fun t =>
      independent (weights E) t.1 t.2.1 t.2.2 = separates (graphOf 3 E) {t.1} {t.2.1} t.2.2

/-- The number of independences, checked by the kernel. The separate program found 21 as well. -/
example : ((graphs 3 [(0, 1), (0, 2), (1, 2)]).flatMap fun E =>
    [((0 : Fin 3), (1 : Fin 3), (∅ : Finset (Fin 3))), (0, 1, {2}), (0, 2, ∅), (0, 2, {1}),
      (1, 2, ∅), (1, 2, {0})].filter fun t => independent (weights E) t.1 t.2.1 t.2.2).length =
    21 := by
  decide +kernel

end BayesianNetworksTest
