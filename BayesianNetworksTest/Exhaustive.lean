/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import BayesianNetworksTest.Models

/-! Exhaustive checks on all graphs on `0, 1, 2, 3` in which edges go from smaller to larger
numbers. Every acyclic graph on four vertices has this form up to renaming.

`blockedByHand` follows the definition of d-separation literally: it lists all sequences of distinct
vertices. It uses neither the moral graph nor `separates`. It is compared with `separates` on all
graphs, pairs and conditioning sets. The number of d-separated triples is compared with the number
that a separate program found by computing conditional independences for random table entries.

The large comparisons with `separates` are run with `#guard`, which evaluates compiled code.
Everything else is checked by the kernel. -/

namespace BayesianNetworksTest

open BayesianNetworks

/-- The pairs `u < v` in `Fin 4`. -/
def pairs : List (Fin 4 × Fin 4) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- All conditioning sets for the pair `q`. -/
def conditions (q : Fin 4 × Fin 4) : List (Finset (Fin 4)) :=
  (((List.finRange 4).filter fun v => v ≠ q.1 ∧ v ≠ q.2).sublists).map List.toFinset

/-- The inner vertices do not block the list `l`, where `D v` lists `v` with its descendants. -/
def openList (E : List (Fin 4 × Fin 4)) (D : Fin 4 → List (Fin 4)) (S : Finset (Fin 4)) :
    List (Fin 4) → Bool
  | u :: m :: w :: l =>
    (if (u, m) ∈ E ∧ (w, m) ∈ E then (D m).any (· ∈ S) else m ∉ S) && openList E D S (m :: w :: l)
  | _ => true

/-- Neighbours in the list are joined by an edge. -/
def joined (E : List (Fin 4 × Fin 4)) : List (Fin 4) → Bool
  | u :: v :: l => ((u, v) ∈ E ∨ (v, u) ∈ E) && joined E (v :: l)
  | _ => true

/-- The vertices with their descendants. As edges lead upwards, three steps suffice. -/
def descendants (E : List (Fin 4 × Fin 4)) (v : Fin 4) : List (Fin 4) :=
  let next (l : List (Fin 4)) := (List.finRange 4).filter fun w => w ∈ l ∨ ∃ u ∈ l, (u, w) ∈ E
  next (next (next [v]))

/-- There is no active trail between the two vertices of `q`, by trying all lists. -/
def blockedByHand (E : List (Fin 4 × Fin 4)) (q : Fin 4 × Fin 4) (S : Finset (Fin 4)) : Bool :=
  let rest := (List.finRange 4).filter fun v => v ≠ q.1 ∧ v ≠ q.2
  let inner := [[], [rest[0]!], [rest[1]!], [rest[0]!, rest[1]!], [rest[1]!, rest[0]!]]
  inner.all fun l =>
    let t := q.1 :: (l ++ [q.2])
    !(joined E t && openList E (descendants E) S t)

/-- All triples of a graph, a pair of vertices and a conditioning set. -/
def triples : List (List (Fin 4 × Fin 4) × (Fin 4 × Fin 4) × Finset (Fin 4)) :=
  (graphs 4 pairs).flatMap fun E => pairs.flatMap fun q => (conditions q).map fun S => (E, q, S)

example : triples.length = 1536 := by decide +kernel

-- The search agrees with the definition, evaluated by listing all trails.
#guard triples.all fun t => separates (graphOf 4 t.1) {t.2.1.1} {t.2.1.2} t.2.2 =
  blockedByHand t.1 t.2.1 t.2.2

/-- The same, checked by the kernel, for the graph of a collider `0 → 2 ← 1` with a child `2 → 3`.
-/
example : ∀ t ∈ triples, t.1 = [(0, 2), (1, 2), (2, 3)] →
    separates (graphOf 4 t.1) {t.2.1.1} {t.2.1.2} t.2.2 = blockedByHand t.1 t.2.1 t.2.2 := by
  decide +kernel

/-- 571 of the 1536 triples are d-separated. -/
example : (triples.filter fun t => blockedByHand t.1 t.2.1 t.2.2).length = 571 := by
  decide +kernel

/-- Acyclicity is decided correctly on the graphs with edges `0 → 1`, `1 → 2`, `2 → 0`, `2 → 2`:
only the full cycle and the graphs with a loop are excluded. -/
example : ∀ E ∈ graphs 3 [(0, 1), (1, 2), (2, 0), (2, 2)],
    (decide (WellFounded (graphOf 3 E).Adj) = true ↔
      ¬ ((2, 2) ∈ E ∨ ((0, 1) ∈ E ∧ (1, 2) ∈ E ∧ (2, 0) ∈ E))) := by
  decide +kernel

end BayesianNetworksTest
