/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import BayesianNetworksTest.Models

/-! Exhaustive checks on all graphs on `0, 1, 2, 3` in which edges go from smaller to larger
numbers. Every acyclic graph on four vertices has this form up to renaming.

`blockedByHand` follows the definition of d-separation closely: it lists all sequences of distinct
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

/-! ### The definitions themselves

For a finite graph the condition of `ActiveTrail` on a single list is decidable, clause by clause.
So the structure itself can be evaluated, and not only a program that imitates it. -/

section Literal

variable {n : ℕ} {E : List (Fin n × Fin n)} {S : Finset (Fin n)}

instance (u m w : Fin n) : Decidable (Unblocked (graphOf n E) (S : Set (Fin n)) u m w) :=
  decidable_of_iff
    (((graphOf n E).Adj u m ∧ (graphOf n E).Adj w m → m ∈ ancestorsFinset (graphOf n E) S) ∧
      (¬ ((graphOf n E).Adj u m ∧ (graphOf n E).Adj w m) → m ∉ S))
    (by rw [Unblocked, ← coe_ancestorsFinset, Finset.mem_coe, Finset.mem_coe]; rfl)

instance (a b : Fin n) (l : List (Fin n)) :
    Decidable (ActiveTrail (graphOf n E) (S : Set (Fin n)) a b l) :=
  decidable_of_iff
    (l.head? = some a ∧ l.getLast? = some b ∧
      (l.IsChain fun u v => (graphOf n E).Adj u v ∨ (graphOf n E).Adj v u) ∧ l.Nodup ∧
      (∀ u m w, [u, m, w] <:+: l → Unblocked (graphOf n E) (S : Set (Fin n)) u m w) ∧ a ∉ S ∧ b ∉ S)
    ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩,
      fun h => ⟨h.head, h.last, h.chain, h.nodup, h.unblocked, h.head_notMem, h.last_notMem⟩⟩

end Literal

/-- All ways to put one more vertex in front of a list without repeating one. -/
def longer (ls : List (List (Fin 4))) : List (List (Fin 4)) :=
  ls.flatMap fun l => ((List.finRange 4).filter (· ∉ l)).map (· :: l)

/-- The lists of one to four distinct vertices. -/
def lists : List (List (Fin 4)) :=
  let l₁ := longer [[]]
  l₁ ++ longer l₁ ++ longer (longer l₁) ++ longer (longer (longer l₁))

example : lists.length = 64 ∧ lists.Nodup ∧ ∀ l ∈ lists, l.Nodup := by decide +kernel

-- For all triples the decision procedure for d-separation answers yes if and only if none of the 64
-- lists is an active trail. The procedure searches in the moral graph and knows nothing of trails.
#guard triples.all fun t =>
  if hG : WellFounded (graphOf 4 t.1).Adj then
    @decide _ (decidableDSeparated hG {t.2.1.1} {t.2.1.2} t.2.2) =
      lists.all fun l => ¬ ActiveTrail (graphOf 4 t.1) (t.2.2 : Set (Fin 4)) t.2.1.1 t.2.1.2 l
  else false

/-- The same, checked by the kernel, for the graph with the edges `0 → 2 ← 1` and `2 → 3`. -/
example : ∀ t ∈ triples, t.1 = [(0, 2), (1, 2), (2, 3)] →
    (separates (graphOf 4 t.1) {t.2.1.1} {t.2.1.2} t.2.2 = true ↔
      ∀ l ∈ lists, ¬ ActiveTrail (graphOf 4 t.1) (t.2.2 : Set (Fin 4)) t.2.1.1 t.2.1.2 l) := by
  decide +kernel

/-! ### Ancestral sets and the moral graph -/

instance (n : ℕ) (E : List (Fin n × Fin n)) (W : Finset (Fin n)) :
    Decidable (IsAncestral (graphOf n E) (W : Set (Fin n))) :=
  decidable_of_iff (∀ u v, (graphOf n E).Adj u v → v ∈ W → u ∈ W)
    ⟨fun h _ _ => h _ _, fun h _ _ => @h _ _⟩

/-- A set is ancestral iff it contains all its ancestors, for all graphs on three vertices. The
right side goes along paths, the left side looks at single edges. -/
example : ∀ E ∈ graphs 3 [(0, 1), (0, 2), (1, 2)], ∀ W : Finset (Fin 3),
    IsAncestral (graphOf 3 E) (W : Set (Fin 3)) ↔ ancestorsFinset (graphOf 3 E) W ⊆ W := by
  decide +kernel

instance (n : ℕ) (E : List (Fin n × Fin n)) : DecidableRel (moralGraph (graphOf n E)).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((graphOf n E).Adj u v ∨ (graphOf n E).Adj v u ∨
    ∃ c, (graphOf n E).Adj u c ∧ (graphOf n E).Adj v c)))

/-- Two vertices are joined in the moral graph iff they are different and lie together in one of the
families, where the family of `c` consists of `c` and its parents. -/
example : ∀ E ∈ graphs 4 pairs, ∀ u v, (moralGraph (graphOf 4 E)).Adj u v ↔
    u ≠ v ∧ ∃ c, ∀ w ∈ [u, v], w = c ∨ (w, c) ∈ E := by
  decide +kernel

end BayesianNetworksTest
