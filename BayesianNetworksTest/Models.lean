/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import BayesianNetworks

/-! Networks with two-valued variables that are used in several tests. -/

namespace BayesianNetworksTest

open BayesianNetworks

/-- The graph on `Fin n` with the listed edges. -/
def graphOf (n : ℕ) (edges : List (Fin n × Fin n)) : Digraph (Fin n) where
  Adj u v := (u, v) ∈ edges

instance (n : ℕ) (edges : List (Fin n × Fin n)) : DecidableRel (graphOf n edges).Adj :=
  fun u v => inferInstanceAs (Decidable ((u, v) ∈ edges))

/-- All graphs whose edges are among the given ones. -/
def graphs (n : ℕ) (pairs : List (Fin n × Fin n)) : List (List (Fin n × Fin n)) :=
  pairs.sublists

/-- A network with two-valued variables. `f v x` is the probability that `v` is true. It is given
the values of the parents of `v`; for all other variables it sees `false`. -/
def boolNetwork {n : ℕ} (edges : List (Fin n × Fin n)) (hG : WellFounded (graphOf n edges).Adj)
    (f : Fin n → (Fin n → Bool) → ℚ) (hf : ∀ v x, 0 ≤ f v x ∧ f v x ≤ 1) :
    Network (fun _ : Fin n => Bool) ℚ where
  graph := graphOf n edges
  acyclic := hG
  table v q a :=
    let y := f v fun u => if h : (graphOf n edges).Adj u v then q ⟨u, h⟩ else false
    if a then y else 1 - y
  table_nonneg v q a := by
    dsimp only
    split_ifs
    · exact (hf v _).1
    · exact sub_nonneg.mpr (hf v _).2
  table_sum v q := by simp

/-- `P(H = a | E)` for a network over `Bool` and an event given by values of some variables. -/
def query {n : ℕ} (N : Network (fun _ : Fin n => Bool) ℚ) (v : Fin n) (T : Finset (Fin n))
    (x : Fin n → Bool) : ℚ :=
  condProb N.joint (fun y => y v = true) (Agree T x)

end BayesianNetworksTest
