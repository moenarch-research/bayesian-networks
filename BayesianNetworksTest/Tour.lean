/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import BayesianNetworks
import Mathlib.Tactic.DeriveFintype

/-!
# The lawn is wet

In the morning the lawn is wet. Did it rain at night, or was it the sprinkler, which is switched on
by a timer now and then? Both have become more probable. Then you look out of the front window: the
street is wet too. So it has probably rained. And now you think again that the sprinkler was
probably off, although the street has nothing to do with the sprinkler.

People draw such conclusions easily, in both directions, from effects to causes and back. It is
harder to say what the rules are. **Bayesian networks** give them. They consist of a picture that
shows what depends directly on what, and of small tables with probabilities.
-/

namespace BayesianNetworksTest.Tour

open BayesianNetworks

/-!
# One picture and four small tables

```figure
r (0,0) "rain" "1/4"
s (1.6,0) "sprinkler" "1/4"
t (-0.8,1.1) "street"
l (0.8,1.1) "lawn" .accent
r -> t
r -> l
s -> l
caption: Rain makes the street and the lawn wet. The sprinkler makes only the lawn wet.
```

There is one table for each variable. It gives the probability that the variable is true, for all
values of its **parents**, the variables from which an arrow leads to it:

* It rains with probability 1/4, and the sprinkler is on with probability 1/4.
* The lawn is wet if it rains or the sprinkler is on, and only then.
* The street is wet with probability 9/10 if it rains, and 1/10 if not.
-/

inductive Var | rain | sprinkler | lawn | street
  deriving DecidableEq, Fintype

open Var

/-- The arrows. -/
def picture : Digraph Var where
  Adj u v := (u, v) ∈ [(rain, lawn), (sprinkler, lawn), (rain, street)]

instance : DecidableRel picture.Adj :=
  fun u v => inferInstanceAs (Decidable ((u, v) ∈ [_, _, _]))

/-- The probability that a variable is true, given the values of its parents. -/
def chance : (v : Var) → ({u // picture.Adj u v} → Bool) → ℚ
  | .rain, _ => 1 / 4
  | .sprinkler, _ => 1 / 4
  | .lawn, parent =>
    if parent ⟨rain, by decide⟩ || parent ⟨sprinkler, by decide⟩ then 1 else 0
  | .street, parent => if parent ⟨rain, by decide⟩ then 9 / 10 else 1 / 10

/-- The network. It also contains the proofs that there is no directed circle in the picture, and
that the tables contain probabilities. -/
def garden : Network (fun _ : Var => Bool) ℚ where
  graph := picture
  acyclic := by decide +kernel
  table v parent value := if value then chance v parent else 1 - chance v parent
  table_nonneg v parent value := by
    cases v <;> cases value <;> simp only [chance] <;> split_ifs <;> norm_num
  table_sum v parent := by simp

instance : DecidableRel garden.graph.Adj := inferInstanceAs (DecidableRel picture.Adj)

/-!
The probability of a complete state of the world, such as “rain, no sprinkler, wet lawn, dry
street”, is the product of the four table entries. This is called the **joint distribution**.
Without the picture one would have to know 15 numbers for four yes-or-no variables. Here 8 are
enough.

# A cause explains the effect away

From the joint distribution one gets everything else. `condProb p A B` is the probability of `A`
given `B`. All numbers are exact fractions, and Lean computes them.
-/

/-- The probability that the sprinkler was on: at first, given that the lawn is wet, and given that
the street is wet too. -/
example :
    prob garden.joint (fun x => x sprinkler) = 1 / 4 ∧
    condProb garden.joint (fun x => x sprinkler) (fun x => x lawn) = 4 / 7 ∧
    condProb garden.joint (fun x => x sprinkler) (fun x => x lawn ∧ x street) =
      4 / 13 := by
  decide +kernel

/-!
So the wet street speaks against the sprinkler, but only because we know that the lawn is wet.
Before that, the street says nothing about the sprinkler:
-/

example : condProb garden.joint (fun x => x sprinkler) (fun x => x street) = 1 / 4 :=
  by decide +kernel

/-!
This pattern is known as **explaining away**. Two causes that have nothing to do with each other
become dependent if one sees a common effect. It is a frequent source of errors. If a restaurant
survives either because of its food or because of its view, then among the surviving restaurants
those with a good view will tend to have worse food, even if cooks do not care about views.

# Reading independence from the picture

Can one see from the picture alone, without any numbers, which variables are independent? Follow
the ways between two variables, no matter in which direction the arrows point. There are three
kinds of stations on the way:

| Station | Example | The way is blocked |
| --- | --- | --- |
| chain `a → m → b` | none in our picture | if `m` is known |
| fork `a ← m → b` | street, rain, lawn | if `m` is known |
| collider `a → m ← b` | rain, lawn, sprinkler | if neither `m` nor any effect of `m` is known |

If the known variables `S` block all ways from `A` to `B`, then `S` **d-separates** `A` from `B`.
And then `A` and `B` are independent given `S`, whatever numbers are in the tables.
-/

example {V : Type} [Fintype V] [DecidableEq V] {α : V → Type} [∀ v, Fintype (α v)]
    [∀ v, DecidableEq (α v)] (N : Network α ℚ) {A B S : Finset V}
    (h : DSeparated N.graph (A : Set V) B S) : CondIndep N.joint A B S :=
  N.condIndep_of_dSeparated h

/-!
The definition speaks about all ways that visit no variable twice. In a larger picture there can be
very many of them. The library has a search that answers the question for finite graphs without
directed circles, and does not go through all ways. It is proved to be correct
(`dSeparated_iff_separates`).
-/

/-- Street and sprinkler: separated if nothing is known, connected if the lawn is known, and
separated again if one also knows whether it has rained. -/
example : separates picture {street} {sprinkler} ∅ = true ∧
    separates picture {street} {sprinkler} {lawn} = false ∧
    separates picture {street} {sprinkler} {lawn, rain} = true := by decide +kernel

example : CondIndep garden.joint {street} {sprinkler} {lawn, rain} :=
  garden.condIndep_of_dSeparated
    ((dSeparated_iff_separates garden.acyclic).mpr (by decide +kernel))

/-!
What if there is a way that is not blocked? Then one can choose the numbers so that the variables
are dependent, provided that each variable has at least two values. This is a theorem too, but it is
not proved in this library.

# When does a picture fit?

Suppose that somebody gives you probabilities for all states of the world, and a picture without
directed circles. Do they fit together? There are two ways to ask this:

* Can one fill in the tables so that the network has these probabilities?
* Is everything independent that the picture says is independent?

The answers are always the same.
-/

example {V : Type} [Fintype V] [DecidableEq V] {α : V → Type} [∀ v, Fintype (α v)]
    [∀ v, DecidableEq (α v)] {G : Digraph V} {p : (∀ v, α v) → ℚ}
    (hG : WellFounded G.Adj) (hp : IsDistribution p) :
    Factorizes G p ↔ GlobalMarkov G p := factorizes_iff_globalMarkov hG hp

/-!
It is even enough to check one thing for each variable: that it is independent of everything that is
not an effect of it, given its parents (`factorizes_iff_localMarkov`).

Notice that nothing here says that the arrows are causes. “Rain → street” and “street → rain” say
the same about probabilities. What happens if somebody *makes* the street wet with a hose is another
question. It belongs to the library
[causal-models](https://moenarch-research.github.io/causal-models/).

# The same news twice

How strongly does the wet street speak for rain? Compare how probable it is with rain and without:
9/10 against 1/10. The quotient 9 is called the **likelihood ratio**. Evidence multiplies the odds
by its likelihood ratio. The odds for rain were 1 to 3, so now they are 9 to 3, and the probability
is 3/4.
-/

example : likelihoodRatio garden.joint (fun x => x street) (fun x => x rain)
      (fun x => ¬ x rain) = 9 ∧
    condProb garden.joint (fun x => x rain) (fun x => x street) = 3 / 4 := by
  decide +kernel

/-!
If two observations are independent given the answer, one may multiply their ratios
(`Network.likelihoodRatio_reports`). But suppose that two neighbours tell you about the wet street,
and both have it from the same newspaper. Then their reports together are worth only as much as
one. In the theorem, `T` is the set of reports, `s` is the source, and each report is as in `x` if
and only if the source is.
-/

example {V : Type} [Fintype V] [DecidableEq V] {α : V → Type} [∀ v, Fintype (α v)]
    [∀ v, DecidableEq (α v)] {p : (∀ v, α v) → ℚ} {H H' : (∀ v, α v) → Prop}
    [DecidablePred H] [DecidablePred H'] {T : Finset V} {s : V} {x : ∀ v, α v}
    (hT : T.Nonempty) (hcopy : ∀ r ∈ T, ∀ y, p y ≠ 0 → (y r = x r ↔ y s = x s)) :
    likelihoodRatio p (Agree T x) H H' =
      likelihoodRatio p (fun y => y s = x s) H H' :=
  likelihoodRatio_copies hT hcopy

end BayesianNetworksTest.Tour
