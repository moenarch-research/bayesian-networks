# bayesian-networks

[![CI](https://github.com/moenarch-research/bayesian-networks/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/bayesian-networks/actions/workflows/ci.yml)

Bayesian networks over finitely many finite variables, with the soundness of d-separation, in Lean 4 on top of Mathlib.

**[Tour with examples](https://moenarch-research.github.io/bayesian-networks/)** · [all definitions and theorems](https://moenarch-research.github.io/bayesian-networks/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`BayesianNetworks.Probability`](BayesianNetworks/Probability.lean) | finite distributions, conditional probability, Bayes’ rule; conditional independence of sets of variables and its rules |
| [`BayesianNetworks.Graph`](BayesianNetworks/Graph.lean) | trails, colliders and d-separation; the moral graph; d-separation as separation in the moral graph of an ancestral set |
| [`BayesianNetworks.Network`](BayesianNetworks/Network.lean) | networks as acyclic graphs with probability tables; the joint distribution; d-separation implies independence |
| [`BayesianNetworks.Markov`](BayesianNetworks/Markov.lean) | factorisation, the local and the global Markov property are equivalent |
| [`BayesianNetworks.Decide`](BayesianNetworks/Decide.lean) | a decision procedure for d-separation, usable with `decide` |
| [`BayesianNetworks.Evidence`](BayesianNetworks/Evidence.lean) | likelihood ratios and posterior odds; independent reports multiply, copies of one report do not |

For example:

```lean
theorem dSeparated_iff_moralSeparated (hG : WellFounded G.Adj) :
    DSeparated G A B S ↔ MoralSeparated G A B S

theorem Network.condIndep_of_dSeparated {A B S : Finset V}
    (h : DSeparated N.graph (A : Set V) B S) : CondIndep N.joint A B S

theorem factorizes_iff_localMarkov (hG : WellFounded G.Adj) (hp : IsDistribution p) :
    Factorizes G p ↔ LocalMarkov G p
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "BayesianNetworks"
git = "https://github.com/moenarch-research/bayesian-networks"
rev = "v0.1.0"
```

Then `import BayesianNetworks`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

There are finitely many variables, each with finitely many values. Probabilities are in any ordered field, so examples over `ℚ` can be computed. No distribution is assumed to be positive.

Completeness of d-separation is not proved. It says that for sets that are not d-separated some network with the graph makes them dependent. The tests check this only for graphs with three vertices.

Interventions, learning, and efficient algorithms for inference are not covered. The decision procedure for d-separation is meant for small graphs.

## Related work

* [formal-papers](https://github.com/google-deepmind/formal-papers), a large collection of formalised papers, proves that factorisation and the global, the local and the ordered Markov property are equivalent, and that d-separation is complete, which is missing here. It also treats Markov equivalence of graphs, Markov random fields and belief propagation.
* [Causal-Inference-Lean](https://github.com/adamrsophie/Causal-Inference-Lean) has d-separation with a decision procedure, the Markov properties, completeness, and the discovery of graphs from independences, as a basis for causal inference.
* [CausalSmith](https://github.com/Jiyuan-Tan/CausalSmith) has d-separation and the global Markov property for causal models with general measures.
* [factored-space-models-lean](https://github.com/holgerdell/factored-space-models-lean) relates d-separation to structural independence in factored spaces.
* [MeTTapedia](https://github.com/zariuq/MeTTapedia) proves that d-separation is separation in the moral graph of an ancestral set.
* [open-causal-science](https://github.com/snu-causality-lab/open-causal-science) checks results of papers on graphical models, among them d-separation in small graphs.

In this library probabilities are in any ordered field, so the numbers of an example over `ℚ` are computed by `decide`. It also has likelihood ratios of independent and of copied reports.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

The tests compare the decision procedure with a search through all trails, for all 1536 queries between two different vertices on the 64 graphs on 0, 1, 2, 3 with edges from smaller to larger numbers. Up to renaming these are all acyclic graphs with four vertices. On graphs with three vertices they compare d-separation with independence in networks with generic tables. The number of d-separated queries was compared with that of a separate implementation.

## References

* J. Pearl, *Probabilistic Reasoning in Intelligent Systems*, Morgan Kaufmann, 1988
* T. Verma and J. Pearl, *Causal networks: semantics and expressiveness*, Conference on Uncertainty in Artificial Intelligence (1988)
* S. L. Lauritzen, A. P. Dawid, B. N. Larsen and H.-G. Leimer, *Independence properties of directed Markov fields*, Networks 20 (1990)
* A. P. Dawid, *Conditional independence in statistical theory*, Journal of the Royal Statistical Society B 41 (1979)
* I. J. Good, *Probability and the Weighing of Evidence*, Griffin, 1950

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
