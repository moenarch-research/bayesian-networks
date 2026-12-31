/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import BayesianNetworks.Network

/-!
# Markov properties

Let `p` be a probability distribution on the assignments and `G` an acyclic directed graph on the
variables. Three properties are equivalent:

* `Factorizes`: `p` is the joint distribution of a Bayesian network with graph `G`;
* `LocalMarkov`: each variable is independent of its nondescendants given its parents;
* `GlobalMarkov`: whenever `S` d-separates `A` from `B`, the variables in `A` are independent of
  those in `B` given those in `S`.

No positivity is assumed. Where the parents have probability zero, the table of the network is
chosen arbitrarily.

* `Network.condProb_eq_factor`: the tables of a network are the conditional probabilities of its
  joint distribution.
* `factorizes_iff_localMarkov`, `factorizes_iff_globalMarkov`: the equivalence.

## References

* J. Pearl, *Probabilistic Reasoning in Intelligent Systems*, Morgan Kaufmann, 1988, chapter 3
* S. L. Lauritzen, A. P. Dawid, B. N. Larsen and H.-G. Leimer, *Independence properties of directed
  Markov fields*, Networks 20 (1990)
-/

@[expose] public section

namespace BayesianNetworks

open Relation

variable {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*} [∀ v, Fintype (α v)]
  [∀ v, DecidableEq (α v)] {R : Type*} [Field R] [LinearOrder R]

/-- `p` is the joint distribution of a Bayesian network with graph `G`. -/
def Factorizes (G : Digraph V) (p : (∀ v, α v) → R) : Prop :=
  ∃ N : Network α R, N.graph = G ∧ N.joint = p

open scoped Classical in
/-- The local Markov property: each variable is independent of its nondescendants given its
parents. The parents are nondescendants themselves. To leave them out makes no difference, see
`localMarkov_iff_sdiff`. -/
def LocalMarkov (G : Digraph V) (p : (∀ v, α v) → R) : Prop :=
  ∀ v, CondIndep p {v} (nondescendants G v).toFinset (parents G v).toFinset

/-- The global Markov property: d-separated sets of variables are independent. -/
def GlobalMarkov (G : Digraph V) (p : (∀ v, α v) → R) : Prop :=
  ∀ A B S : Finset V, DSeparated G (A : Set V) B S → CondIndep p A B S

variable [IsStrictOrderedRing R] {G : Digraph V} {p : (∀ v, α v) → R}

open scoped Classical in
/-- The local Markov property says the same if the parents are left out of the nondescendants. -/
theorem localMarkov_iff_sdiff (hp : 0 ≤ p) : LocalMarkov G p ↔
    ∀ v, CondIndep p {v} ((nondescendants G v).toFinset \ (parents G v).toFinset)
      (parents G v).toFinset := by
  refine forall_congr' fun v => ⟨fun h => h.mono subset_rfl Finset.sdiff_subset, fun h => ?_⟩
  have h1 := CondIndep.contraction hp (C := (parents G v).toFinset) (by rwa [Finset.union_self])
    (condIndep_self_right p {v} _)
  refine h1.mono subset_rfl fun u hu => ?_
  by_cases hu' : u ∈ (parents G v).toFinset <;> simp_all

/-- The tables of a network are the conditional probabilities of its joint distribution: if the
values of the parents of `v` in `x` have positive probability, then the probability of the value of
`v` given these is the table entry. -/
theorem Network.condProb_eq_factor (N : Network α R) (v : V) (x : ∀ v, α v) {P : Finset V}
    (hP : (P : Set V) = parents N.graph v) (h0 : prob N.joint (Agree P x) ≠ 0) :
    condProb N.joint (fun y => y v = x v) (Agree P x) = N.factor v x := by
  classical
  have hP' : ∀ u, u ∈ P ↔ N.graph.Adj u v := fun u => by
    rw [← Finset.mem_coe, hP]; rfl
  let W : Finset V := {u | u ∈ ancestors N.graph (parents N.graph v)}
  have hWmem : ∀ u, u ∈ W ↔ u ∈ ancestors N.graph (parents N.graph v) := by simp [W]
  have hW : IsAncestral N.graph (W : Set V) := fun u w huw hw =>
    (hWmem u).mpr (isAncestral_ancestors huw ((hWmem w).mp hw))
  have hPW : P ⊆ W := fun u hu => (hWmem u).mpr (subset_ancestors ((hP' u).mp hu))
  have hv : v ∉ W := fun h => by
    obtain ⟨u, hu, hvu⟩ := (hWmem v).mp h
    exact not_adj_of_reaches N.acyclic hvu hu
  have hW' : IsAncestral N.graph (insert v W : Finset V) := by
    intro u w huw hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact Finset.mem_insert_of_mem (hPW ((hP' u).mpr huw))
    · exact Finset.mem_insert_of_mem (hW huw hw)
  have key := prob_agree_eq_mul (p := N.joint) hPW x (E := fun y => y v = x v)
    (F := fun _ => True) (c := N.factor v x) fun y hy => by
      have e1 : prob N.joint (fun z => Agree W y z ∧ z v = x v) =
          prob N.joint (Agree (insert v W) (Function.update y v (x v))) := prob_congr fun z => by
        rw [agree_insert, Function.update_self, and_comm]
        refine and_congr_right fun _ => forall₂_congr fun w hw => ?_
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hw hv)]
      have e2 : prob N.joint (fun z => Agree W y z ∧ True) = prob N.joint (Agree W y) :=
        prob_congr fun z => by rw [and_true]
      rw [e1, e2, N.prob_agree hW', N.prob_agree hW, Finset.prod_insert hv]
      congr 1
      · refine N.factor_congr (by simp) fun u hu => ?_
        have hne := ne_of_mem_of_not_mem (hPW ((hP' u).mpr hu)) hv
        rw [Function.update_of_ne hne, hy u ((hP' u).mpr hu)]
      · refine Finset.prod_congr rfl fun w hw => N.factor_congr ?_ fun u hu => ?_
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hw hv)]
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem (hW hu hw) hv)]
  rw [condProb, div_eq_iff h0]
  simpa [and_comm] using key

/-- The joint distribution of a network has the global Markov property. -/
theorem Factorizes.globalMarkov (h : Factorizes G p) : GlobalMarkov G p := by
  obtain ⟨N, rfl, rfl⟩ := h
  exact fun _ _ _ => N.condIndep_of_dSeparated

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The global Markov property implies the local one. -/
theorem GlobalMarkov.localMarkov (hG : WellFounded G.Adj) (h : GlobalMarkov G p) :
    LocalMarkov G p := by
  classical
  intro v
  refine h _ _ _ ?_
  simpa using dSeparated_parents hG v

omit [DecidableEq V] in
/-- A nonempty finite set of vertices contains a vertex without children in the set. -/
private theorem exists_sink (hG : WellFounded G.Adj) {W : Finset V} (hW : W.Nonempty) :
    ∃ v ∈ W, ∀ w ∈ W, ¬ G.Adj v w := by
  have : Std.Irrefl (Function.swap (TransGen G.Adj)) :=
    ⟨fun v => (wellFounded_adj_iff.mp hG) v⟩
  have : IsTrans V (Function.swap (TransGen G.Adj)) := ⟨fun _ _ _ h h' => h'.trans h⟩
  obtain ⟨v, hv, h⟩ := (Finite.wellFounded_of_trans_of_irrefl
    (Function.swap (TransGen G.Adj))).has_min (W : Set V) hW
  exact ⟨v, hv, fun w hw hvw => h w hw (.single hvw)⟩

/-- A distribution with the local Markov property is the joint distribution of a network. -/
theorem LocalMarkov.factorizes (hG : WellFounded G.Adj) (hp : IsDistribution p)
    (h : LocalMarkov G p) : Factorizes G p := by
  classical
  -- the event that the parents of `v` have the values `q`
  let E (v : V) (q : ∀ u : {u // G.Adj u v}, α u) (y : ∀ v, α v) : Prop := ∀ u, y u.1 = q u
  obtain ⟨x₀⟩ : Nonempty (∀ v, α v) := by
    by_contra! h'
    simpa using hp.sum_eq_one
  let N : Network α R :=
    { graph := G
      acyclic := hG
      table := fun v q a => if prob p (E v q) = 0 then (if a = x₀ v then 1 else 0)
        else condProb p (fun y => y v = a) (E v q)
      table_nonneg := fun v q a => by
        split_ifs
        · exact zero_le_one
        · exact le_rfl
        · exact div_nonneg (prob_nonneg hp.nonneg) (prob_nonneg hp.nonneg)
      table_sum := fun v q => by
        split_ifs with h0
        · simp
        · rw [sum_condProb fun y : ∀ v, α v => y v]
          simp [h0] }
  refine ⟨N, rfl, funext fun x => ?_⟩
  have hmem (u v : V) : u ∈ (parents G v).toFinset ↔ G.Adj u v := by
    rw [Set.mem_toFinset]; rfl
  have hE (v : V) (y : ∀ v, α v) :
      E v (fun u => x u) y ↔ Agree (parents G v).toFinset x y := by
    simp only [E, Agree, hmem, Subtype.forall]
  have hf (v : V) : N.factor v x = if prob p (Agree (parents G v).toFinset x) = 0 then
      (if x v = x₀ v then 1 else 0)
      else condProb p (fun y => y v = x v) (Agree (parents G v).toFinset x) := by
    have e1 := prob_congr (p := p) (hE v)
    have e2 : condProb p (fun y => y v = x v) (E v fun u => x u) =
        condProb p (fun y => y v = x v) (Agree (parents G v).toFinset x) := by
      unfold condProb
      rw [e1, prob_congr fun y => and_congr_right fun _ => hE v y]
    change (if prob p (E v fun u => x u) = 0 then _ else _) = _
    rw [e1, e2]
  suffices ∀ (n : ℕ) (W : Finset V), W.card = n → IsAncestral G (W : Set V) →
      prob p (Agree W x) = ∏ v ∈ W, N.factor v x by
    have h1 := this _ Finset.univ rfl fun _ _ _ _ => by simp
    rw [Network.joint, ← h1, prob_congr fun y => agree_univ, prob_eq_sum_ite, Finset.sum_ite_eq']
    simp
  intro n
  induction n with
  | zero =>
    intro W hW _
    obtain rfl := Finset.card_eq_zero.mp hW
    rw [prob_congr fun y => iff_true_intro agree_empty, prob_true, hp.sum_eq_one]
    simp
  | succ n ih =>
    intro W hn hW
    obtain ⟨v, hv, hsink⟩ := exists_sink hG (Finset.card_pos.mp (hn ▸ n.succ_pos : 0 < W.card))
    have hW' : IsAncestral G (W.erase v : Set V) := by
      intro u w huw hw
      have hw := Finset.mem_erase.mp (Finset.mem_coe.mp hw)
      have hu : u ∈ W := hW huw hw.2
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h' => hsink w hw.2 (h' ▸ huw), hu⟩)
    have hnd : W.erase v ⊆ (nondescendants G v).toFinset := by
      intro u hu
      rw [Set.mem_toFinset]
      intro hvu
      obtain ⟨hne, huW⟩ := Finset.mem_erase.mp hu
      rcases ReflTransGen.cases_head hvu with rfl | ⟨w, hvw, hwu⟩
      · exact hne rfl
      · refine hsink w ?_ hvw
        exact hW.ancestors_subset (T := W) subset_rfl ⟨u, huW, hwu⟩
    have hpar : (parents G v).toFinset ⊆ W.erase v := by
      intro u hu
      have hu : G.Adj u v := (hmem u v).mp hu
      exact Finset.mem_erase.mpr ⟨fun h' => not_adj_of_reaches hG .refl (h' ▸ hu), hW hu hv⟩
    have hci := (h v).mono subset_rfl hnd x x x
    have e1 : prob p (fun y => Agree {v} x y ∧ Agree (W.erase v) x y ∧
        Agree (parents G v).toFinset x y) = prob p (Agree W x) := prob_congr fun y => by
      conv_rhs => rw [← Finset.insert_erase hv, agree_insert]
      rw [agree_singleton]
      exact ⟨fun h' => ⟨h'.1, h'.2.1⟩, fun h' => ⟨h'.1, h'.2, h'.2.mono hpar⟩⟩
    have e2 : prob p (fun y => Agree (W.erase v) x y ∧ Agree (parents G v).toFinset x y) =
        prob p (Agree (W.erase v) x) :=
      prob_congr fun y => ⟨fun h' => h'.1, fun h' => ⟨h', h'.mono hpar⟩⟩
    have e3 : prob p (fun y => Agree {v} x y ∧ Agree (parents G v).toFinset x y) =
        prob p (fun y => y v = x v ∧ Agree (parents G v).toFinset x y) :=
      prob_congr fun y => by rw [agree_singleton]
    rw [e1, e2, e3] at hci
    have hih := ih (W.erase v) (by rw [Finset.card_erase_of_mem hv, hn]; rfl) hW'
    rw [← Finset.mul_prod_erase W _ hv, ← hih, hf]
    split_ifs with h0 h1
    · rw [one_mul, prob_eq_zero_of_imp hp.nonneg (fun y h' => h'.mono (hpar.trans
        (Finset.erase_subset _ _))) h0, prob_eq_zero_of_imp hp.nonneg (fun y h' => h'.mono hpar) h0]
    · rw [zero_mul, prob_eq_zero_of_imp hp.nonneg (fun y h' => h'.mono (hpar.trans
        (Finset.erase_subset _ _))) h0]
    · rw [condProb, div_mul_eq_mul_div, eq_div_iff h0, hci]

/-- A distribution is the joint distribution of a network with graph `G` iff each variable is
independent of its nondescendants given its parents. -/
theorem factorizes_iff_localMarkov (hG : WellFounded G.Adj) (hp : IsDistribution p) :
    Factorizes G p ↔ LocalMarkov G p :=
  ⟨fun h => h.globalMarkov.localMarkov hG, fun h => h.factorizes hG hp⟩

/-- A distribution is the joint distribution of a network with graph `G` iff d-separated sets of
variables are independent. -/
theorem factorizes_iff_globalMarkov (hG : WellFounded G.Adj) (hp : IsDistribution p) :
    Factorizes G p ↔ GlobalMarkov G p :=
  ⟨fun h => h.globalMarkov, fun h => (h.localMarkov hG).factorizes hG hp⟩

end BayesianNetworks
