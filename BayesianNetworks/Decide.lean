/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import BayesianNetworks.Graph
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset

/-!
# Deciding d-separation

For a finite graph with a decidable edge relation, reachability is computed by adding neighbours
until nothing changes. With it one can decide if a graph is acyclic, and if `S` d-separates `A` from
`B`: the second by a search in the moral graph.

* `mem_closure_iff`: `closure r s` consists of what is reachable from `s` along `r`.
* `decidableWellFounded`: acyclicity is decidable.
* `dSeparated_iff_separates`: the search decides d-separation.
-/

@[expose] public section

namespace BayesianNetworks

open Relation

variable {V : Type*} [Fintype V] [DecidableEq V]

section Closure

variable (r : V → V → Prop) [DecidableRel r]

/-- Add to `s` everything that is one `r`-step away. -/
def expand (s : Finset V) : Finset V := s ∪ ({v | ∃ u ∈ s, r u v} : Finset V)

/-- Everything reachable from `s` along `r`. -/
def closure (s : Finset V) : Finset V := (expand r)^[Fintype.card V] s

variable {r}

private theorem subset_expand (s : Finset V) : s ⊆ expand r s := Finset.subset_union_left

private theorem iterate_stable {s : Finset V} {k n : ℕ} (hkn : k ≤ n)
    (h : expand r ((expand r)^[k] s) = (expand r)^[k] s) : (expand r)^[n] s = (expand r)^[k] s := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ n _ ih => rw [Function.iterate_succ_apply', ih, h]

private theorem expand_closure (s : Finset V) : expand r (closure r s) = closure r s := by
  by_cases h : ∃ k ≤ Fintype.card V, expand r ((expand r)^[k] s) = (expand r)^[k] s
  · obtain ⟨k, hk, h⟩ := h
    rw [closure, iterate_stable hk h, h]
  · push Not at h
    have key : ∀ k ≤ Fintype.card V + 1, k ≤ ((expand r)^[k] s).card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact (ih (by omega)).trans_lt (Finset.card_lt_card
          ((subset_expand _).ssubset_of_ne (h k (by omega)).symm))
    have := (key _ le_rfl).trans (Finset.card_le_univ _)
    omega

/-- The closure of `s` consists of what can be reached from `s` in any number of steps. -/
theorem mem_closure_iff {s : Finset V} {v : V} :
    v ∈ closure r s ↔ ∃ u ∈ s, ReflTransGen r u v := by
  constructor
  · suffices ∀ n, v ∈ (expand r)^[n] s → ∃ u ∈ s, ReflTransGen r u v from this _
    intro n
    induction n generalizing v with
    | zero => exact fun h => ⟨v, h, .refl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact ih h
      · obtain ⟨w, hw, hwv⟩ := (Finset.mem_filter.mp h).2
        obtain ⟨u, hu, huw⟩ := ih hw
        exact ⟨u, hu, huw.tail hwv⟩
  · rintro ⟨u, hu, huv⟩
    induction huv with
    | refl =>
      suffices ∀ n, s ⊆ (expand r)^[n] s from this _ hu
      intro n
      induction n with
      | zero => exact subset_rfl
      | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (subset_expand _)
    | @tail w v _ hwv ih =>
      rw [← expand_closure]
      exact Finset.mem_union_right _ (by simpa using ⟨w, ih, hwv⟩)

end Closure

variable (G : Digraph V) [DecidableRel G.Adj]

/-- Acyclicity of a finite graph is decidable. -/
instance decidableWellFounded : Decidable (WellFounded G.Adj) :=
  decidable_of_iff (∀ v, v ∉ closure G.Adj ({w | G.Adj v w} : Finset V)) <| by
    rw [wellFounded_adj_iff]
    refine forall_congr' fun v => not_congr ?_
    rw [mem_closure_iff, TransGen.head'_iff]
    simp

/-- The vertices with a directed path into `T`. -/
def ancestorsFinset (T : Finset V) : Finset V := closure (fun u v => G.Adj v u) T

/-- The computed set of ancestors is the set `ancestors`. -/
theorem coe_ancestorsFinset (T : Finset V) :
    (ancestorsFinset G T : Set V) = ancestors G (T : Set V) := by
  ext u
  rw [Finset.mem_coe, ancestorsFinset, mem_closure_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  exact reflTransGen_swap

/-- The steps of the search: from `u` to a neighbour `v` in the moral graph of the subgraph on `W`,
if `v` is not in `S`. -/
def SearchStep (W S : Finset V) (u v : V) : Prop :=
  v ∉ S ∧ u ∈ W ∧ v ∈ W ∧ (G.Adj u v ∨ G.Adj v u ∨ ∃ c ∈ W, G.Adj u c ∧ G.Adj v c)

instance (W S : Finset V) : DecidableRel (SearchStep G W S) := fun u v =>
  inferInstanceAs (Decidable (v ∉ S ∧ u ∈ W ∧ v ∈ W ∧
    (G.Adj u v ∨ G.Adj v u ∨ ∃ c ∈ W, G.Adj u c ∧ G.Adj v c)))

/-- The search for a connection from `A` to `B` in the moral graph that avoids `S` fails. -/
def separates (A B S : Finset V) : Bool :=
  Disjoint (closure (SearchStep G (ancestorsFinset G (A ∪ B ∪ S)) S) (A \ S)) (B \ S)

variable {G}

/-- The search decides d-separation. -/
theorem dSeparated_iff_separates (hG : WellFounded G.Adj) {A B S : Finset V} :
    DSeparated G (A : Set V) B S ↔ separates G A B S = true := by
  rw [dSeparated_iff_moralSeparated hG, separates, decide_eq_true_iff, Finset.disjoint_left]
  set W := ancestorsFinset G (A ∪ B ∪ S) with hWdef
  have hW : (W : Set V) = ancestors G (A ∪ B ∪ S : Set V) := by
    rw [hWdef, coe_ancestorsFinset]; simp [Set.union_assoc]
  unfold MoralSeparated
  rw [← hW]
  constructor
  · intro h b hb hbB
    obtain ⟨a, ha, hab⟩ := mem_closure_iff.mp hb
    obtain ⟨haA, haS⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hbB, hbS⟩ := Finset.mem_sdiff.mp hbB
    suffices ∃ p : (moralGraph (restrict G (W : Set V))).Walk a b, ∀ s ∈ S, s ∉ p.support by
      obtain ⟨p, hp⟩ := this
      obtain ⟨s, hs, hs'⟩ := h a haA b hbB p
      exact hp s hs hs'
    clear ha hb hbB h haA
    induction hab using ReflTransGen.head_induction_on with
    | refl => exact ⟨.nil, fun s hs hs' => hbS (by simp at hs'; exact hs' ▸ hs)⟩
    | @head u v huv _ ih =>
      obtain ⟨hvS, huW, hvW, huv⟩ := huv
      obtain ⟨p, hp⟩ := ih hvS
      by_cases hne : u = v
      · subst hne; exact ⟨p, hp⟩
      refine ⟨.cons ⟨hne, ?_⟩ p, fun s hs hs' => ?_⟩
      · exact huv.imp (⟨·, huW, hvW⟩) (Or.imp (⟨·, hvW, huW⟩)
          fun ⟨c, hc, h1, h2⟩ => ⟨c, ⟨h1, huW, hc⟩, ⟨h2, hvW, hc⟩⟩)
      · rcases List.mem_cons.mp hs' with rfl | hs'
        exacts [haS hs, hp s hs hs']
  · intro h a ha b hb p
    by_contra! hp
    have hbS : b ∉ S := fun hs => hp b hs (by simp)
    refine h (mem_closure_iff.mpr ⟨a, Finset.mem_sdiff.mpr ⟨ha, fun hs => hp a hs (by simp)⟩, ?_⟩)
      (Finset.mem_sdiff.mpr ⟨hb, hbS⟩)
    clear ha hb h
    induction p with
    | nil => exact .refl
    | @cons u v _ huv p ih =>
      refine .head ?_ (ih (fun s hs hs' => hp s hs (List.mem_cons_of_mem _ hs')) hbS)
      have hvS : v ∉ S := fun hs => hp v hs (List.mem_cons_of_mem _ (by simp))
      obtain ⟨-, h | h | ⟨c, h1, h2⟩⟩ := huv
      · exact ⟨hvS, h.2.1, h.2.2, .inl h.1⟩
      · exact ⟨hvS, h.2.2, h.2.1, .inr (.inl h.1)⟩
      · exact ⟨hvS, h1.2.1, h2.2.1, .inr (.inr ⟨c, h1.2.2, h1.1, h2.1⟩)⟩

/-- d-separation in a finite acyclic graph is decidable. -/
@[implicit_reducible]
def decidableDSeparated (hG : WellFounded G.Adj) (A B S : Finset V) :
    Decidable (DSeparated G (A : Set V) B S) :=
  decidable_of_iff _ (dSeparated_iff_separates hG).symm

end BayesianNetworks
