/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Set.Insert
public import Mathlib.Logic.Relation

/-!
# d-separation

Let `G` be a directed graph without directed cycles, given as `hG : WellFounded G.Adj`. A trail is a
sequence of distinct vertices in which neighbours are joined by an edge in one or the other
direction. An inner vertex `m` of a trail is a collider if both of its edges on the trail point to
it. A trail is active given `S` if every collider on it is in `S` or has a descendant in `S`, and
every other inner vertex is outside of `S`. Two sets of vertices are d-separated by `S` if no active
trail joins them.

* `dSeparated_iff_moralSeparated`: d-separation by `S` is separation by `S` in the moral graph of
  the smallest ancestral set that contains all vertices in question.
* `exists_activeTrail_of_walk`: it makes no difference if a trail may visit a vertex more than once.
* `dSeparated_parents`: the parents of `v` separate `v` from its other nondescendants.

Pearl defines this for disjoint sets. Here the sets may overlap. A trail with an end in `S` counts
as blocked, so only the vertices outside of `S` matter; a vertex outside of `S` is not separated
from itself. This fits `CondIndep`, where a variable is independent of itself only if it is
constant.

## References

* J. Pearl, *Probabilistic Reasoning in Intelligent Systems*, Morgan Kaufmann, 1988, chapter 3
* S. L. Lauritzen, A. P. Dawid, B. N. Larsen and H.-G. Leimer, *Independence properties of directed
  Markov fields*, Networks 20 (1990)
-/

@[expose] public section

namespace BayesianNetworks

open Relation

variable {V : Type*} (G : Digraph V)

/-- The parents of `v`: the vertices with an edge to `v`. -/
def parents (v : V) : Set V := {u | G.Adj u v}

/-- The vertices from which a directed path, possibly of length zero, leads into `T`. In
particular `T ⊆ ancestors G T`. -/
def ancestors (T : Set V) : Set V := {u | ∃ v ∈ T, ReflTransGen G.Adj u v}

/-- The vertices that no directed path from `v` reaches. This excludes `v` itself. -/
def nondescendants (v : V) : Set V := {u | ¬ ReflTransGen G.Adj v u}

/-- The set `W` contains all parents of its members. -/
def IsAncestral (W : Set V) : Prop := ∀ ⦃u v⦄, G.Adj u v → v ∈ W → u ∈ W

/-- `m` is a collider between `u` and `w`: both edges point to `m`. -/
def Collider (u m w : V) : Prop := G.Adj u m ∧ G.Adj w m

/-- The step from `u` over `m` to `w` is not blocked by `S`: if `m` is a collider then it is in `S`
or has a descendant in `S`, and otherwise it is not in `S`. -/
def Unblocked (S : Set V) (u m w : V) : Prop :=
  (Collider G u m w → m ∈ ancestors G S) ∧ (¬ Collider G u m w → m ∉ S)

/-- The list `l` is a trail from `a` to `b` that is active given `S`. -/
structure ActiveTrail (S : Set V) (a b : V) (l : List V) : Prop where
  /-- it starts in `a` -/
  head : l.head? = some a
  /-- it ends in `b` -/
  last : l.getLast? = some b
  /-- neighbours are joined by an edge in one or the other direction -/
  chain : l.IsChain fun u v => G.Adj u v ∨ G.Adj v u
  /-- no vertex occurs twice -/
  nodup : l.Nodup
  /-- no inner vertex blocks it -/
  unblocked : ∀ u m w, [u, m, w] <:+: l → Unblocked G S u m w
  /-- the first vertex is not given -/
  head_notMem : a ∉ S
  /-- the last vertex is not given -/
  last_notMem : b ∉ S

/-- `S` d-separates `A` from `B`: no trail from `A` to `B` is active given `S`. -/
def DSeparated (A B S : Set V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ l, ¬ ActiveTrail G S a b l

/-- The subgraph of the edges with both ends in `W`. -/
def restrict (W : Set V) : Digraph V where
  Adj u v := G.Adj u v ∧ u ∈ W ∧ v ∈ W

/-- The moral graph: two different vertices are joined if there is an edge between them in one or
the other direction, or if they have a child in common. -/
def moralGraph : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.Adj u v ∨ G.Adj v u ∨ ∃ c, G.Adj u c ∧ G.Adj v c)
  symm := ⟨fun _ _ ⟨h, h'⟩ => ⟨h.symm, by
    rcases h' with h | h | ⟨c, h1, h2⟩
    exacts [.inr (.inl h), .inl h, .inr (.inr ⟨c, h2, h1⟩)]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `S` separates `A` from `B` in the moral graph of the smallest ancestral set that contains
`A ∪ B ∪ S`: every walk from `A` to `B` meets `S`. -/
def MoralSeparated (A B S : Set V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ p : (moralGraph (restrict G (ancestors G (A ∪ B ∪ S)))).Walk a b,
    ∃ s ∈ S, s ∈ p.support

variable {G}

section Ancestors

variable {S T : Set V} {u v : V}

/-- Every vertex of `T` counts as an ancestor of `T`. -/
theorem subset_ancestors : T ⊆ ancestors G T := fun v hv => ⟨v, hv, .refl⟩

/-- A larger set has more ancestors. -/
theorem ancestors_mono (h : S ⊆ T) : ancestors G S ⊆ ancestors G T :=
  fun _ ⟨v, hv, huv⟩ => ⟨v, h hv, huv⟩

/-- What reaches an ancestor of `T` is an ancestor of `T`. -/
theorem mem_ancestors_of_reaches (h : ReflTransGen G.Adj u v) (hv : v ∈ ancestors G T) :
    u ∈ ancestors G T :=
  let ⟨w, hw, hvw⟩ := hv; ⟨w, hw, h.trans hvw⟩

/-- The ancestors of a set form an ancestral set. -/
theorem isAncestral_ancestors : IsAncestral G (ancestors G T) :=
  fun _ _ h => mem_ancestors_of_reaches (.single h)

/-- `ancestors G T` is the smallest ancestral set that contains `T`. -/
theorem IsAncestral.ancestors_subset {W : Set V} (hW : IsAncestral G W) (h : T ⊆ W) :
    ancestors G T ⊆ W := by
  rintro u ⟨v, hv, huv⟩
  induction huv using ReflTransGen.head_induction_on with
  | refl => exact h hv
  | head h' _ ih => exact hW h' ih

/-- On finitely many vertices, a graph is well-founded iff it has no directed cycle. -/
theorem wellFounded_adj_iff [Finite V] : WellFounded G.Adj ↔ ∀ v, ¬ TransGen G.Adj v v := by
  refine ⟨fun h v => h.transGen.irrefl.irrefl v, fun h => ?_⟩
  have : Std.Irrefl (TransGen G.Adj) := ⟨h⟩
  exact Subrelation.wf (r := TransGen G.Adj) .single (Finite.wellFounded_of_trans_of_irrefl _)

/-- An edge is not on a directed cycle. -/
theorem not_adj_of_reaches (hG : WellFounded G.Adj) (h : ReflTransGen G.Adj u v) :
    ¬ G.Adj v u :=
  fun h' => hG.transGen.irrefl.irrefl v (.head' h' h)

/-- In an acyclic graph no edge has a reverse edge. -/
theorem not_adj_symm (hG : WellFounded G.Adj) (h : G.Adj u v) : ¬ G.Adj v u :=
  not_adj_of_reaches hG (.single h)

end Ancestors

section Walks

variable {S : Set V} {a b u v w : V} {l : List V}

/-- Whether a step is blocked does not depend on the direction in which it is read. -/
theorem Unblocked.symm (h : Unblocked G S u v w) : Unblocked G S w v u :=
  ⟨fun hc => h.1 hc.symm, fun hc => h.2 fun hc' => hc hc'.symm⟩

/-- A step over `v` that uses an edge out of `v` on the left is not blocked if `v` is not given. -/
theorem unblocked_of_adj_left (hG : WellFounded G.Adj) (h : G.Adj v u) (hv : v ∉ S) :
    Unblocked G S u v w :=
  ⟨fun hc => (not_adj_symm hG h hc.1).elim, fun _ => hv⟩

/-- A step over `v` that uses an edge out of `v` on the right is not blocked if `v` is not given. -/
theorem unblocked_of_adj_right (hG : WellFounded G.Adj) (h : G.Adj v w) (hv : v ∉ S) :
    Unblocked G S u v w :=
  (unblocked_of_adj_left hG h hv).symm

variable (G S) in
/-- The list `l` is an active trail, except that vertices may be repeated and the ends may be in
`S`. -/
inductive ActiveWalk : V → V → List V → Prop
  /-- a single vertex -/
  | single (a : V) : ActiveWalk a a [a]
  /-- a single edge -/
  | pair {a b : V} (h : G.Adj a b ∨ G.Adj b a) : ActiveWalk a b [a, b]
  /-- one more edge at the start -/
  | cons {a u v b : V} {l : List V} (h : G.Adj a u ∨ G.Adj u a) (hu : Unblocked G S a u v)
      (hl : ActiveWalk u b (u :: v :: l)) : ActiveWalk a b (a :: u :: v :: l)

namespace ActiveWalk

/-- A walk from `a` starts with `a`. -/
theorem head_eq (h : ActiveWalk G S a b l) : ∃ t, l = a :: t := by
  cases h <;> exact ⟨_, rfl⟩

/-- A walk to `b` ends with `b`. -/
theorem last_eq (h : ActiveWalk G S a b l) : l.getLast? = some b := by
  induction h with
  | single | pair => simp
  | cons _ _ _ ih => simpa using ih

/-- A walk without its first vertex is a walk. -/
theorem tail (h : ActiveWalk G S a b (a :: u :: l)) : ActiveWalk G S u b (u :: l) := by
  cases h with
  | pair => exact .single _
  | cons _ _ hl => exact hl

/-- The first two vertices of a walk are joined by an edge. -/
theorem adj (h : ActiveWalk G S a b (a :: u :: l)) : G.Adj a u ∨ G.Adj u a := by
  cases h <;> assumption

/-- The second vertex of a walk with three or more vertices does not block it. -/
theorem unblocked (h : ActiveWalk G S a b (a :: u :: v :: l)) : Unblocked G S a u v := by
  cases h; assumption

/-- Add an edge at the start. -/
theorem cons' (h : ActiveWalk G S u b (u :: l)) (ha : G.Adj a u ∨ G.Adj u a)
    (hu : ∀ v ∈ l.head?, Unblocked G S a u v) : ActiveWalk G S a b (a :: u :: l) := by
  cases l with
  | nil => cases h; exact .pair ha
  | cons v l => exact .cons ha (hu v (by simp)) h

/-- The part of a walk from an inner vertex on. -/
theorem of_append {l' : List V} (h : ActiveWalk G S a b (l' ++ u :: l)) :
    ActiveWalk G S u b (u :: l) := by
  induction l' generalizing a with
  | nil =>
    obtain ⟨t, ht⟩ := h.head_eq
    rw [List.nil_append] at h ht
    obtain ⟨rfl, -⟩ := List.cons.inj ht
    exact h
  | cons x l' ih =>
    obtain ⟨t, ht⟩ := h.head_eq
    obtain ⟨rfl, -⟩ := List.cons.inj ht
    cases l' with
    | nil => exact h.tail
    | cons y l' => exact ih h.tail

/-- An active walk, described as in `ActiveTrail` and without the conditions on repetitions and
ends. -/
theorem iff : ActiveWalk G S a b l ↔ l.head? = some a ∧ l.getLast? = some b ∧
    (l.IsChain fun u v => G.Adj u v ∨ G.Adj v u) ∧
      ∀ u m w, [u, m, w] <:+: l → Unblocked G S u m w := by
  constructor
  · intro h
    refine ⟨by obtain ⟨t, rfl⟩ := h.head_eq; rfl, h.last_eq, ?_, ?_⟩
    · induction h with
      | single => simp
      | pair h => simpa using h
      | cons h _ _ ih => exact .cons_cons h ih
    · induction h with
      | single => intro u m w h; simpa using h.length_le
      | pair => intro u m w h; simpa using h.length_le
      | cons _ hu _ ih =>
        intro u m w h
        rcases List.infix_cons_iff.mp h with h | h
        · simp only [List.cons_prefix_cons] at h
          obtain ⟨rfl, rfl, rfl, -⟩ := h
          exact hu
        · exact ih u m w h
  · rintro ⟨h1, h2, h3, h4⟩
    induction l generalizing a with
    | nil => simp at h1
    | cons x l ih =>
      obtain rfl : x = a := by simpa using h1
      cases l with
      | nil => obtain rfl : x = b := by simpa using h2
               exact .single x
      | cons y l =>
        rw [List.isChain_cons_cons] at h3
        refine (ih rfl (by simpa using h2) h3.2 fun u m w h => h4 u m w (List.infix_cons h)).cons'
          h3.1 fun v hv => ?_
        obtain ⟨t, rfl⟩ : ∃ t, l = v :: t := by
          cases l with
          | nil => simp at hv
          | cons z t => exact ⟨t, by simp_all⟩
        exact h4 x y v ⟨[], t, rfl⟩

/-- An active walk can be read backwards. -/
theorem reverse (h : ActiveWalk G S a b l) : ActiveWalk G S b a l.reverse := by
  rw [iff] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by simpa using h2, by simpa using h1, ?_, fun u m w h => ?_⟩
  · rw [List.isChain_reverse]
    exact h3.imp fun _ _ => Or.symm
  · exact (h4 w m u (by simpa using List.reverse_infix.mpr h)).symm

/-- The part of a walk up to an inner vertex. -/
theorem take {l' : List V} (h : ActiveWalk G S a b (l ++ u :: l')) :
    ActiveWalk G S a u (l ++ [u]) := by
  have h' := h.reverse
  rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] at h'
  simpa using h'.of_append.reverse

/-- A walk that starts along an edge out of `v` follows directed edges to its end, or `v` has a
descendant in `S`. -/
theorem out (h : ActiveWalk G S v b (v :: w :: l)) (hvw : G.Adj v w) :
    v ∈ ancestors G S ∨ (v :: w :: l).IsChain G.Adj := by
  induction l generalizing v w with
  | nil => exact .inr (by simpa using hvw)
  | cons x l ih =>
    by_cases hx : G.Adj x w
    · exact .inl (isAncestral_ancestors hvw (h.unblocked.1 ⟨hvw, hx⟩))
    · rcases ih h.tail (h.tail.adj.resolve_right hx) with h' | h'
      · exact .inl (isAncestral_ancestors hvw h')
      · exact .inr (.cons_cons hvw h')

end ActiveWalk

private theorem exists_split_of_not_nodup {l : List V} (h : ¬ l.Nodup) :
    ∃ v l₁ l₂ l₃, l = l₁ ++ v :: (l₂ ++ v :: l₃) := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases hx : x ∈ l
    · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hx
      exact ⟨x, [], l₂, l₃, rfl⟩
    · obtain ⟨v, l₁, l₂, l₃, rfl⟩ := ih fun h' => h (List.nodup_cons.mpr ⟨hx, h'⟩)
      exact ⟨v, x :: l₁, l₂, l₃, rfl⟩

private theorem reaches_getLast {l : List V} (h : (v :: l).IsChain G.Adj)
    (hb : (v :: l).getLast? = some b) : ReflTransGen G.Adj v b := by
  induction l generalizing v with
  | nil => simp at hb; exact hb ▸ .refl
  | cons w l ih =>
    rw [List.isChain_cons_cons] at h
    exact .head h.1 (ih h.2 (by simpa using hb))

/-- A closed walk can be cut out of an active walk. -/
private theorem ActiveWalk.cut (hG : WellFounded G.Adj) {l₁ l₂ l₃ : List V}
    (h : ActiveWalk G S a b (l₁ ++ v :: (l₂ ++ v :: l₃))) :
    ActiveWalk G S a b (l₁ ++ v :: l₃) := by
  induction l₁ generalizing a with
  | nil =>
    obtain ⟨t, ht⟩ := h.head_eq
    obtain ⟨rfl, -⟩ := List.cons.inj ht
    exact h.of_append (l' := v :: l₂)
  | cons x l₁ ih =>
    obtain ⟨t, ht⟩ := h.head_eq
    obtain ⟨rfl, -⟩ := List.cons.inj ht
    cases l₁ with
    | cons y l₁ =>
      refine (ih h.tail).cons' h.adj fun w hw => ?_
      cases l₁ with
      | nil => obtain rfl : v = w := by simpa using hw
               exact h.unblocked
      | cons z l₁ => obtain rfl : z = w := by simpa using hw
                     exact h.unblocked
    | nil =>
      have h3 : ActiveWalk G S v b (v :: l₃) := h.tail.of_append (l' := v :: l₂)
      refine h3.cons' h.adj fun n hn => ?_
      obtain ⟨l₃, rfl⟩ : ∃ t, l₃ = n :: t := by
        cases l₃ with
        | nil => simp at hn
        | cons z t => exact ⟨t, by simp_all⟩
      cases l₂ with
      | nil =>
        have := h.tail.adj
        exact (not_adj_of_reaches hG .refl (this.elim id id)).elim
      | cons y l₂ =>
        have hy : Unblocked G S x v y := h.unblocked
        have loop : ActiveWalk G S v v (v :: y :: (l₂ ++ [v])) :=
          h.tail.take (l := v :: y :: l₂)
        refine ⟨fun hc => ?_, fun hc => ?_⟩
        · by_cases hyv : G.Adj y v
          · exact hy.1 ⟨hc.1, hyv⟩
          · refine (loop.out (loop.adj.resolve_right hyv)).resolve_right fun hd => ?_
            rw [List.isChain_cons_cons] at hd
            exact not_adj_of_reaches hG
              (reaches_getLast hd.2 (by simpa using loop.last_eq)) hd.1
        · by_cases hxv : G.Adj x v
          · obtain ⟨t, z, hz⟩ : ∃ t z, v :: y :: l₂ = t ++ [z] :=
              ⟨_, _, (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm⟩
            have hz' : Unblocked G S z v n := (ActiveWalk.iff.mp h.tail).2.2.2 z v n
              ⟨t, l₃, by
                have : v :: y :: l₂ ++ v :: n :: l₃ = t ++ [z] ++ v :: n :: l₃ := by rw [hz]
                simpa using this.symm⟩
            exact hz'.2 fun hc' => hc ⟨hxv, hc'.2⟩
          · exact hy.2 fun hc' => hxv hc'.1

/-- Every active walk between vertices outside of `S` can be shortened to an active trail. -/
theorem exists_activeTrail_of_walk (hG : WellFounded G.Adj) (h : ActiveWalk G S a b l)
    (ha : a ∉ S) (hb : b ∉ S) : ∃ l', ActiveTrail G S a b l' := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    by_cases hl : l.Nodup
    · obtain ⟨h1, h2, h3, h4⟩ := ActiveWalk.iff.mp h
      exact ⟨l, h1, h2, h3, hl, h4, ha, hb⟩
    · obtain ⟨v, l₁, l₂, l₃, rfl⟩ := exists_split_of_not_nodup hl
      exact ih _ (by subst hn; simp) (h.cut hG) rfl

/-- Every active trail is an active walk. -/
theorem ActiveTrail.activeWalk (h : ActiveTrail G S a b l) : ActiveWalk G S a b l :=
  ActiveWalk.iff.mpr ⟨h.head, h.last, h.chain, h.unblocked⟩

/-- An active trail can be read backwards. -/
theorem ActiveTrail.reverse (h : ActiveTrail G S a b l) : ActiveTrail G S b a l.reverse :=
  let ⟨h1, h2, h3, h4⟩ := ActiveWalk.iff.mp h.activeWalk.reverse
  ⟨h1, h2, h3, List.nodup_reverse.mpr h.nodup, h4, h.last_notMem, h.head_notMem⟩

end Walks

section Separation

variable {A B S : Set V}

/-- d-separation is symmetric. -/
theorem DSeparated.symm (h : DSeparated G A B S) : DSeparated G B A S :=
  fun b hb a ha _ hl => h a ha b hb _ hl.reverse

/-- d-separation passes to smaller sets on both sides. -/
theorem DSeparated.mono {A' B' : Set V} (h : DSeparated G A B S) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    DSeparated G A' B' S :=
  fun a ha b hb => h a (hA ha) b (hB hb)

/-- For d-separation it makes no difference if trails may visit a vertex more than once. -/
theorem dSeparated_iff_forall_walk (hG : WellFounded G.Adj) : DSeparated G A B S ↔
    ∀ a ∈ A, a ∉ S → ∀ b ∈ B, b ∉ S → ∀ l, ¬ ActiveWalk G S a b l :=
  ⟨fun h a ha ha' b hb hb' _ hl =>
    let ⟨_, hl'⟩ := exists_activeTrail_of_walk hG hl ha' hb'; h a ha b hb _ hl',
  fun h a ha b hb _ hl => h a ha hl.head_notMem b hb hl.last_notMem _ hl.activeWalk⟩

/-- The parents of `v` d-separate `v` from its nondescendants. -/
theorem dSeparated_parents (hG : WellFounded G.Adj) (v : V) :
    DSeparated G {v} (nondescendants G v) (parents G v) := by
  intro a ha u hu l hl
  rw [Set.mem_singleton_iff.mp ha] at hl
  have hw := hl.activeWalk
  obtain ⟨t, rfl⟩ := hw.head_eq
  cases t with
  | nil =>
    cases hw
    exact hu .refl
  | cons x t =>
    by_cases hx : G.Adj x v
    · cases t with
      | nil => cases hw; exact hl.last_notMem hx
      | cons y t => exact hw.unblocked.2 (fun hc => not_adj_symm hG hx hc.1) hx
    · rcases hw.out (hw.adj.resolve_right hx) with ⟨p, hp, h⟩ | h
      · exact not_adj_of_reaches hG h hp
      · exact hu (reaches_getLast h hw.last_eq)

private theorem exists_walk_to_ancestor (hG : WellFounded G.Adj) {u v b : V} {l : List V}
    (h : ActiveWalk G S u b (u :: l)) (huv : ReflTransGen G.Adj u v) (hu : u ∉ ancestors G S) :
    ∃ l', ActiveWalk G S v b (v :: l') := by
  induction huv generalizing l with
  | refl => exact ⟨l, h⟩
  | @tail v w huv hvw ih =>
    obtain ⟨l', h'⟩ := ih h
    refine ⟨_, h'.cons' (.inr hvw) fun x _ => unblocked_of_adj_left hG hvw fun hv => ?_⟩
    exact hu ⟨v, hv, huv⟩

private theorem exists_directed_walk (hG : WellFounded G.Adj) {u v b : V}
    (huv : G.Adj u v) (hvb : ReflTransGen G.Adj v b) (hv : v ∉ ancestors G S) :
    ∃ l, ActiveWalk G S u b (u :: v :: l) := by
  induction hvb using ReflTransGen.head_induction_on generalizing u with
  | refl => exact ⟨[], .pair (.inl huv)⟩
  | head hvx _ ih =>
    obtain ⟨l, hl⟩ := ih hvx fun hx => hv (isAncestral_ancestors hvx hx)
    exact ⟨_, .cons (.inl huv)
      (unblocked_of_adj_right hG hvx fun h => hv (subset_ancestors h)) hl⟩

/-- d-separation implies separation in the moral graph. -/
theorem DSeparated.moralSeparated (hG : WellFounded G.Adj) (h : DSeparated G A B S) :
    MoralSeparated G A B S := by
  intro a ha b hb p
  by_contra! hp
  rw [dSeparated_iff_forall_walk hG] at h
  -- an edge into a vertex with an active walk to `B` gives an active walk to `B`
  have enter {u v b : V} {l : List V} (huv : G.Adj u v) (hv : v ∈ ancestors G (A ∪ B ∪ S))
      (hb : b ∈ B) (hbS : b ∉ S) (hl : ActiveWalk G S v b (v :: l))
      (hvS' : ∀ w ∈ l.head?, ¬ G.Adj w v → v ∉ S) :
      ∃ b' ∈ B, b' ∉ S ∧ ∃ l', ActiveWalk G S u b' (u :: l') := by
    by_cases hvS : v ∈ ancestors G S
    · exact ⟨b, hb, hbS, _, hl.cons' (.inl huv) fun w hw =>
        ⟨fun _ => hvS, fun hc => hvS' w hw fun h' => hc ⟨huv, h'⟩⟩⟩
    obtain ⟨c, (hc | hc) | hc, hvc⟩ := hv
    · obtain ⟨l', hl'⟩ := exists_walk_to_ancestor hG hl hvc hvS
      exact (h c hc (fun h' => hvS ⟨c, h', hvc⟩) b hb hbS _ hl').elim
    · obtain ⟨l', hl'⟩ := exists_directed_walk hG huv hvc hvS
      exact ⟨c, hc, fun h' => hvS ⟨c, h', hvc⟩, _, hl'⟩
    · exact (hvS ⟨c, hc, hvc⟩).elim
  have key {u v : V} (p : (moralGraph (restrict G (ancestors G (A ∪ B ∪ S)))).Walk u v)
      (hv : v ∈ B) (hp : ∀ s ∈ S, s ∉ p.support) :
      ∃ b' ∈ B, b' ∉ S ∧ ∃ l, ActiveWalk G S u b' (u :: l) := by
    induction p with
    | nil => exact ⟨_, hv, fun h => hp _ h (by simp), _, .single _⟩
    | @cons u w _ huw p ih =>
      obtain ⟨b', hb', hbS, l, hl⟩ := ih hv fun s hs hs' => hp s hs (by simp [hs'])
      have hw : w ∉ S := fun h => hp w h (by simp)
      obtain ⟨-, h1 | h1 | ⟨c, h1, h2⟩⟩ := huw
      · exact enter h1.1 h1.2.2 hb' hbS hl fun _ _ _ => hw
      · exact ⟨b', hb', hbS, _, hl.cons' (.inr h1.1) fun _ _ => unblocked_of_adj_left hG h1.1 hw⟩
      · have hl' : ActiveWalk G S c b' (c :: w :: l) :=
          hl.cons' (.inr h2.1) fun _ _ => unblocked_of_adj_left hG h2.1 hw
        refine enter h1.1 h1.2.2 hb' hbS hl' fun x hx hx' => ?_
        obtain rfl : w = x := by simpa using hx
        exact (hx' h2.1).elim
  obtain ⟨b', hb', hbS, l, hl⟩ := key p hb hp
  exact h a ha (fun h => hp a h (by simp)) b' hb' hbS _ hl

private theorem mem_of_mem_walk {W : Set V} (hW : IsAncestral G W)
    (hS : S ⊆ W) {a b : V} {l : List V} (h : ActiveWalk G S a b l) (ha : a ∈ W) (hb : b ∈ W) :
    ∀ x ∈ l, x ∈ W := by
  have hSW : ancestors G S ⊆ W := hW.ancestors_subset hS
  induction h with
  | single => simpa using ha
  | pair => simpa using ⟨ha, hb⟩
  | @cons a u v b l hau hu hl ih =>
    suffices hu : u ∈ W by simpa using ⟨ha, by simpa using ih hu hb⟩
    by_cases h : G.Adj a u
    · by_cases h' : G.Adj v u
      · exact hSW (hu.1 ⟨h, h'⟩)
      · rcases hl.out (hl.adj.resolve_right h') with h | h
        · exact hSW h
        · exact hW.ancestors_subset (Set.singleton_subset_iff.mpr hb)
            ⟨b, rfl, reaches_getLast h hl.last_eq⟩
    · exact hW (hau.resolve_left h) ha

/-- Separation in the moral graph implies d-separation. -/
theorem MoralSeparated.dSeparated (hG : WellFounded G.Adj) (h : MoralSeparated G A B S) :
    DSeparated G A B S := by
  intro a ha b hb l hl
  set W := ancestors G (A ∪ B ∪ S) with hWdef
  have hW : ∀ x ∈ l, x ∈ W := by
    refine mem_of_mem_walk isAncestral_ancestors ?_ hl.activeWalk ?_ ?_
    · exact fun s hs => subset_ancestors (.inr hs)
    · exact subset_ancestors (.inl (.inl ha))
    · exact subset_ancestors (.inl (.inr hb))
  suffices ∀ n l, l.length = n → ∀ a, ActiveWalk G S a b l → a ∉ S → (∀ x ∈ l, x ∈ W) →
      ∃ p : (moralGraph (restrict G W)).Walk a b, ∀ s ∈ S, s ∉ p.support by
    obtain ⟨p, hp⟩ := this _ l rfl a hl.activeWalk hl.head_notMem hW
    obtain ⟨s, hs, hs'⟩ := h a ha b hb p
    exact hp s hs hs'
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hn a hw haS hlW
    cases hw with
    | single => exact ⟨.nil, fun s hs hs' => haS (by simp at hs'; exact hs' ▸ hs)⟩
    | pair hab =>
      have hne : a ≠ b := fun h => by
        subst h; exact not_adj_of_reaches hG .refl (hab.elim id id)
      have haW := hlW a (by simp)
      have hbW := hlW b (by simp)
      refine ⟨.cons ⟨hne, ?_⟩ .nil, fun s hs hs' => ?_⟩
      · exact hab.imp (⟨·, haW, hbW⟩) fun h => .inl ⟨h, hbW, haW⟩
      · have hs' : s ∈ [a, b] := hs'
        rcases (by simpa using hs' : s = a ∨ s = b) with rfl | rfl
        exacts [haS hs, hl.last_notMem hs]
    | @cons _ u v _ l hau hu hl' =>
      have haW := hlW a (by simp)
      have huW := hlW u (by simp)
      have hvW := hlW v (by simp)
      by_cases huS : u ∈ S
      · have hc : Collider G a u v := by_contra fun h => hu.2 h huS
        have hvS : v ∉ S := by
          cases l with
          | nil => cases hl'; exact hl.last_notMem
          | cons w l => exact hl'.unblocked.2 fun h => not_adj_symm hG hc.2 h.1
        obtain ⟨p, hp⟩ := ih _ (by subst hn; simp) (v :: l) rfl v hl'.tail hvS
          fun x hx => hlW x (by simp at hx ⊢; tauto)
        by_cases hav : a = v
        · subst hav; exact ⟨p, hp⟩
        · refine ⟨.cons ⟨hav, .inr (.inr ⟨u, ⟨hc.1, haW, huW⟩, ⟨hc.2, hvW, huW⟩⟩)⟩ p, ?_⟩
          intro s hs hs'
          rcases List.mem_cons.mp hs' with rfl | hs'
          exacts [haS hs, hp s hs hs']
      · obtain ⟨p, hp⟩ := ih _ (by subst hn; simp) (u :: v :: l) rfl u hl' huS
          fun x hx => hlW x (List.mem_cons_of_mem _ hx)
        have hne : a ≠ u := fun h => by
          subst h; exact not_adj_of_reaches hG .refl (hau.elim id id)
        refine ⟨.cons ⟨hne, hau.imp (⟨·, haW, huW⟩) fun h => .inl ⟨h, huW, haW⟩⟩ p, ?_⟩
        intro s hs hs'
        rcases List.mem_cons.mp hs' with rfl | hs'
        exacts [haS hs, hp s hs hs']

/-- `S` d-separates `A` from `B` iff `S` separates `A` from `B` in the moral graph of the smallest
ancestral set that contains `A ∪ B ∪ S`. -/
theorem dSeparated_iff_moralSeparated (hG : WellFounded G.Adj) :
    DSeparated G A B S ↔ MoralSeparated G A B S :=
  ⟨fun h => h.moralSeparated hG, fun h => h.dSeparated hG⟩

end Separation

end BayesianNetworks
