/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Finite probability and conditional independence

Weights on a finite type are functions `p : Ω → R` into an ordered field, usually `ℚ` or `ℝ`. They
form a probability distribution if `IsDistribution p`. Functions are used, and not Mathlib's bundled
`Convexity.StdSimplex R Ω`, so that examples over `ℚ` can be computed; `isDistribution_iff` relates
the two.

A family of finite variables `V` with values in `α v` has the assignments `∀ v, α v` as its sample
space. `CondIndep p A B S` says that the variables in `A` and the variables in `B` are independent
given the variables in `S`. It is stated without division, so it makes no exception for values of
`S` that have probability zero: there both sides of the equation are zero.

* `condIndep_iff_condProb`: the same in terms of conditional probabilities.
* `CondIndep.symm`, `CondIndep.mono`, `CondIndep.weak_union`, `CondIndep.contraction`: the
  semigraphoid rules.
* `condIndep_of_swap`: a criterion that needs no summation.

## References

* A. P. Dawid, *Conditional independence in statistical theory*, Journal of the Royal Statistical
  Society B 41 (1979)
* J. Pearl, *Probabilistic Reasoning in Intelligent Systems*, Morgan Kaufmann, 1988, chapter 3
-/

@[expose] public section

namespace BayesianNetworks

section Prob

/-- The weights `p` form a probability distribution on the finite type `Ω`. -/
structure IsDistribution {Ω R : Type*} [Fintype Ω] [Semiring R] [PartialOrder R] (p : Ω → R) :
    Prop where
  /-- probabilities are not negative -/
  nonneg : 0 ≤ p
  /-- probabilities add up to one -/
  sum_eq_one : ∑ ω, p ω = 1

/-- Probability distributions in the sense used here are the weights of the points of Mathlib's
standard simplex. -/
theorem isDistribution_iff {Ω R : Type*} [Fintype Ω] [Semiring R] [PartialOrder R] {p : Ω → R} :
    IsDistribution p ↔ ∃ w : Convexity.StdSimplex R Ω, ⇑w.weights = p := by
  constructor
  · intro h
    refine ⟨⟨Finsupp.equivFunOnFinite.symm p, fun ω => h.nonneg ω, ?_⟩, rfl⟩
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact h.sum_eq_one
  · rintro ⟨w, rfl⟩
    exact ⟨w.nonneg, w.total_of_fintype⟩

variable {Ω R : Type*} [Fintype Ω]

section Semiring

variable [Semiring R] (p : Ω → R)

/-- The probability of the event `E` under the weights `p`. -/
def prob (E : Ω → Prop) [DecidablePred E] : R :=
  ∑ ω with E ω, p ω

variable {p} {E F : Ω → Prop} [DecidablePred E] [DecidablePred F]

theorem prob_eq_sum_ite : prob p E = ∑ ω, if E ω then p ω else 0 :=
  Finset.sum_filter _ _

/-- Events with the same outcomes have the same probability. -/
theorem prob_congr (h : ∀ ω, E ω ↔ F ω) : prob p E = prob p F := by
  unfold prob
  congr 1
  ext ω
  simp [h]

/-- An impossible event has probability zero. -/
theorem prob_eq_zero_of_forall_not (h : ∀ ω, ¬ E ω) : prob p E = 0 := by
  simp [prob, h]

/-- The certain event has the total weight as its probability. -/
theorem prob_true : prob p (fun _ => True) = ∑ ω, p ω := by
  simp [prob]

/-- The law of total probability for a finite variable `X`. -/
theorem sum_prob_and_eq {A : Type*} [Fintype A] [DecidableEq A] (X : Ω → A) :
    ∑ a, prob p (fun ω => E ω ∧ X ω = a) = prob p E := by
  simp only [prob_eq_sum_ite, ite_and]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs <;> simp

end Semiring

section Field

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] {p : Ω → R}
  {E F : Ω → Prop} [DecidablePred E] [DecidablePred F]

/-- No event has a negative probability. -/
theorem prob_nonneg (hp : 0 ≤ p) : 0 ≤ prob p E :=
  Finset.sum_nonneg fun ω _ => hp ω

/-- A weaker event has at least the same probability. -/
theorem prob_mono (hp : 0 ≤ p) (h : ∀ ω, E ω → F ω) : prob p E ≤ prob p F :=
  Finset.sum_le_sum_of_subset_of_nonneg (by intro ω; simpa using h ω) fun ω _ _ => hp ω

/-- An event that implies an event of probability zero has probability zero. -/
theorem prob_eq_zero_of_imp (hp : 0 ≤ p) (h : ∀ ω, E ω → F ω) (hF : prob p F = 0) :
    prob p E = 0 :=
  le_antisymm (hF ▸ prob_mono hp h) (prob_nonneg hp)

variable (p E F) in
/-- The probability of `E` given `F`. If `F` has probability zero then this is zero, by Lean's
convention for division; it is then not a probability of anything. See `sum_condProb`. -/
def condProb : R :=
  prob p (fun ω => E ω ∧ F ω) / prob p F

/-- The product rule. It also holds if `F` has probability zero. -/
theorem condProb_mul (hp : 0 ≤ p) : condProb p E F * prob p F = prob p (fun ω => E ω ∧ F ω) := by
  by_cases h : prob p F = 0
  · rw [h, mul_zero, prob_eq_zero_of_imp hp (fun _ h => h.2) h]
  · exact div_mul_cancel₀ _ h

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Given an event of probability zero everything has conditional probability zero, by
convention. -/
theorem condProb_eq_zero_of_prob_eq_zero (h : prob p F = 0) : condProb p E F = 0 := by
  simp [condProb, h]

/-- Bayes' rule. It needs no assumption that the probabilities are positive. -/
theorem condProb_eq_bayes (hp : 0 ≤ p) :
    condProb p E F = condProb p F E * prob p E / prob p F := by
  rw [condProb_mul hp, condProb]
  congr 1
  exact prob_congr fun _ => and_comm

omit [IsStrictOrderedRing R] in
/-- Conditional probabilities add up to one exactly if the condition has positive probability. If it
has probability zero, they add up to zero. -/
theorem sum_condProb {A : Type*} [Fintype A] [DecidableEq A] (X : Ω → A) :
    ∑ a, condProb p (fun ω => X ω = a) F = if prob p F = 0 then 0 else 1 := by
  simp only [condProb, ← Finset.sum_div]
  have : ∑ a, prob p (fun ω => X ω = a ∧ F ω) = prob p F := by
    rw [← sum_prob_and_eq X]
    exact Finset.sum_congr rfl fun a _ => prob_congr fun _ => and_comm
  rw [this]
  split_ifs with h
  · simp [h]
  · exact div_self h

end Field

end Prob

section Agree

variable {V : Type*} {α : V → Type*}

/-- The assignment `y` has the same values as `x` on the variables in `T`. For fixed `x` this is the
event that the variables in `T` have the values given by `x`. -/
def Agree (T : Finset V) (x y : ∀ v, α v) : Prop :=
  ∀ v ∈ T, y v = x v

instance [∀ v, DecidableEq (α v)] (T : Finset V) (x : ∀ v, α v) : DecidablePred (Agree T x) :=
  fun y => inferInstanceAs (Decidable (∀ v ∈ T, y v = x v))

variable {T U W : Finset V} {x y z : ∀ v, α v}

/-- Any two assignments agree on the empty set. -/
theorem agree_empty : Agree ∅ x y := by simp [Agree]

/-- Every assignment agrees with itself. -/
theorem Agree.refl : Agree T x x := fun _ _ => rfl

/-- Agreement on `T` is symmetric. -/
theorem Agree.symm (h : Agree T x y) : Agree T y x := fun v hv => (h v hv).symm

/-- Agreement on `T` is transitive. -/
theorem Agree.trans (h : Agree T x y) (h' : Agree T y z) : Agree T x z :=
  fun v hv => (h' v hv).trans (h v hv)

/-- Assignments that agree on `T` agree on every subset of `T`. -/
theorem Agree.mono (h : Agree T x y) (hU : U ⊆ T) : Agree U x y := fun v hv => h v (hU hv)

/-- Agreement on `{v}` means the same value for `v`. -/
theorem agree_singleton {v : V} : Agree {v} x y ↔ y v = x v := by simp [Agree]

/-- Assignments that agree on all variables are equal. -/
theorem agree_univ [Fintype V] : Agree Finset.univ x y ↔ y = x := by
  simp [Agree, funext_iff]

/-- Two assignments that agree on `T` agree on `T` with the same assignments. -/
theorem Agree.congr_left (h : Agree T x y) : Agree T x z ↔ Agree T y z :=
  ⟨h.symm.trans, h.trans⟩

variable [DecidableEq V]

/-- Agreement on a union is agreement on both parts. -/
theorem agree_union : Agree (T ∪ U) x y ↔ Agree T x y ∧ Agree U x y := by
  simp only [Agree, Finset.mem_union, or_imp, forall_and]

/-- Agreement on `T` with one more variable `v`. -/
theorem agree_insert {v : V} : Agree (insert v T) x y ↔ y v = x v ∧ Agree T x y := by
  simp [Agree]

/-- Two compatible conditions on assignments are one condition. -/
theorem agree_piecewise (h : ∀ v ∈ T, v ∈ U → x v = y v) :
    Agree (T ∪ U) (T.piecewise x y) z ↔ Agree T x z ∧ Agree U y z := by
  rw [agree_union]
  refine and_congr (forall₂_congr fun v hv => by simp [hv]) (forall₂_congr fun v hv => ?_)
  by_cases hvT : v ∈ T
  · simp [hvT, h v hvT hv]
  · simp [hvT]

omit [DecidableEq V] in
/-- Two incompatible conditions on assignments exclude each other. -/
theorem not_agree_and (h : ¬ ∀ v ∈ T, v ∈ U → x v = y v) : ¬ (Agree T x z ∧ Agree U y z) :=
  fun h' => h fun v hT hU => (h'.1 v hT).symm.trans (h'.2 v hU)

end Agree

variable {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*} [∀ v, Fintype (α v)]
  [∀ v, DecidableEq (α v)] {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The variables in `A` are independent of the variables in `B` given the variables in `S`:
`P(A = a, B = b, S = s) P(S = s) = P(A = a, S = s) P(B = b, S = s)` for all values `a`, `b`, `s`.
The three sets may overlap. -/
def CondIndep (p : (∀ v, α v) → R) (A B S : Finset V) : Prop :=
  ∀ a b s : ∀ v, α v,
    prob p (fun y => Agree A a y ∧ Agree B b y ∧ Agree S s y) * prob p (Agree S s) =
      prob p (fun y => Agree A a y ∧ Agree S s y) * prob p (fun y => Agree B b y ∧ Agree S s y)

instance (p : (∀ v, α v) → R) (A B S : Finset V) : Decidable (CondIndep p A B S) :=
  inferInstanceAs (Decidable (∀ _ _ _, _ = _))

section Counting

/-- The number of assignments that agree with a given one on `T`. -/
private def freeCard (α : V → Type*) [∀ v, Fintype (α v)] (T : Finset V) : ℕ :=
  ∏ v, if v ∈ T then 1 else Fintype.card (α v)

private theorem card_agree (T : Finset V) (x : ∀ v, α v) :
    ({y | Agree T x y} : Finset (∀ v, α v)).card = freeCard α T := by
  have : ({y | Agree T x y} : Finset (∀ v, α v)) =
      Fintype.piFinset fun v => if v ∈ T then {x v} else Finset.univ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun v => ?_
    split_ifs with h <;> simp [h]
  rw [this, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs <;> simp

private theorem freeCard_ne_zero (T : Finset V) (x : ∀ v, α v) : (freeCard α T : R) ≠ 0 := by
  rw [Nat.cast_ne_zero, ← card_agree T x]
  exact (Finset.card_pos.mpr ⟨x, by simp [Agree.refl]⟩).ne'

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem sum_agree_prob {p : (∀ v, α v) → R} {T W : Finset V} (h : T ⊆ W)
    (x : ∀ v, α v) (E : (∀ v, α v) → Prop) [DecidablePred E] :
    ∑ y with Agree T x y, prob p (fun z => Agree W y z ∧ E z) =
      freeCard α W * prob p (fun z => Agree T x z ∧ E z) := by
  simp only [prob_eq_sum_ite, Finset.sum_filter, Finset.mul_sum]
  have : ∀ y : ∀ v, α v, (if Agree T x y then ∑ z, if Agree W y z ∧ E z then p z else 0 else 0) =
      ∑ z, if Agree W z y then if Agree T x z ∧ E z then p z else 0 else 0 := by
    intro y
    split_ifs with hy
    · refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : Agree W z y
      · have h1 : Agree T x z := hy.trans (hz.symm.mono h)
        simp [hz, hz.symm, h1]
      · have h1 : ¬ Agree W y z := fun h' => hz h'.symm
        simp [hz, h1]
    · refine (Finset.sum_eq_zero fun z _ => ?_).symm
      by_cases hz : Agree W z y
      · have h1 : ¬ Agree T x z := fun h' => hy (h'.trans (hz.mono h))
        simp [h1]
      · simp [hz]
  rw [Finset.sum_congr rfl fun y _ => this y, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, card_agree, nsmul_eq_mul]

/-- To compare the probabilities of two events together with given values on `T`, it is enough to
compare them together with all possible values on a larger set `W`. -/
theorem prob_agree_eq_mul {p : (∀ v, α v) → R} {T W : Finset V} (h : T ⊆ W) (x : ∀ v, α v)
    {E F : (∀ v, α v) → Prop} [DecidablePred E] [DecidablePred F] {c : R}
    (hc : ∀ y, Agree T x y → prob p (fun z => Agree W y z ∧ E z) =
      c * prob p (fun z => Agree W y z ∧ F z)) :
    prob p (fun z => Agree T x z ∧ E z) = c * prob p (fun z => Agree T x z ∧ F z) := by
  refine mul_left_cancel₀ (freeCard_ne_zero (R := R) W x) ?_
  rw [mul_left_comm, ← sum_agree_prob h, ← sum_agree_prob h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y hy => hc y (by simpa using hy)

end Counting

variable {p : (∀ v, α v) → R} {A B C S : Finset V}

namespace CondIndep

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Conditional independence is symmetric. -/
theorem symm (h : CondIndep p A B S) : CondIndep p B A S := by
  intro b a s
  rw [mul_comm (prob p fun y => Agree B b y ∧ Agree S s y), ← h a b s]
  congr 1
  exact prob_congr fun y => and_left_comm

private theorem mono_left (h : CondIndep p A B S) (hC : C ⊆ A) : CondIndep p C B S := by
  intro a b s
  refine mul_left_cancel₀ (freeCard_ne_zero (R := R) A a) ?_
  rw [← mul_assoc, ← mul_assoc, ← sum_agree_prob hC a (fun y => Agree B b y ∧ Agree S s y),
    ← sum_agree_prob hC a (Agree S s), Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a' _ => h a' b s

/-- Independence passes to smaller sets (decomposition). -/
theorem mono {A' B' : Finset V} (h : CondIndep p A B S) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    CondIndep p A' B' S :=
  ((h.mono_left hA).symm.mono_left hB).symm

end CondIndep

/-- Independence in terms of conditional probabilities:
`P(A = a, B = b | S = s) = P(A = a | S = s) P(B = b | S = s)` whenever `P(S = s)` is not zero. -/
theorem condIndep_iff_condProb (hp : 0 ≤ p) : CondIndep p A B S ↔ ∀ a b s : ∀ v, α v,
    prob p (Agree S s) ≠ 0 → condProb p (fun y => Agree A a y ∧ Agree B b y) (Agree S s) =
      condProb p (Agree A a) (Agree S s) * condProb p (Agree B b) (Agree S s) := by
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun s => ?_
  have e : prob p (fun y => (Agree A a y ∧ Agree B b y) ∧ Agree S s y) =
      prob p (fun y => Agree A a y ∧ Agree B b y ∧ Agree S s y) := prob_congr fun _ => and_assoc
  by_cases h : prob p (Agree S s) = 0
  · simp [h, prob_eq_zero_of_imp hp (fun _ h' => And.right h') h]
  · simp only [ne_eq, h, not_false_eq_true, forall_const, condProb, e]
    field_simp

/-- A criterion for conditional independence that needs no summation: the probabilities of the
values of `A ∪ B` do not change when two assignments that agree on `S` exchange their values on `A`.
-/
theorem condIndep_of_swap (hA : S ⊆ A) (hB : S ⊆ B) (hAB : A ∩ B ⊆ S)
    (h : ∀ y z : ∀ v, α v, Agree S y z →
      prob p (Agree (A ∪ B) y) * prob p (Agree (A ∪ B) z) =
        prob p (Agree (A ∪ B) (A.piecewise y z)) * prob p (Agree (A ∪ B) (A.piecewise z y))) :
    CondIndep p A B S := by
  intro a b s
  by_cases hs : Agree S s a ∧ Agree S s b
  swap
  · have key : ∀ y, Agree A a y → Agree B b y → ¬ Agree S s y := fun y h1 h2 h3 =>
      hs ⟨h3.trans (h1.mono hA).symm, h3.trans (h2.mono hB).symm⟩
    rw [prob_eq_zero_of_forall_not fun y h => key y h.1 h.2.1 h.2.2, zero_mul, eq_comm, mul_eq_zero]
    rcases not_and_or.mp hs with hs | hs
    · exact .inl (prob_eq_zero_of_forall_not fun y h => hs (h.2.trans (h.1.mono hA).symm))
    · exact .inr (prob_eq_zero_of_forall_not fun y h => hs (h.2.trans (h.1.mono hB).symm))
  obtain ⟨hsa, hsb⟩ := hs
  -- one assignment with the values `a` on `A` and `b` on `B`
  set x : ∀ v, α v := A.piecewise a b with hx
  have hxA : Agree A a x := fun v hv => by simp [hx, hv]
  have hxB : Agree B b x := fun v hv => by
    by_cases hvA : v ∈ A
    · have := hAB (Finset.mem_inter.mpr ⟨hvA, hv⟩)
      simp [hx, hvA, hsa v this, hsb v this]
    · simp [hx, hvA]
  have hxS : Agree S s x := hsa.trans (hxA.mono hA)
  have e1 : prob p (fun y => Agree A a y ∧ Agree B b y ∧ Agree S s y) =
      prob p (fun y => Agree (A ∪ B) x y ∧ True) := prob_congr fun y => by
    rw [hxA.congr_left, hxB.congr_left, hxS.congr_left, agree_union, and_true]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.1.mono hA⟩⟩
  have e2 : prob p (Agree S s) = prob p (fun y => Agree S x y ∧ True) := prob_congr fun y => by
    rw [hxS.congr_left, and_true]
  have e3 : prob p (fun y => Agree A a y ∧ Agree S s y) = prob p (fun y => Agree A x y ∧ True) :=
    prob_congr fun y => by
      rw [hxA.congr_left, hxS.congr_left, and_true]
      exact ⟨fun h => h.1, fun h => ⟨h, h.mono hA⟩⟩
  have e4 : prob p (fun y => Agree B b y ∧ Agree S s y) = prob p (fun y => Agree B x y ∧ True) :=
    prob_congr fun y => by
      rw [hxB.congr_left, hxS.congr_left, and_true]
      exact ⟨fun h => h.1, fun h => ⟨h, h.mono hB⟩⟩
  rw [e1, e2, e3, e4]
  have hK := freeCard_ne_zero (R := R) (A ∪ B) x
  have cancel {k a b c d : R} (hk : k ≠ 0) (h : k * a * (k * b) = k * c * (k * d)) :
      a * b = c * d := by
    refine mul_left_cancel₀ (mul_ne_zero hk hk) ?_
    linear_combination h
  refine cancel hK ?_
  rw [← sum_agree_prob subset_rfl,
    ← sum_agree_prob (hA.trans Finset.subset_union_left), ← sum_agree_prob Finset.subset_union_left,
    ← sum_agree_prob Finset.subset_union_right, Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_product', ← Finset.sum_product']
  simp only [and_true]
  symm
  refine Finset.sum_nbij' (fun q => (A.piecewise q.1 q.2, A.piecewise q.2 q.1))
    (fun q => (A.piecewise q.1 q.2, A.piecewise q.2 q.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨y, z⟩ hq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · by_cases hvA : v ∈ A
      · simpa [hvA] using hq.1 v hvA
      · simpa [hvA] using hq.2 v ((Finset.mem_union.mp hv).resolve_left hvA)
    · simpa [hA hv] using hq.2 v (hB hv)
  · rintro ⟨y, z⟩ hq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · simpa [hv] using hq.1 v (Finset.mem_union_left _ hv)
    · by_cases hvA : v ∈ A
      · simpa [hvA] using hq.2 v (hAB (Finset.mem_inter.mpr ⟨hvA, hv⟩))
      · simpa [hvA] using hq.1 v (Finset.mem_union_right _ hv)
  · rintro ⟨y, z⟩ _
    ext v <;> by_cases hv : v ∈ A <;> simp [hv]
  · rintro ⟨y, z⟩ _
    ext v <;> by_cases hv : v ∈ A <;> simp [hv]
  · rintro ⟨y, z⟩ hq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact h y z ((hq.1.mono hA).symm.trans (hq.2.mono hB))

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Given `S`, the variables in `S` are independent of all others. -/
theorem condIndep_self_right (p : (∀ v, α v) → R) (A S : Finset V) : CondIndep p A S S := by
  intro a b s
  by_cases h : Agree S b s
  · have e (y : ∀ v, α v) : Agree S b y ∧ Agree S s y ↔ Agree S s y :=
      ⟨And.right, fun h' => ⟨h.trans h', h'⟩⟩
    rw [prob_congr fun y => and_congr_right fun _ => e y, prob_congr e]
  · have e (y : ∀ v, α v) : ¬ (Agree S b y ∧ Agree S s y) := fun h' => h (h'.1.trans h'.2.symm)
    rw [prob_eq_zero_of_forall_not fun y h' => e y h'.2, prob_eq_zero_of_forall_not e, zero_mul,
      mul_zero]

namespace CondIndep

/-- Weak union: a part of `B ∪ C` can be moved into the condition. -/
theorem weak_union (hp : 0 ≤ p) (h : CondIndep p A (B ∪ C) S) : CondIndep p A B (C ∪ S) := by
  intro a b s
  have e : prob p (Agree (C ∪ S) s) = prob p (fun y => Agree C s y ∧ Agree S s y) :=
    prob_congr fun y => agree_union
  rw [e]
  simp only [agree_union]
  by_cases hc : ∀ v ∈ B, v ∈ C → b v = s v
  swap
  · rw [prob_eq_zero_of_forall_not fun y h => not_agree_and hc ⟨h.2.1, h.2.2.1⟩,
      prob_eq_zero_of_forall_not (E := fun y => Agree B b y ∧ Agree C s y ∧ Agree S s y)
        fun y h => not_agree_and hc ⟨h.1, h.2.1⟩, zero_mul, mul_zero]
  have h1 := h a (B.piecewise b s) s
  have h2 := h.mono subset_rfl Finset.subset_union_right a s s
  simp only [agree_piecewise hc, and_assoc] at h1
  by_cases hs : prob p (Agree S s) = 0
  · rw [prob_eq_zero_of_imp hp (fun y h => h.2.2.2) hs, zero_mul,
      prob_eq_zero_of_imp (E := fun y => Agree B b y ∧ _) hp (fun y h => h.2.2) hs, mul_zero]
  · refine mul_right_cancel₀ hs ?_
    linear_combination prob p (fun y => Agree C s y ∧ Agree S s y) * h1 -
      prob p (fun y => Agree B b y ∧ Agree C s y ∧ Agree S s y) * h2

/-- Contraction: independence of `C`, and of `B` given `C`, give independence of `B ∪ C`. -/
theorem contraction (hp : 0 ≤ p) (h : CondIndep p A B (C ∪ S)) (h' : CondIndep p A C S) :
    CondIndep p A (B ∪ C) S := by
  intro a b s
  simp only [agree_union, and_assoc]
  by_cases hc : ∀ v ∈ C, v ∈ S → b v = s v
  swap
  · rw [prob_eq_zero_of_forall_not fun y h => not_agree_and hc h.2.2,
      prob_eq_zero_of_forall_not (E := fun y => Agree B b y ∧ Agree C b y ∧ Agree S s y)
        fun y h => not_agree_and hc h.2, zero_mul, mul_zero]
  have h1 := h a b (C.piecewise b s)
  have h2 := h' a b s
  simp only [agree_piecewise hc] at h1
  have e : prob p (Agree (C ∪ S) (C.piecewise b s)) =
      prob p (fun y => Agree C b y ∧ Agree S s y) := prob_congr fun y => agree_piecewise hc
  rw [e] at h1
  by_cases hs : prob p (fun y => Agree C b y ∧ Agree S s y) = 0
  · rw [prob_eq_zero_of_imp hp (fun y h => h.2.2) hs, zero_mul,
      prob_eq_zero_of_imp (E := fun y => Agree B b y ∧ _) hp (fun y h => h.2) hs, mul_zero]
  · refine mul_right_cancel₀ hs ?_
    linear_combination prob p (Agree S s) * h1 +
      prob p (fun y => Agree B b y ∧ Agree C b y ∧ Agree S s y) * h2

end CondIndep

end BayesianNetworks
