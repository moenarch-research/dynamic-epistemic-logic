/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import DynamicEpistemicLogic.Success
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card

/-!
# The muddy children

Of `n` children some have mud on their foreheads. Each sees the others but not itself. Their father
announces that at least one child is muddy. Then he asks, again and again, who knows whether they
are muddy, and the children answer at the same time. If `k` children are muddy, then nobody
knows it in the first `k - 1` rounds, and in the next round exactly the muddy children know it.

The father's words and each round in which nobody knows are public announcements. Before the first
one, the possible worlds are all sets of muddy children.

## Main definitions

* `DynamicEpistemicLogic.muddyModel`: the model for `n` children.
* `DynamicEpistemicLogic.someMuddy`, `DynamicEpistemicLogic.nobodyKnows`: the two announcements.
* `DynamicEpistemicLogic.rounds`: the father's announcement and then `r` rounds without an answer.

## Main statements

* `DynamicEpistemicLogic.muddy_children`: the solution of the puzzle, for every number of children.
* `DynamicEpistemicLogic.not_common_someMuddy`: before the father speaks it is not common knowledge
  that some child is muddy, although every child may know it.

## References

* R. Fagin, J. Y. Halpern, Y. Moses and M. Y. Vardi, *Reasoning About Knowledge*, 1995
* H. van Ditmarsch, W. van der Hoek and B. Kooi, *Dynamic Epistemic Logic*, 2007
-/

@[expose] public section

namespace DynamicEpistemicLogic

open Formula

variable {n : ℕ}

/-- The model of `n` children. A world is the set of the muddy children. Two worlds look the same to
the child `i` if they differ at most in whether `i` is muddy. The atom `i` says that `i` is
muddy. -/
def muddyModel (n : ℕ) : Model (Finset (Fin n)) (Fin n) (Fin n) where
  agent i := ⟨fun s t => s.erase i = t.erase i⟩
  val s i := i ∈ s

/-- In the model of the muddy children the accessibility relations are equivalence relations. -/
theorem isS5_muddyModel (n : ℕ) : (muddyModel n).IsS5 :=
  ⟨fun _ _ => rfl, fun _ _ _ => Eq.symm, fun _ _ _ _ => Eq.trans⟩

/-- "At least one child is muddy." -/
def someMuddy (n : ℕ) : Formula (Fin n) (Fin n) := bigDisj ((List.finRange n).map .atom)

/-- "The child `i` knows whether it is muddy." -/
def knowsWhether (i : Fin n) : Formula (Fin n) (Fin n) :=
  disj (know i (.atom i)) (know i (neg (.atom i)))

/-- "No child knows whether it is muddy." -/
def nobodyKnows (n : ℕ) : Formula (Fin n) (Fin n) :=
  bigConj ((List.finRange n).map fun i => neg (knowsWhether i))

/-- The announcements up to the point at which `r` rounds have passed in which nobody knew. -/
def rounds (n r : ℕ) : List (Formula (Fin n) (Fin n)) :=
  someMuddy n :: List.replicate r (nobodyKnows n)

/-- The model that remains when it is common knowledge that more than `r` children are muddy. -/
abbrev moreThan (n r : ℕ) : Model {s : Finset (Fin n) // r < s.card} (Fin n) (Fin n) :=
  (muddyModel n).restrict fun s => r < s.card

/-- "At least one child is muddy" is true at the nonempty sets of muddy children. -/
theorem sat_someMuddy {s : Finset (Fin n)} : Sat (muddyModel n) s (someMuddy n) ↔ 0 < s.card := by
  simp [someMuddy, muddyModel, Finset.card_pos, Finset.Nonempty]

/-- If more than `r` children are muddy and this is common knowledge, then a child knows that it is
muddy exactly when it sees `r` muddy children or fewer. -/
theorem sat_know_muddy {r : ℕ} {s : {s : Finset (Fin n) // r < s.card}} {i : Fin n} :
    Sat (moreThan n r) s (know i (.atom i)) ↔ (s.1.erase i).card ≤ r := by
  constructor
  · intro h
    by_contra hlt
    exact Finset.notMem_erase i s.1 (h ⟨s.1.erase i, not_le.mp hlt⟩ Finset.erase_idem.symm)
  · intro h t (ht : s.1.erase i = t.1.erase i)
    by_contra hi
    rw [Finset.erase_eq_of_notMem hi] at ht
    exact absurd t.2 (not_lt.mpr (ht ▸ h))

/-- No child ever knows that it is clean before the muddy children know that they are muddy. -/
theorem not_sat_know_clean {r : ℕ} (s : {s : Finset (Fin n) // r < s.card}) (i : Fin n) :
    ¬ Sat (moreThan n r) s (know i (neg (.atom i))) := by
  intro h
  refine h ⟨insert i s.1, s.2.trans_le (Finset.card_le_card (Finset.subset_insert _ _))⟩ ?_
    (Finset.mem_insert_self i s.1)
  exact (Finset.erase_insert_eq_erase s.1 i).symm

/-- Under this common knowledge, nobody knows whether they are muddy exactly when at least two more
than `r` children are muddy. -/
theorem sat_nobodyKnows {r : ℕ} {s : {s : Finset (Fin n) // r < s.card}} :
    Sat (moreThan n r) s (nobodyKnows n) ↔ r + 1 < s.1.card := by
  have hiff : Sat (moreThan n r) s (nobodyKnows n) ↔ ∀ i, r < (s.1.erase i).card := by
    simp only [nobodyKnows, sat_bigConj, List.mem_map, List.mem_finRange, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, knowsWhether, sat_neg, sat_disj,
      not_sat_know_clean, or_false]
    exact forall_congr' fun i => (not_congr sat_know_muddy).trans not_le
  rw [hiff]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt s.2)
    have := h i
    rw [Finset.card_erase_of_mem hi] at this
    omega
  · intro h i
    have := Finset.pred_card_le_card_erase (s := s.1) (a := i)
    omega

theorem sat_moreThan_congr {a b : ℕ} (hab : a = b) {s : Finset (Fin n)}
    {ψ : Formula (Fin n) (Fin n)} :
    (∀ h : a < s.card, Sat (moreThan n a) ⟨s, h⟩ ψ) ↔
      ∀ h : b < s.card, Sat (moreThan n b) ⟨s, h⟩ ψ := by
  subst hab
  rfl

/-- The rounds without an answer, begun when more than `r` children are known to be muddy: after `m`
of them, more than `r + m` are known to be muddy. The formulas before `ψ` are truthful announcements
only if that is the case. -/
theorem sat_replicate_nobodyKnows {r m : ℕ} {ψ : Formula (Fin n) (Fin n)}
    {s : {s : Finset (Fin n) // r < s.card}} :
    Sat (moreThan n r) s (announceAll (List.replicate m (nobodyKnows n)) ψ) ↔
      ∀ h : r + m < s.1.card, Sat (moreThan n (r + m)) ⟨s.1, h⟩ ψ := by
  induction m generalizing r s with
  | zero => exact ⟨fun h _ => h, fun h => h s.2⟩
  | succ m ih =>
    let e : ((moreThan n r).restrict fun t => Sat (moreThan n r) t (nobodyKnows n)).Iso
        (moreThan n (r + 1)) :=
      (muddyModel n).restrictRestrict fun t =>
        ⟨fun h => ⟨Nat.lt_of_succ_lt h, sat_nobodyKnows.mpr h⟩, fun ⟨_, h⟩ => sat_nobodyKnows.mp h⟩
    have key : Sat (moreThan n r) s (announceAll (List.replicate (m + 1) (nobodyKnows n)) ψ) ↔
        ∀ h : r + 1 < s.1.card, Sat (moreThan n (r + 1)) ⟨s.1, h⟩
          (announceAll (List.replicate m (nobodyKnows n)) ψ) :=
      ⟨fun h h' => (sat_iff_of_iso e ⟨s, sat_nobodyKnows.mpr h'⟩ _).mpr (h _),
        fun h h' => (sat_iff_of_iso e ⟨s, h'⟩ _).mp (h (sat_nobodyKnows.mp h'))⟩
    refine key.trans <| (forall_congr' fun _ => ih).trans <|
      Iff.trans ⟨fun h h' => h (by omega) h', fun h _ h' => h h'⟩
        (sat_moreThan_congr (Nat.add_right_comm r 1 m))

/-- After the father's announcement and `r` rounds in which nobody knew, the worlds are the sets of
more than `r` muddy children. -/
theorem sat_rounds {r : ℕ} {s : Finset (Fin n)} {ψ : Formula (Fin n) (Fin n)} :
    Sat (muddyModel n) s (announceAll (rounds n r) ψ) ↔
      ∀ h : r < s.card, Sat (moreThan n r) ⟨s, h⟩ ψ := by
  let e : ((muddyModel n).restrict fun t => Sat (muddyModel n) t (someMuddy n)).Iso
      (moreThan n 0) :=
    Model.Iso.restrict ⟨.refl _, Iff.rfl, Iff.rfl⟩ fun _ => sat_someMuddy
  have key : Sat (muddyModel n) s (announceAll (rounds n r) ψ) ↔ ∀ h : 0 < s.card,
      Sat (moreThan n 0) ⟨s, h⟩ (announceAll (List.replicate r (nobodyKnows n)) ψ) :=
    ⟨fun h h' => (sat_iff_of_iso e ⟨s, sat_someMuddy.mpr h'⟩ _).mpr (h _),
      fun h h' => (sat_iff_of_iso e ⟨s, h'⟩ _).mp (h (sat_someMuddy.mp h'))⟩
  exact key.trans <| (forall_congr' fun _ => sat_replicate_nobodyKnows).trans <|
    Iff.trans ⟨fun h h' => h (by omega) h', fun h _ h' => h h'⟩
      (sat_moreThan_congr (Nat.zero_add r))

/-- **The muddy children.** Let `s` be the set of the muddy children, `k + 1` in number.

* The father's announcement and the statement that nobody knows, `k` times in a row, are all
  true when they are made. (An announcement that is not truthful would make `⊥` true after it.)
* In each of the first `k` rounds nobody knows whether they are muddy.
* In the round after that, the children who know that they are muddy are exactly the muddy ones, and
  no child knows that it is clean. -/
theorem muddy_children {k : ℕ} {s : Finset (Fin n)} (hs : s.card = k + 1) :
    ¬ Sat (muddyModel n) s (announceAll (rounds n k) .falsum) ∧
      (∀ r < k, Sat (muddyModel n) s (announceAll (rounds n r) (nobodyKnows n))) ∧
      ∀ i, (Sat (muddyModel n) s (announceAll (rounds n k) (know i (.atom i))) ↔ i ∈ s) ∧
        Sat (muddyModel n) s (announceAll (rounds n k) (neg (know i (neg (.atom i))))) := by
  have hk : k < s.card := by omega
  refine ⟨fun h => sat_rounds.mp h hk, fun r hr => sat_rounds.mpr fun h =>
    sat_nobodyKnows.mpr (by simp only [hs]; omega), fun i => ⟨?_, ?_⟩⟩
  · refine sat_rounds.trans ⟨fun h => ?_, fun hi _ => sat_know_muddy.mpr ?_⟩
    · by_contra hi
      have := sat_know_muddy.mp (h hk)
      rw [Finset.erase_eq_of_notMem hi] at this
      omega
    · simp only [Finset.card_erase_of_mem hi, hs, Nat.add_sub_cancel, le_refl]
  · exact sat_rounds.mpr fun h => not_sat_know_clean _ i

/-- Before the father speaks, it is not common knowledge that some child is muddy. -/
theorem not_common_someMuddy (s : Finset (Fin n)) :
    ¬ Sat (muddyModel n) s (common Finset.univ (someMuddy n)) := by
  intro h
  have hpath : ∀ s : Finset (Fin n), ((muddyModel n).rel (.common Finset.univ)).access s ∅ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact .refl
    | @insert i s hi ih =>
      exact .head ⟨i, Finset.mem_univ i, (Finset.erase_insert_eq_erase s i)⟩ ih
  exact absurd (sat_someMuddy.mp (h ∅ (hpath s))) (by simp)

/-- If at least two children are muddy, all of them know that some child is muddy. So the father
tells nobody anything new about the facts, and still the announcement matters. -/
theorem everyone_someMuddy {s : Finset (Fin n)} (hs : 2 ≤ s.card) :
    Sat (muddyModel n) s (everyone Finset.univ (someMuddy n)) := by
  rintro t ⟨i, _, ht : s.erase i = t.erase i⟩
  have := Finset.pred_card_le_card_erase (s := s) (a := i)
  have := Finset.card_le_card (Finset.erase_subset i t)
  exact sat_someMuddy.mpr (by rw [← ht] at this; omega)

end DynamicEpistemicLogic
