/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import DynamicEpistemicLogic
import Mathlib.Data.Fintype.Powerset

/-! The muddy children for up to four children, by evaluation of the formulas with the decision
procedure. The general theorem is not used. -/

namespace DynamicEpistemicLogicTest.ExhaustiveMuddy

open DynamicEpistemicLogic Formula

instance (n : ℕ) (i : Fin n) : DecidableRel ((muddyModel n).agent i).access :=
  fun s t => inferInstanceAs (Decidable (s.erase i = t.erase i))

instance (n : ℕ) (s i) : Decidable ((muddyModel n).val s i) := inferInstanceAs (Decidable (i ∈ s))

/-- The puzzle for `n` children and the set `s` of muddy ones, by evaluation of the formulas. After
the father and `r` rounds: the announcements were truthful exactly if more than `r` children
are muddy; and then a child knows whether it is muddy exactly if it is muddy and `r + 1`
children are. -/
def solved (n : ℕ) (s : Finset (Fin n)) : Bool :=
  (List.range (n + 1)).all fun r =>
    (decide (Sat (muddyModel n) s (announceAll (rounds n r) .falsum)) == decide (s.card ≤ r)) &&
    (List.finRange n).all fun i =>
      decide (Sat (muddyModel n) s (announceAll (rounds n r) (knowsWhether i))) ==
        decide (s.card ≤ r ∨ (i ∈ s ∧ s.card = r + 1))

example : ∀ s, solved 1 s = true := by decide +kernel
example : ∀ s, solved 2 s = true := by decide +kernel
example : ∀ s, solved 3 s = true := by decide +kernel

#guard decide (∀ s, solved 4 s = true)

/-! Without the father's announcement nobody ever learns anything, whoever is muddy: the
announcement that nobody knows is truthful in every round, and changes nothing (Fagin, Halpern,
Moses and Vardi, section 1.1). Checked for up to three rounds. -/

#guard (List.range 4).all fun r => decide (∀ s,
  ¬ Sat (muddyModel 3) s (announceAll (List.replicate r (nobodyKnows 3)) .falsum) ∧
    Sat (muddyModel 3) s (announceAll (List.replicate r (nobodyKnows 3)) (nobodyKnows 3)))

end DynamicEpistemicLogicTest.ExhaustiveMuddy
