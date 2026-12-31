/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import DynamicEpistemicLogic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.DeriveFintype

/-! Worked examples: a letter, three players with three cards, a secret message, and an announcement
that changes what is common knowledge. -/

namespace DynamicEpistemicLogicTest

open DynamicEpistemicLogic Formula

/-! ### A letter -/

/-- Anne and Bill. -/
inductive Person
  /-- She has read the letter. -/
  | anne
  /-- He has not. -/
  | bill
  deriving DecidableEq, Fintype

open Person

/-- The letter contains good news (`true`) or bad news. Anne knows which, Bill does not, and all
this is common knowledge. The atom says that the news is good. -/
def letter : Model Bool Person Unit where
  agent | anne => ⟨fun w v => w = v⟩ | bill => ⟨fun _ _ => True⟩
  val w _ := w = true

instance : ∀ a, DecidableRel (letter.agent a).access
  | anne => fun w v => inferInstanceAs (Decidable (w = v))
  | bill => fun _ _ => inferInstanceAs (Decidable True)

instance (w : Bool) (p : Unit) : Decidable (letter.val w p) :=
  inferInstanceAs (Decidable (w = true))

/-- The news is good. -/
abbrev good : Formula Person Unit := .atom ()

/-- Anne knows whether the news is good. Bill does not, but he knows that Anne does. -/
example : ∀ w, Sat letter w (conj (disj (know anne good) (know anne (neg good)))
    (conj (neg (disj (know bill good) (know bill (neg good))))
      (know bill (disj (know anne good) (know anne (neg good)))))) := by decide

/-- Together they know it. -/
example : Sat letter true (dist {anne, bill} good) ∧
    ¬ Sat letter true (common {anne, bill} good) := by
  decide

/-- When Anne announces it, it becomes common knowledge. -/
example : Sat letter true (.announce good (common {anne, bill} good)) := by decide

/-- "The news is good, and you do not know it": true when Anne says it, false immediately after. -/
example : let m := moore bill ()
    Sat letter true m ∧ ¬ Sat letter true (.announce m m) ∧
      Sat letter true (.announce m (know bill good)) := by decide

/-- If Anne announces that she knows whether it is good, Bill learns nothing: that was common
knowledge. -/
example : Sat letter true (.announce (disj (know anne good) (know anne (neg good)))
    (neg (know bill good))) := by decide

/-- The translation of an announcement, computed. -/
example : translate (.announce good (know bill good) : Formula Person Unit) =
    .imp good (know bill (.imp good good)) := rfl

/-! ### Three cards -/

/-- The six ways to deal the cards 0, 1, 2 to the players 0, 1, 2. -/
def deals : List (Fin 3 → Fin 3) :=
  [![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

/-- Each player sees their own card. The atom `(i, c)` says that player `i` has the card `c`. -/
def hexa : Model (Fin 6) (Fin 3) (Fin 3 × Fin 3) where
  agent i := ⟨fun w v => (deals[w]) i = (deals[v]) i⟩
  val w p := (deals[w]) p.1 = p.2

instance (i : Fin 3) : DecidableRel (hexa.agent i).access :=
  fun w v => inferInstanceAs (Decidable ((deals[w]) i = (deals[v]) i))

instance (w : Fin 6) (p : Fin 3 × Fin 3) : Decidable (hexa.val w p) :=
  inferInstanceAs (Decidable ((deals[w]) p.1 = p.2))

/-- Player `i` has the card `c`. -/
abbrev has (i c : Fin 3) : Formula (Fin 3) (Fin 3 × Fin 3) := .atom (i, c)

/-- In the deal 0, 1, 2, player 0 says "I do not have card 1". Then player 2 knows the deal, and
player 1 does not. -/
example : Sat hexa 0 (.announce (neg (has 0 1))
    (conj (know 2 (has 0 0)) (neg (know 1 (has 0 0))))) := by decide +kernel

/-- Player 0 does not know that player 1 does not know the deal. For all player 0 knows, player 1
has card 2, and then would know it. -/
example : Sat hexa 0 (.announce (neg (has 0 1))
    (neg (know 0 (neg (know 1 (has 0 0)))))) := by decide +kernel

/-- Two of the players together always know the deal. -/
example : ∀ w, Sat hexa w (disj (dist {0, 1} (has 2 0)) (disj (dist {0, 1} (has 2 1))
    (dist {0, 1} (has 2 2)))) := by decide +kernel

/-! ### Announcement and secret -/

/-- A world with an unknown fact. -/
abbrev coin : Model Bool Person Unit := ignorance Person Unit

/-- Anne is secretly told that the atom is true. She knows it, and Bill thinks that she does not. -/
example : let M := coin.update (secret anne good)
    ∀ h, Sat M ⟨(true, true), h⟩ (know anne good) ∧
      Sat M ⟨(true, true), h⟩ (know bill (neg (know anne good))) := by
  intro M h
  refine ⟨sat_update_secret_self anne h, (sat_update_secret (a := anne) (by decide)
    (ψ := neg (know anne good)) ⟨trivial, trivial⟩ h).mpr ?_⟩
  exact fun _ _ hk => Bool.false_ne_true (hk false trivial)

/-- So the update of an S5 model by a secret message is not an S5 model. -/
example : coin.IsS5 ∧ ¬ (coin.update (secret anne good)).IsS5 := by
  refine ⟨isS5_ignorance, fun h => ?_⟩
  exact absurd (h.refl bill ⟨(true, true), rfl⟩).2 (by simp [secret])

/-! ### The muddy children -/

/-- With three children, two of them muddy: nobody knows after the father's words, and the two know
in the next round. -/
example : Sat (muddyModel 3) {0, 2} (announceAll (rounds 3 0) (nobodyKnows 3)) ∧
    Sat (muddyModel 3) {0, 2} (announceAll (rounds 3 1) (know 0 (.atom 0))) ∧
    ¬ Sat (muddyModel 3) {0, 2} (announceAll (rounds 3 1) (know 1 (neg (.atom 1)))) := by
  obtain ⟨-, h₁, h₂⟩ := muddy_children (n := 3) (k := 1) (s := {0, 2}) rfl
  refine ⟨h₁ 0 one_pos, (h₂ 0).1.mpr (by decide), fun h => ?_⟩
  exact sat_rounds.mp (h₂ 1).2 (by decide) (sat_rounds.mp h (by decide))

/-- When both step forward, the third child learns that it is clean. -/
example : (muddyModel 3).val {0, 2} 0 ∧
    Sat (muddyModel 3) {0, 2} (announceAll (rounds 3 1)
      (.announce (conj (know 0 (.atom 0)) (know 2 (.atom 2))) (know 1 (neg (.atom 1))))) := by
  have : ∀ i, DecidableRel ((muddyModel 3).agent i).access :=
    fun i s t => inferInstanceAs (Decidable (s.erase i = t.erase i))
  refine ⟨show (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) by decide, sat_rounds.mpr fun h => ?_⟩
  rintro - ⟨⟨t, ht⟩, hw⟩ (hst : ({0, 2} : Finset (Fin 3)).erase 1 = t.erase 1) (h1 : 1 ∈ t)
  have h0 := sat_know_muddy.mp ((sat_conj ..).mp hw).1
  have h0t : t = {0, 1, 2} := by
    rw [← Finset.insert_erase h1, ← hst]
    decide
  exact absurd (h0t ▸ h0 : (({0, 1, 2} : Finset (Fin 3)).erase 0).card ≤ 1) (by decide)

end DynamicEpistemicLogicTest
