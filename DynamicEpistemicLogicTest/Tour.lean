/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import DynamicEpistemicLogic
import Mathlib.Data.Fintype.Powerset

/-!
# The father tells them what they know already

Three children have been playing outside. Child 0 and child 1 have mud on their foreheads, child 2
has not. Each sees the others, but not itself. Their father says: “At least one of you is muddy.”
All three can see that. Then he asks: “Who knows whether they are muddy?” Nobody answers. He asks
the same question again, and now child 0 and child 1 say: “I am muddy.”

What has changed between the first question and the second? No child has washed or looked into a
mirror. The father has said nothing new. And nobody said anything after the first question.

**Dynamic epistemic logic** describes how words, and also silence, change what people know, and
what they know about each other. It solves the puzzle for any number of children.
-/

namespace DynamicEpistemicLogicTest.Tour

open DynamicEpistemicLogic Formula

/-!
# Eight possible situations

Each child is muddy or clean, so there are eight possibilities. In the picture each is named by
the set of the muddy children. A child does not see itself. So it cannot tell two situations apart
that differ only in its own forehead. The number at a line says which child that is.

```figure
e (0,2) "none"
a (1.5,2) "0"
b (0.7,1.25) "1"
c (0,0.75) "2"
ab (2.2,1.25) "0 1" .accent
ac (1.5,0.75) "0 2"
bc (0.7,0) "1 2"
abc (2.2,0) "0 1 2"
e -- a "0"
b -- ab "0"
c -- ac "0"
bc -- abc "0"
e -- b "1"
a -- ab "1"
c -- bc "1"
ac -- abc "1"
e -- c "2"
a -- ac "2"
b -- bc "2"
ab -- abc "2"
caption: The model `muddyModel 3`. In truth children 0 and 1 are muddy.
```

A child **knows** what is true in all situations that it cannot tell from the real one. In the
real situation, child 0 considers it possible that only child 1 is muddy.
-/

instance : ∀ i, DecidableRel ((muddyModel 3).agent i).access :=
  fun i s t => inferInstanceAs (Decidable (s.erase i = t.erase i))

instance (s : Finset (Fin 3)) (i : Fin 3) : Decidable ((muddyModel 3).val s i) :=
  inferInstanceAs (Decidable (i ∈ s))

/-- The real situation. -/
abbrev real : Finset (Fin 3) := {0, 1}

/-- `muddy i` says that child `i` is muddy. -/
abbrev muddy (i : Fin 3) : Formula (Fin 3) (Fin 3) := .atom i

/-- Child 0 knows that child 1 is muddy, but not that it is muddy itself. -/
example : Sat (muddyModel 3) real (know 0 (muddy 1)) ∧
    ¬ Sat (muddyModel 3) real (know 0 (muddy 0)) := by decide +kernel

/-!
# To announce is to delete

When something is announced in public, everybody can strike out the situations in which it is
false. And everybody sees that everybody does so. The formula `[φ] ψ`, written `announce φ ψ`,
says: after the truthful announcement of `φ`, `ψ` is true. To evaluate it, one deletes all
situations in which `φ` is false and goes on in what is left.

The father's words delete the situation “none”. Then the silence deletes more. If only child 0
were muddy, it would see two clean faces and would have answered at once. So the situations with
exactly one muddy child go as well. Four are left:

```figure
abc (1.5,0) "0 1 2"
ab (0,1) "0 1" .accent
ac (1.5,1) "0 2"
bc (3,1) "1 2"
ab -- abc "2"
ac -- abc "1"
bc -- abc "0"
caption: After the father's words and one round of silence. Only child 2 still has an alternative
to the real situation.
```
-/

/-- After the father's announcement, nobody knows whether they are muddy. -/
example : Sat (muddyModel 3) real
    (.announce (someMuddy 3) (nobodyKnows 3)) := by decide +kernel

/-- After the silence, child 0 knows it, and child 2 does not. -/
example : Sat (muddyModel 3) real (.announce (someMuddy 3) (.announce (nobodyKnows 3)
    (conj (know 0 (muddy 0)) (neg (knowsWhether 2))))) := by decide +kernel

/-!
The general theorem is about `n` children, of whom `k + 1` are muddy. `rounds n r` is the list of
announcements: the father's words, and then `r` times “nobody knows”. In the first `k` rounds
nobody knows. In the next one the children who know that they are muddy are exactly the muddy
ones.
-/

example {n k : ℕ} {s : Finset (Fin n)} (hs : s.card = k + 1) :
    (∀ r < k, Sat (muddyModel n) s (announceAll (rounds n r) (nobodyKnows n))) ∧
    ∀ i, Sat (muddyModel n) s (announceAll (rounds n k) (know i (.atom i))) ↔ i ∈ s :=
  ⟨(muddy_children hs).2.1, fun i => ((muddy_children hs).2.2 i).1⟩

/-!
# What was new in the father's words

Everybody knew that somebody was muddy. But did child 0 know that child 1 knew it? Child 0 thinks
that it may be clean itself. Then child 1 would see no mud at all, and would not know that
somebody is muddy. So child 0 does not know that child 1 knows it.
-/

example : Sat (muddyModel 3) real (everyone {0, 1, 2} (someMuddy 3)) ∧
    ¬ Sat (muddyModel 3) real (know 0 (know 1 (someMuddy 3))) := by decide +kernel

/-!
Something is **common knowledge** if everybody knows it, everybody knows that everybody knows it,
and so on without end. In the picture: it is true wherever one can get along the lines, in any
number of steps. Before the father speaks, one can get from anywhere to “none”. So it is not
common knowledge that somebody is muddy, however many are. After he has spoken it is.
-/

example (n : ℕ) (s : Finset (Fin n)) :
    ¬ Sat (muddyModel n) s (common Finset.univ (someMuddy n)) :=
  not_common_someMuddy s

example : Sat (muddyModel 3) real
    (.announce (someMuddy 3) (common {0, 1, 2} (someMuddy 3))) := by decide +kernel

/-!
# True when it is said, false afterwards

“Nobody knows whether they are muddy” is true when it is announced for the first time. By being
announced it becomes false, since children 0 and 1 now know. So an announcement need not make its
content known, not even if it is true and everybody believes it.

The simplest sentence of this kind is due to Moore: “`p` is true, and you do not know it.” After
it has been announced it is false, always.
-/

example (a : Fin 3) (p : Fin 3) :
    Valid (.announce (moore a p) (neg (moore a p)) : Formula (Fin 3) (Fin 3)) :=
  valid_announce_moore a p

/-!
Which sentences are safe? The library proves it for **positive** ones. They are built from facts
and negated facts with “and”, “or” and “knows”, so that no “does not know” occurs; certain
announcements are allowed too. A positive sentence that is true stays true whatever is announced.
So it is true after its own announcement.
-/

example {φ : Formula (Fin 3) (Fin 3)} (h : Positive φ) : Valid (.announce φ φ) :=
  h.successful

/-!
# What can be said without announcements

One can work out in advance what an announcement will do. Child `a` will know `ψ` after `φ` has
been announced exactly if `a` knows now that `ψ` will be true after `φ` has been announced,
provided that `φ` is true at all. With such laws one can push an announcement inwards until it
disappears. The function `translate` does this, and `decide` or `rfl` can compute it.
-/

example : translate (.announce (muddy 1) (know 0 (muddy 1))) =
    .imp (muddy 1) (know 0 (.imp (muddy 1) (muddy 1))) := rfl

/-- Every formula without common knowledge is equivalent to one without announcements. -/
example {φ : Formula (Fin 3) (Fin 3)} (h : φ.CommonFree) :
    ∃ ψ : Formula (Fin 3) (Fin 3), ψ.AnnouncementFree ∧ ψ.CommonFree ∧
      ∀ (World : Type) (M : Model World (Fin 3) (Fin 3)) (w : World),
        Sat M w ψ ↔ Sat M w φ :=
  exists_announcementFree h

/-!
With common knowledge the translation stops. It is known that announcements then do say something
new, but this is not proved here.

Not everything is said in public. Suppose that the father whispers `p` to child `a`, and that the
others notice nothing. Then child `a` knows `p`, and the others go on thinking what they thought
before, which may now be wrong. For this the library has **action models**: the possible events,
and who can tell which events apart. `Model.update` computes the new situation,
`sat_update_secret` is the theorem about whispering, and `sat_update_announcement` shows that
public announcements are a special case.
-/

end DynamicEpistemicLogicTest.Tour
