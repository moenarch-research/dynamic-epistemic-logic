/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import DynamicEpistemicLogic
import Mathlib.Data.Fintype.Card

/-! Each definition holds in one case and fails in another, and the hypotheses of the main
theorems can be satisfied together. -/

namespace DynamicEpistemicLogicTest.Sanity

open DynamicEpistemicLogic Formula

/-! ### Models -/

example : (ignorance Unit Unit).IsS5 ∧
    ¬ (⟨fun _ => ⟨fun _ _ => False⟩, fun _ _ => True⟩ : Model Unit Unit Unit).IsS5 :=
  ⟨isS5_ignorance, fun h => h.refl () ()⟩

/-- A path 0 – 1 – 2: the agents `false` and `true` confuse one pair each. -/
def path : Model (Fin 3) Bool Unit where
  agent a := ⟨fun w v => w = v ∨ if a then w ≠ 0 ∧ v ≠ 0 else w ≠ 2 ∧ v ≠ 2⟩
  val w _ := w ≠ 2

instance (a : Bool) : DecidableRel (path.agent a).access := fun w v =>
  inferInstanceAs (Decidable (w = v ∨ if a then w ≠ 0 ∧ v ≠ 0 else w ≠ 2 ∧ v ≠ 2))

instance (w : Fin 3) (p : Unit) : Decidable (path.val w p) := inferInstanceAs (Decidable (w ≠ 2))

/-- The atom. -/
abbrev p : Formula Bool Unit := .atom ()

/-- The group of both agents. -/
abbrev G : Finset Bool := {false, true}

/-- The four operators are different: at 0 everyone knows `p`, but not that everyone knows it; at 1
only distributed knowledge remains, because one agent considers 2 possible. -/
example : Sat path 0 (everyone G p) ∧ ¬ Sat path 0 (everyone G (everyone G p)) ∧
    ¬ Sat path 0 (common G p) ∧ ¬ Sat path 1 (everyone G p) ∧ Sat path 1 (know false p) ∧
    ¬ Sat path 1 (know true p) ∧ Sat path 1 (dist G p) := by decide

/-- "Everyone knows", said once, is true at 0, and said twice it is false. Said no times it is the
formula itself. So common knowledge fails at the second level. -/
example : iterEveryone G 0 p = p ∧ Sat path 0 (iterEveryone G 1 p) ∧
    ¬ Sat path 0 (iterEveryone G 2 p) := by decide

/-- Restriction can create common knowledge, because it cuts paths: the exception in the theorem on
restricted relations is needed. -/
example : (path.rel (.common G)).access 0 2 ∧
    ∃ (P : Fin 3 → Prop) (w v : {w // P w}), (path.rel (.common G)).access w v ∧
      ¬ ((path.restrict P).rel (.common G)).access w v := by
  have h01 : ∃ a ∈ G, (path.agent a).access 0 1 := ⟨false, by decide, by decide⟩
  have h12 : ∃ a ∈ G, (path.agent a).access 1 2 := ⟨true, by decide, by decide⟩
  have h02 : (path.rel (.common G)).access 0 2 := .head h01 (.single h12)
  refine ⟨h02, (· ≠ 1), ⟨0, by decide⟩, ⟨2, by decide⟩, h02, fun h => ?_⟩
  have hstep : ∀ a (z : Fin 3), (path.agent a).access 0 z → z ≠ 1 → z = 0 := by decide
  have key : ∀ v : {w : Fin 3 // w ≠ 1}, ((path.restrict (· ≠ 1)).rel (.common G)).access
      ⟨0, by decide⟩ v → v.1 = 0 := by
    intro v hv
    induction hv with
    | refl => rfl
    | @tail x y _ hxy ih =>
      obtain ⟨a, _, hxy⟩ := hxy
      have hxy : (path.agent a).access x.1 y.1 := hxy
      rw [ih] at hxy
      exact hstep a y.1 hxy y.2
  exact absurd (key _ h) (by decide)

/-- An isomorphism carries truth along. The model `path` is isomorphic to itself in only one
direction: exchanging the ends changes the atom. -/
example : ¬ ∃ e : path.Iso path, e.toEquiv 0 = 2 := fun ⟨e, h⟩ =>
  absurd ((e.val_iff (w := 0) (p := ())).mpr (by decide)) (by
    change ¬ path.val (e.toEquiv 0) ()
    rw [h]; decide)

/-- A homomorphism need not be an isomorphism, and it must respect the atom. The inclusion of the
worlds 0 and 1 is one, and the map of all worlds to 0 is none. -/
example : IsHom (path.restrict (· ≠ 2)) path Subtype.val ∧ ¬ IsHom path path fun _ => 0 :=
  ⟨isHom_val _, fun h => absurd ((h.val (w := 2) (p := ())).mpr (by decide)) (by decide)⟩

/-! ### The language -/

/-- An announcement that is false makes everything true after it, and a true one does not. -/
example : Sat path 2 (.announce p .falsum) ∧ ¬ Sat path 0 (.announce p .falsum) := by decide

/-- `[φ] ψ` is not `φ → ψ`, nor is `[φ] K ψ` the same as `K [φ] ψ`. -/
example : Sat path 1 (.announce p (know true p)) ∧ ¬ Sat path 1 (.imp p (know true p)) ∧
    Sat path 2 (.announce p (know true .falsum)) ∧
    ¬ Sat path 2 (know true (.announce p .falsum)) := by decide

/-- There is no reduction axiom of the same form for common knowledge. Here `φ` is false at the
world 1 only. After its announcement 2 cannot be reached from 0 any more, while before it can. -/
example : let φ : Formula Bool Unit := disj (know true p) (neg p)
    Sat path 0 (.announce φ (common G p)) ∧
      ¬ Sat path 0 (.imp φ (common G (.announce φ p))) := by decide

/-- The rule for common knowledge after an announcement applies there, with `p` for `χ`. -/
example : Sat path 0 (.announce (disj (know true p) (neg p)) (common G p)) :=
  sat_announce_common_of_induction (χ := p) (by decide) (by decide) (by decide)

example : (know true p).CommonFree ∧ ¬ (common G p).CommonFree ∧
    (know true p).AnnouncementFree ∧ ¬ (Formula.announce p p).AnnouncementFree :=
  ⟨trivial, id, trivial, id⟩

/-- The translation removes nested announcements. -/
example : (translate (.announce p (.announce (know true p) (know false p)))).AnnouncementFree :=
  (announcementFree_translate (by exact ⟨trivial, trivial, trivial⟩)).1

/-- Distributed knowledge of the empty group is truth at all worlds, and common knowledge of the
empty group is truth. -/
example : ¬ Sat path 0 (dist ∅ p) ∧ Sat path 0 (common ∅ p) := by decide

/-- Without reflexivity, the definition of common knowledge by the transitive closure differs. -/
example : ∃ M : Model Unit Unit Unit, ¬ Sat M () (common {()} (.atom ())) ∧
    ∀ v, Relation.TransGen (M.rel (.everyone {()})).access () v → Sat M v (.atom ()) := by
  refine ⟨⟨fun _ => ⟨fun _ _ => False⟩, fun _ _ => False⟩, fun h => h () .refl, fun v hv => ?_⟩
  obtain ⟨_, _, h⟩ | ⟨_, _, _, h⟩ := hv
  all_goals exact h.elim

/-! ### Successful formulas -/

/-- Positive formulas exist beyond the atoms, and the Moore sentence is not one of them. -/
example : Positive (know true (disj p (neg p))) ∧ ¬ Positive (moore true () : Formula Bool Unit) :=
  ⟨.op _ (.disj (.atom ()) (.negAtom ())), fun h => not_successful_moore true () h.successful⟩

/-- `¬K p` is not positive, and it is not preserved: at world 1 the agent `true` does not know `p`,
and learns it. -/
example : Sat path 1 (neg (know true p)) ∧
    ¬ Sat path 1 (.announce p (neg (know true p))) := by decide

/-- A formula can be successful without being positive. -/
example : Successful.{0} (neg (know true verum) : Formula Bool Unit) :=
  fun _ _ _ h => absurd (fun _ _ => id) h

/-- "The agent does not know `p`" is successful on S5 models, and not on all models. -/
example : (∀ (World : Type) (M : Model World Bool Unit) (w : World), M.IsS5 →
      Sat M w (.announce (neg (know true p)) (neg (know true p)))) ∧
    ¬ Successful.{0} (neg (know true p)) :=
  ⟨fun _ _ w hM => sat_announce_neg_know (hM.refl true) () w, not_successful_neg_know true ()⟩

/-- Announcements of negated positive formulas are allowed. -/
example : Positive (.announce (neg p) (know true p)) := .announce (.atom ()) (.op _ (.atom ()))

/-! ### Bisimulation -/

/-- Equality is a bisimulation. -/
example : Bisimulation path path (· = ·) where
  atom h _ := h ▸ Iff.rfl
  forth h hv := ⟨_, h ▸ hv, rfl⟩
  back h hv := ⟨_, h ▸ hv, rfl⟩

/-- Worlds that differ in the atom are not bisimilar. -/
example (Z : Fin 3 → Fin 3 → Prop) (h : Bisimulation path path Z) : ¬ Z 0 2 :=
  fun h' => (h.atom h' ()).mp (by decide) rfl

/-! ### Action models -/

/-- An announcement is an S5 action model, a secret message is not. -/
example : (announcement p).IsS5 ∧ ¬ (secret true p).IsS5 :=
  ⟨isS5_announcement p, fun h => by simpa [secret] using h.refl false true⟩

/-- In a product update the preconditions matter: no pair of the world 2 and the announcement of `p`
is left. -/
example : ¬ ∃ q : {q : Fin 3 × Unit // Sat path q.1 ((announcement p).pre q.2)}, q.1.1 = 2 :=
  fun ⟨⟨⟨_, _⟩, hw⟩, h⟩ => hw h

/-- Updating `path` with the announcement of `p` gives the restriction to the two worlds where `p`
is true: the world stays the same, and the event is added. The model `path` itself has a world
more, so it is not isomorphic to the updated model. -/
example : (∀ w, ((updateAnnouncement path p).toEquiv w).1 = (w.1, ())) ∧
    (∀ q, ((updateAnnouncement path p).toEquiv.symm q).1 = q.1.1) ∧
    IsEmpty (path.Iso (path.update (announcement p))) := by
  refine ⟨fun _ => rfl, fun _ => rfl, ⟨fun e => ?_⟩⟩
  -- All three worlds would go to worlds with the atom, and 2 does not have it.
  exact absurd ((e.val_iff (w := 2) (p := ())).mp (e.toEquiv 2).2) (by decide)

/-! ### The muddy children -/

/-- The hypothesis of the main theorem can be satisfied for every number of children. -/
example (k n : ℕ) (h : k + 1 ≤ n) : ∃ s : Finset (Fin n), s.card = k + 1 := by
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := k + 1) (by rwa [Finset.card_univ, Fintype.card_fin])
  exact ⟨s, hs⟩

end DynamicEpistemicLogicTest.Sanity
