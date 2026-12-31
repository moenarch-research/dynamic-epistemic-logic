/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import DynamicEpistemicLogic.Bisimulation

/-!
# Action models and product update

An action model describes an event that the agents may perceive differently. It has a set of
possible events, each with a precondition, and for each agent a relation that says which events the
agent cannot tell apart. The update of an epistemic model by an action model consists of the pairs
of a world and an event that can happen there. An agent cannot tell two pairs apart exactly if they
can tell apart neither the worlds nor the events. The set of events is usually assumed to be finite
and not empty. That is not needed here.

Public announcements are the action models with a single event. Preconditions are formulas of
`DynamicEpistemicLogic.Formula`. There is no operator for action models in the language.

## Main definitions

* `DynamicEpistemicLogic.ActionModel`, `DynamicEpistemicLogic.Model.update`: action models and
  product update.
* `DynamicEpistemicLogic.announcement`, `DynamicEpistemicLogic.secret`: a public announcement, and a
  message to one agent that the others do not notice.

## Main statements

* `DynamicEpistemicLogic.ActionModel.IsS5.update`: product update preserves S5.
* `DynamicEpistemicLogic.sat_update_announcement`: **announcements are a special case.**
* `DynamicEpistemicLogic.sat_update_know`, `DynamicEpistemicLogic.sat_update_dist`: the reduction
  law for knowledge.
* `DynamicEpistemicLogic.Bisimulation.update`: product update preserves bisimulation.
* `DynamicEpistemicLogic.sat_update_secret`: nothing changes for the agents who are deceived.

## References

* A. Baltag, L. S. Moss and S. Solecki, *The logic of public announcements, common knowledge, and
  private suspicions*, 1998
* H. van Ditmarsch, W. van der Hoek and B. Kooi, *Dynamic Epistemic Logic*, 2007, chapter 6
-/

@[expose] public section

universe u u' v w x

namespace DynamicEpistemicLogic

open ModalLogic (Frame)

/-- An action model: possible events with their preconditions, and for each agent a relation of
indistinguishability between events. -/
structure ActionModel (Event : Type x) (Agent : Type v) (Atom : Type w) where
  /-- `(A.agent a).access e f`: when `e` happens, the agent `a` cannot exclude that `f` happens. -/
  agent : Agent → Frame Event
  /-- An event can happen at the worlds at which its precondition is true. -/
  pre : Event → Formula Agent Atom

variable {World : Type u} {World' : Type u'} {Event : Type x} {Agent : Type v} {Atom : Type w}

/-- Every agent has an equivalence relation between events. -/
structure ActionModel.IsS5 (A : ActionModel Event Agent Atom) : Prop where
  /-- Accessibility is reflexive. -/
  refl : ∀ a, (A.agent a).Reflexive
  /-- Accessibility is symmetric. -/
  symm : ∀ a, (A.agent a).Symmetric
  /-- Accessibility is transitive. -/
  trans : ∀ a, (A.agent a).Transitive

/-- **Product update** of a model by an action model. -/
def Model.update (M : Model World Agent Atom) (A : ActionModel Event Agent Atom) :
    Model {p : World × Event // Sat M p.1 (A.pre p.2)} Agent Atom where
  agent a := ⟨fun p q => (M.agent a).access p.1.1 q.1.1 ∧ (A.agent a).access p.1.2 q.1.2⟩
  val p := M.val p.1.1

/-- Product update preserves S5. -/
theorem ActionModel.IsS5.update {M : Model World Agent Atom} {A : ActionModel Event Agent Atom}
    (hA : A.IsS5) (hM : M.IsS5) : (M.update A).IsS5 :=
  ⟨fun a _ => ⟨hM.refl a _, hA.refl a _⟩, fun a _ _ h => ⟨hM.symm a _ _ h.1, hA.symm a _ _ h.2⟩,
    fun a _ _ _ h h' => ⟨hM.trans a _ _ _ h.1 h'.1, hA.trans a _ _ _ h.2 h'.2⟩⟩

/-! ### Laws -/

section Laws

variable {M : Model World Agent Atom} {A : ActionModel Event Agent Atom} {w : World} {e : Event}
  (he : Sat M w (A.pre e)) (φ : Formula Agent Atom)

/-- **Reduction for knowledge.** After the event `e`, the agent `a` knows `φ` exactly when, for
every event `f` that `a` cannot exclude, `a` knew before that `φ` would be true after `f`. -/
theorem sat_update_know (a : Agent) :
    Sat (M.update A) ⟨(w, e), he⟩ (.know a φ) ↔ ∀ f, (A.agent a).access e f →
      ∀ v, (M.agent a).access w v → ∀ hf : Sat M v (A.pre f), Sat (M.update A) ⟨(v, f), hf⟩ φ :=
  ⟨fun h f hef v hwv hf => h ⟨(v, f), hf⟩ ⟨hwv, hef⟩,
    fun h ⟨(v, f), hf⟩ hv => h f hv.2 v hv.1 hf⟩

/-- Reduction for distributed knowledge. -/
theorem sat_update_dist (G : Finset Agent) :
    Sat (M.update A) ⟨(w, e), he⟩ (.dist G φ) ↔ ∀ f, (∀ a ∈ G, (A.agent a).access e f) →
      ∀ v, (M.rel (.dist G)).access w v →
        ∀ hf : Sat M v (A.pre f), Sat (M.update A) ⟨(v, f), hf⟩ φ :=
  ⟨fun h f hef v hwv hf => h ⟨(v, f), hf⟩ fun a ha => ⟨hwv a ha, hef a ha⟩,
    fun h ⟨(v, f), hf⟩ hv => h f (fun a ha => (hv a ha).2) v (fun a ha => (hv a ha).1) hf⟩

end Laws

/-- Product update preserves bisimulations, if the preconditions are formulas that are invariant
under them. -/
theorem Bisimulation.update {M : Model World Agent Atom} {N : Model World' Agent Atom}
    {Z : World → World' → Prop} (hZ : Bisimulation M N Z) {A : ActionModel Event Agent Atom}
    (hA : ∀ e, (A.pre e).DistFree) :
    Bisimulation (M.update A) (N.update A) fun p q => Z p.1.1 q.1.1 ∧ p.1.2 = q.1.2 where
  atom h p := hZ.atom h.1 p
  forth {a p q r} h hr := by
    obtain ⟨v', hv', hZv⟩ := hZ.forth h.1 hr.1
    exact ⟨⟨(v', r.1.2), (hZ.sat_iff hZv (hA _)).mp r.2⟩, ⟨hv', h.2 ▸ hr.2⟩, hZv, rfl⟩
  back {a p q r} h hr := by
    obtain ⟨v, hv, hZv⟩ := hZ.back h.1 hr.1
    exact ⟨⟨(v, r.1.2), (hZ.sat_iff hZv (hA _)).mpr r.2⟩, ⟨hv, h.2 ▸ hr.2⟩, hZv, rfl⟩

/-! ### Public announcements -/

/-- The action model of the public announcement of `φ`: one event, which everyone recognises. -/
def announcement (φ : Formula Agent Atom) : ActionModel Unit Agent Atom :=
  ⟨fun _ => ⟨fun _ _ => True⟩, fun _ => φ⟩

/-- In the action model of a public announcement the accessibility relations are equivalence
relations. -/
theorem isS5_announcement (φ : Formula Agent Atom) : (announcement φ).IsS5 :=
  ⟨fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩

/-- Updating with the action model of an announcement is restricting the model. -/
def updateAnnouncement (M : Model World Agent Atom) (φ : Formula Agent Atom) :
    (M.restrict fun v => Sat M v φ).Iso (M.update (announcement φ)) where
  toFun w := ⟨(w.1, ()), w.2⟩
  invFun p := ⟨p.1.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  access_iff := ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  val_iff := Iff.rfl

/-- **Public announcements are a special case of product update**: `[φ] ψ` is true exactly when `ψ`
is true after the update with the action model of `φ`. -/
theorem sat_update_announcement (M : Model World Agent Atom) (w : World)
    (φ ψ : Formula Agent Atom) : Sat M w (.announce φ ψ) ↔
      ∀ h : Sat M w φ, Sat (M.update (announcement φ)) ⟨(w, ()), h⟩ ψ :=
  forall_congr' fun h => (sat_iff_of_iso (updateAnnouncement M φ) ⟨w, h⟩ ψ).symm

/-! ### Secret messages -/

/-- The agent `a` is told that `φ`, and all others believe that nothing happens. The event `true` is
the message; the event `false` is that nothing happens. -/
def secret [DecidableEq Agent] (a : Agent) (φ : Formula Agent Atom) :
    ActionModel Bool Agent Atom where
  agent b := ⟨fun e f => if b = a then e = f else f = false⟩
  pre e := if e then φ else .verum

/-- Where nothing happened, everything is as it was. -/
theorem bisimulation_secret [DecidableEq Agent] (M : Model World Agent Atom) (a : Agent)
    (φ : Formula Agent Atom) :
    Bisimulation M (M.update (secret a φ)) fun w p => p.1 = (w, false) where
  atom {w p} h q := by
    change _ ↔ M.val p.1.1 q
    rw [h]
  forth {b w p v} h hv := by
    refine ⟨⟨(v, false), sat_verum M v⟩, ⟨?_, ?_⟩, rfl⟩
    · rwa [h]
    · change if b = a then p.1.2 = false else false = false
      rw [h]
      simp
  back {b w p q} h hq := by
    obtain ⟨h₁, h₂⟩ := hq
    change if b = a then p.1.2 = q.1.2 else q.1.2 = false at h₂
    rw [h] at h₁ h₂
    refine ⟨q.1.1, h₁, Prod.ext rfl ?_⟩
    split at h₂
    exacts [h₂.symm, h₂]

/-- After a secret message to `a`, every other agent knows, or believes, exactly what they did
before. So they may now be wrong about what `a` knows. -/
theorem sat_update_secret [DecidableEq Agent] {M : Model World Agent Atom} {a b : Agent}
    (hab : b ≠ a) {φ ψ : Formula Agent Atom} (hψ : ψ.DistFree) {w : World} (hw : Sat M w φ) :
    Sat (M.update (secret a φ)) ⟨(w, true), hw⟩ (.know b ψ) ↔ Sat M w (.know b ψ) := by
  constructor
  · intro h v hv
    refine ((bisimulation_secret M a φ).sat_iff rfl hψ).mpr
      (h ⟨(v, false), sat_verum M v⟩ ⟨hv, ?_⟩)
    change if b = a then _ else _
    simp [hab]
  · intro h q hq
    have hq₂ : q.1.2 = false := by
      have := hq.2
      change if b = a then _ else _ at this
      simpa [hab] using this
    exact ((bisimulation_secret M a φ).sat_iff (w := q.1.1) (Prod.ext rfl hq₂) hψ).mp (h _ hq.1)

/-- The agent who gets the message learns it, if it is an atom: after a secret message that `p`, the
agent `a` knows `p`. -/
theorem sat_update_secret_self [DecidableEq Agent] {M : Model World Agent Atom} (a : Agent)
    {p : Atom} {w : World} (hw : Sat M w (.atom p)) :
    Sat (M.update (secret a (.atom p))) ⟨(w, true), hw⟩ (.know a (.atom p)) := by
  rintro ⟨⟨v, e⟩, hv⟩ hq
  have : true = e := by
    have := hq.2
    change if a = a then _ else _ at this
    simpa using this
  subst this
  exact hv

end DynamicEpistemicLogic
