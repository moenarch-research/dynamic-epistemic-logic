/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ModalLogic.Formula
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Relation

/-!
# Epistemic models for several agents

An epistemic model has one accessibility relation for each agent and a valuation. Everybody's
knowledge, common knowledge and distributed knowledge in a group `G` are boxes over relations that
are built from those of the agents: their union, the reflexive transitive closure of the union,
and their intersection. Groups are finite sets of agents.

Announcing a proposition truthfully restricts the model to the worlds at which it is true.

## Main definitions

* `DynamicEpistemicLogic.Model`, `DynamicEpistemicLogic.Operator`,
  `DynamicEpistemicLogic.Model.rel`: models, epistemic operators, and their relations.
* `DynamicEpistemicLogic.Model.IsS5`: all agents have equivalence relations.
* `DynamicEpistemicLogic.Model.restrict`: the restriction of a model to some of its worlds.

## Main statements

* `DynamicEpistemicLogic.Model.IsS5.restrict`: restriction preserves S5. It also preserves
  reflexive, symmetric, transitive and Euclidean relations one by one, but not seriality.

## References

* R. Fagin, J. Y. Halpern, Y. Moses and M. Y. Vardi, *Reasoning About Knowledge*, 1995
* H. van Ditmarsch, W. van der Hoek and B. Kooi, *Dynamic Epistemic Logic*, 2007
-/

@[expose] public section

universe u v w

namespace DynamicEpistemicLogic

open ModalLogic (Frame Valuation)

/-- An epistemic model: accessibility for each agent, and a valuation. -/
structure Model (World : Type u) (Agent : Type v) (Atom : Type w) where
  /-- `(M.agent a).access w v`: at `w`, the agent `a` cannot exclude `v`. -/
  agent : Agent → Frame World
  /-- The worlds at which each atom is true. -/
  val : Valuation World Atom

/-- The epistemic operators. -/
inductive Operator (Agent : Type v) where
  /-- The agent `a` knows. -/
  | know (a : Agent)
  /-- Every agent of the group knows. -/
  | everyone (G : Finset Agent)
  /-- It is common knowledge in the group. -/
  | common (G : Finset Agent)
  /-- The group knows it if its members combine what they know. -/
  | dist (G : Finset Agent)
  deriving DecidableEq

variable {World : Type u} {Agent : Type v} {Atom : Type w}

namespace Model

/-- The relation over which an operator quantifies. For common knowledge it is the reflexive
transitive closure of the union, as in van Ditmarsch, van der Hoek and Kooi. So common knowledge
implies truth even if the relations of the agents are not reflexive. For the empty group, the
relation of distributed knowledge holds between all worlds. -/
def rel (M : Model World Agent Atom) : Operator Agent → Frame World
  | .know a => M.agent a
  | .everyone G => ⟨fun w v => ∃ a ∈ G, (M.agent a).access w v⟩
  | .common G => ⟨Relation.ReflTransGen fun w v => ∃ a ∈ G, (M.agent a).access w v⟩
  | .dist G => ⟨fun w v => ∀ a ∈ G, (M.agent a).access w v⟩

/-- Every agent has an equivalence relation. This is the usual assumption about knowledge: it is
factive, and agents know what they know and what they do not know. -/
structure IsS5 (M : Model World Agent Atom) : Prop where
  /-- Accessibility is reflexive. -/
  refl : ∀ a, (M.agent a).Reflexive
  /-- Accessibility is symmetric. -/
  symm : ∀ a, (M.agent a).Symmetric
  /-- Accessibility is transitive. -/
  trans : ∀ a, (M.agent a).Transitive

/-- The restriction of a model to the worlds with the property `P`. -/
def restrict (M : Model World Agent Atom) (P : World → Prop) : Model {w // P w} Agent Atom where
  agent a := ⟨fun w v => (M.agent a).access w v⟩
  val w := M.val w

variable {M : Model World Agent Atom} {P : World → Prop}

/-- Except for common knowledge, the relations of the restricted model are the restrictions of the
relations. For common knowledge this fails, because a path may leave the set. -/
theorem rel_restrict {o : Operator Agent} (ho : ∀ G, o ≠ .common G) {w v : {w // P w}} :
    ((M.restrict P).rel o).access w v ↔ (M.rel o).access w v := by
  cases o with
  | common G => exact (ho G rfl).elim
  | know a => rfl
  | everyone G => rfl
  | dist G => rfl

/-- Restriction to a set of worlds preserves reflexivity. -/
theorem reflexive_restrict {a : Agent} (h : (M.agent a).Reflexive) :
    ((M.restrict P).agent a).Reflexive :=
  fun w => h w

/-- Restriction to a set of worlds preserves symmetry. -/
theorem symmetric_restrict {a : Agent} (h : (M.agent a).Symmetric) :
    ((M.restrict P).agent a).Symmetric :=
  fun w v => h w v

/-- Restriction to a set of worlds preserves transitivity. -/
theorem transitive_restrict {a : Agent} (h : (M.agent a).Transitive) :
    ((M.restrict P).agent a).Transitive :=
  fun w v u => h w v u

/-- Restriction to a set of worlds preserves the Euclidean condition. -/
theorem euclidean_restrict {a : Agent} (h : (M.agent a).Euclidean) :
    ((M.restrict P).agent a).Euclidean :=
  fun w v u => h w v u

/-- **Announcements preserve S5**: every restriction of an S5 model is an S5 model. -/
theorem IsS5.restrict (h : M.IsS5) (P : World → Prop) : (M.restrict P).IsS5 :=
  ⟨fun a => reflexive_restrict (h.refl a), fun a => symmetric_restrict (h.symm a),
    fun a => transitive_restrict (h.trans a)⟩

/-- Restriction does not preserve seriality, nor therefore the usual conditions on belief. An agent
who sees only worlds that the announcement excludes is left with no alternative. -/
theorem exists_serial_not_serial_restrict :
    ∃ (M : Model Bool Unit Empty) (P : Bool → Prop), (∃ w, P w) ∧ (M.agent ()).Serial ∧
      (M.agent ()).Transitive ∧ (M.agent ()).Euclidean ∧ ¬ ((M.restrict P).agent ()).Serial :=
  ⟨⟨fun _ => ⟨fun _ v => v = true⟩, fun _ a => a.elim⟩, (· = false), ⟨false, rfl⟩,
    fun _ => ⟨true, rfl⟩, fun _ _ _ _ h => h, fun _ _ _ _ h => h,
    fun h => let ⟨⟨_, hv⟩, h'⟩ := h ⟨false, rfl⟩; Bool.false_ne_true (hv.symm.trans h')⟩

/-! ### Isomorphisms -/

/-- An isomorphism of models. -/
structure Iso {World' : Type*} (M : Model World Agent Atom) (N : Model World' Agent Atom) extends
    World ≃ World' where
  /-- Accessibility is the same. -/
  access_iff : ∀ {a w v}, (N.agent a).access (toFun w) (toFun v) ↔ (M.agent a).access w v
  /-- The valuation is the same. -/
  val_iff : ∀ {w p}, N.val (toFun w) p ↔ M.val w p

/-- An isomorphism respects the relations of all operators. -/
theorem Iso.rel_iff {World' : Type*} {N : Model World' Agent Atom} (e : M.Iso N)
    (o : Operator Agent) {w v : World} :
    (N.rel o).access (e.toEquiv w) (e.toEquiv v) ↔ (M.rel o).access w v := by
  cases o with
  | know a => exact e.access_iff
  | everyone G => exact exists_congr fun a => and_congr_right fun _ => e.access_iff
  | dist G => exact forall₂_congr fun a _ => e.access_iff
  | common G =>
    constructor
    · intro h
      have : ∀ x, Relation.ReflTransGen (fun w v => ∃ a ∈ G, (N.agent a).access w v)
          (e.toEquiv w) x → Relation.ReflTransGen (fun w v => ∃ a ∈ G, (M.agent a).access w v) w
            (e.toEquiv.symm x) := by
        intro x hx
        induction hx with
        | refl => simpa using Relation.ReflTransGen.refl
        | @tail y z _ hyz ih =>
          obtain ⟨a, ha, hyz⟩ := hyz
          refine ih.tail ⟨a, ha, ?_⟩
          rw [← e.toEquiv.apply_symm_apply y, ← e.toEquiv.apply_symm_apply z] at hyz
          exact e.access_iff.mp hyz
      have := this _ h
      rwa [e.toEquiv.symm_apply_apply] at this
    · exact fun h => h.lift e.toEquiv fun _ _ ⟨a, ha, h⟩ => ⟨a, ha, e.access_iff.mpr h⟩

/-- Isomorphic models have isomorphic restrictions. -/
def Iso.restrict {World' : Type*} {N : Model World' Agent Atom} (e : M.Iso N) {P : World → Prop}
    {Q : World' → Prop} (h : ∀ w, P w ↔ Q (e.toEquiv w)) :
    (M.restrict P).Iso (N.restrict Q) where
  toEquiv := e.toEquiv.subtypeEquiv h
  access_iff := e.access_iff
  val_iff := e.val_iff

/-- Restricting twice is restricting once, to the worlds that remain. -/
def restrictRestrict (M : Model World Agent Atom) {P Q : World → Prop} {R : {w // P w} → Prop}
    (h : ∀ w, Q w ↔ ∃ hw, R ⟨w, hw⟩) : ((M.restrict P).restrict R).Iso (M.restrict Q) where
  toFun w := ⟨w.1.1, (h _).mpr ⟨w.1.2, w.2⟩⟩
  invFun w := ⟨⟨w.1, ((h _).mp w.2).1⟩, ((h _).mp w.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  access_iff := Iff.rfl
  val_iff := Iff.rfl

end Model

end DynamicEpistemicLogic
