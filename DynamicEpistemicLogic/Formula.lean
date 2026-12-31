/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import DynamicEpistemicLogic.Model
public import Mathlib.Tactic.Tauto

/-!
# Public announcement logic: formulas and truth

The language has the epistemic operators of a group of agents and public announcements. `[φ] ψ`
says that `ψ` is true after `φ` has been announced truthfully: if `φ` is true, then `ψ` is true
in the model restricted to the worlds at which `φ` is true.

## Main definitions

* `DynamicEpistemicLogic.Formula`, `DynamicEpistemicLogic.Sat`: syntax and truth.
* `DynamicEpistemicLogic.Valid`: truth at all worlds of all models.

## Main statements

* `DynamicEpistemicLogic.sat_common_iff`: common knowledge is the fixed point `φ ∧ E C φ`.
* `DynamicEpistemicLogic.sat_common_of_induction`: the induction rule, which makes it the greatest
  one.
* `DynamicEpistemicLogic.sat_common_iff_iterate`: common knowledge is truth of `φ` and of all
  iterations "everyone knows that everyone knows … that `φ`".
* `DynamicEpistemicLogic.sat_iff_of_iso`: isomorphic models satisfy the same formulas.

## References

* J. Plaza, *Logics of public communications*, 1989
* H. van Ditmarsch, W. van der Hoek and B. Kooi, *Dynamic Epistemic Logic*, 2007
-/

@[expose] public section

universe u u' v w

namespace DynamicEpistemicLogic

/-- Formulas of public announcement logic with group operators. -/
inductive Formula (Agent : Type v) (Atom : Type w) where
  /-- An atomic formula. -/
  | atom : Atom → Formula Agent Atom
  /-- Falsity. -/
  | falsum : Formula Agent Atom
  /-- Implication. -/
  | imp : Formula Agent Atom → Formula Agent Atom → Formula Agent Atom
  /-- An epistemic operator. -/
  | op : Operator Agent → Formula Agent Atom → Formula Agent Atom
  /-- `announce φ ψ` is `[φ] ψ`: after the truthful announcement of `φ`, `ψ` is true. -/
  | announce : Formula Agent Atom → Formula Agent Atom → Formula Agent Atom
  deriving DecidableEq

namespace Formula

variable {Agent : Type v} {Atom : Type w}

/-- Negation: `φ → ⊥`. -/
def neg (φ : Formula Agent Atom) : Formula Agent Atom := .imp φ .falsum

/-- Truth, as `⊥ → ⊥`. -/
def verum : Formula Agent Atom := .imp .falsum .falsum

/-- Conjunction in its classical encoding `¬(φ → ¬ψ)`. -/
def conj (φ ψ : Formula Agent Atom) : Formula Agent Atom := neg (.imp φ (neg ψ))

/-- Disjunction in its classical encoding `¬φ → ψ`. -/
def disj (φ ψ : Formula Agent Atom) : Formula Agent Atom := .imp (neg φ) ψ

/-- Equivalence, as the conjunction of both implications. -/
def iff (φ ψ : Formula Agent Atom) : Formula Agent Atom := conj (.imp φ ψ) (.imp ψ φ)

/-- `K a φ`: the agent `a` knows that `φ`. -/
abbrev know (a : Agent) (φ : Formula Agent Atom) : Formula Agent Atom := .op (.know a) φ

/-- `E G φ`: everyone in `G` knows that `φ`. -/
abbrev everyone (G : Finset Agent) (φ : Formula Agent Atom) : Formula Agent Atom :=
  .op (.everyone G) φ

/-- `C G φ`: it is common knowledge in `G` that `φ`. -/
abbrev common (G : Finset Agent) (φ : Formula Agent Atom) : Formula Agent Atom :=
  .op (.common G) φ

/-- `D G φ`: it is distributed knowledge in `G` that `φ`. -/
abbrev dist (G : Finset Agent) (φ : Formula Agent Atom) : Formula Agent Atom :=
  .op (.dist G) φ

/-- The conjunction of the formulas of a list. -/
def bigConj (L : List (Formula Agent Atom)) : Formula Agent Atom := L.foldr conj verum

/-- The disjunction of the formulas of a list. -/
def bigDisj (L : List (Formula Agent Atom)) : Formula Agent Atom := L.foldr disj falsum

/-- `[φ₁] [φ₂] … ψ`: the truth of `ψ` after a sequence of announcements. -/
def announceAll (L : List (Formula Agent Atom)) (ψ : Formula Agent Atom) : Formula Agent Atom :=
  L.foldr announce ψ

end Formula

variable {World : Type u} {World' : Type u'} {Agent : Type v} {Atom : Type w}

/-- `Sat M w φ`: the formula `φ` is true at the world `w` of `M`. -/
def Sat : ∀ {World : Type u}, Model World Agent Atom → World → Formula Agent Atom → Prop
  | _, M, w, .atom p => M.val w p
  | _, _, _, .falsum => False
  | _, M, w, .imp φ ψ => Sat M w φ → Sat M w ψ
  | _, M, w, .op o φ => ∀ v, (M.rel o).access w v → Sat M v φ
  | _, M, w, .announce φ ψ =>
    ∀ h : Sat M w φ, Sat (M.restrict fun v => Sat M v φ) ⟨w, h⟩ ψ

section Sat

variable (M : Model World Agent Atom) (w : World) (φ ψ : Formula Agent Atom)

@[simp] theorem sat_atom (p : Atom) : Sat M w (.atom p) ↔ M.val w p := Iff.rfl

@[simp] theorem sat_falsum : Sat M w .falsum ↔ False := Iff.rfl

@[simp] theorem sat_imp : Sat M w (.imp φ ψ) ↔ (Sat M w φ → Sat M w ψ) := Iff.rfl

@[simp] theorem sat_op (o : Operator Agent) :
    Sat M w (.op o φ) ↔ ∀ v, (M.rel o).access w v → Sat M v φ := Iff.rfl

/-- The truth condition of `[φ] ψ`: if `φ` is true at `w`, then `ψ` is true at `w` in the model
restricted to the worlds with `φ`. -/
theorem sat_announce : Sat M w (.announce φ ψ) ↔
    ∀ h : Sat M w φ, Sat (M.restrict fun v => Sat M v φ) ⟨w, h⟩ ψ := Iff.rfl

@[simp] theorem sat_neg : Sat M w φ.neg ↔ ¬ Sat M w φ := Iff.rfl

@[simp] theorem sat_verum : Sat M w .verum := id

@[simp] theorem sat_conj : Sat M w (φ.conj ψ) ↔ Sat M w φ ∧ Sat M w ψ := by
  simp [Formula.conj]

@[simp] theorem sat_disj : Sat M w (φ.disj ψ) ↔ Sat M w φ ∨ Sat M w ψ := by
  simp [Formula.disj, or_iff_not_imp_left]

@[simp] theorem sat_iff : Sat M w (φ.iff ψ) ↔ (Sat M w φ ↔ Sat M w ψ) := by
  simp [Formula.iff, iff_iff_implies_and_implies]

@[simp] theorem sat_bigConj (L : List (Formula Agent Atom)) :
    Sat M w (.bigConj L) ↔ ∀ φ ∈ L, Sat M w φ := by
  induction L with
  | nil => simp [Formula.bigConj]
  | cons φ L ih => simp [Formula.bigConj, ← ih]

@[simp] theorem sat_bigDisj (L : List (Formula Agent Atom)) :
    Sat M w (.bigDisj L) ↔ ∃ φ ∈ L, Sat M w φ := by
  induction L with
  | nil => simp [Formula.bigDisj]
  | cons φ L ih => simp [Formula.bigDisj, ← ih]

end Sat

/-- `Valid φ`: the formula is true at every world of every model with worlds in the universe `u`. -/
def Valid (φ : Formula Agent Atom) : Prop :=
  ∀ (World : Type u) (M : Model World Agent Atom) (w : World), Sat M w φ

/-- Isomorphic models satisfy the same formulas. -/
theorem sat_iff_of_iso {M : Model World Agent Atom} {N : Model World' Agent Atom} (e : M.Iso N)
    (w : World) (φ : Formula Agent Atom) : Sat N (e.toEquiv w) φ ↔ Sat M w φ := by
  induction φ generalizing World World' with
  | atom p => exact e.val_iff
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ e w) (ih₂ e w)
  | op o φ ih =>
    refine ⟨fun h v hv => (ih e v).mp (h _ ((e.rel_iff o).mpr hv)), fun h v' hv' => ?_⟩
    obtain ⟨v, rfl⟩ := e.toEquiv.surjective v'
    exact (ih e v).mpr (h v ((e.rel_iff o).mp hv'))
  | announce φ ψ ih₁ ih₂ =>
    let e' := e.restrict (P := fun v => Sat M v φ) (Q := fun v => Sat N v φ) fun v => (ih₁ e v).symm
    exact ⟨fun h hw => (ih₂ e' ⟨w, hw⟩).mp (h ((ih₁ e w).mpr hw)),
      fun h hw => (ih₂ e' ⟨w, (ih₁ e w).mp hw⟩).mpr (h ((ih₁ e w).mp hw))⟩

/-- Announcing equivalent formulas has the same effect. -/
theorem sat_announce_congr {M : Model World Agent Atom} {φ φ' : Formula Agent Atom}
    (h : ∀ v, Sat M v φ ↔ Sat M v φ') (w : World) (ψ : Formula Agent Atom) :
    Sat M w (.announce φ ψ) ↔ Sat M w (.announce φ' ψ) := by
  let e : (M.restrict fun v => Sat M v φ).Iso (M.restrict fun v => Sat M v φ') :=
    Model.Iso.restrict ⟨.refl World, Iff.rfl, Iff.rfl⟩ h
  exact ⟨fun hφ hw => (sat_iff_of_iso e ⟨w, (h w).mpr hw⟩ ψ).mpr (hφ _),
    fun hφ hw => (sat_iff_of_iso e ⟨w, hw⟩ ψ).mp (hφ _)⟩

/-! ### Laws of the group operators -/

section Group

variable {M : Model World Agent Atom} {w : World} {G : Finset Agent} {φ : Formula Agent Atom}

/-- Everyone in the group knows it exactly when each member does. -/
theorem sat_everyone_iff :
    Sat M w (.everyone G φ) ↔ ∀ a ∈ G, Sat M w (.know a φ) :=
  ⟨fun h a ha v hv => h v ⟨a, ha, hv⟩, fun h v ⟨a, ha, hv⟩ => h a ha v hv⟩

/-- What one member of the group knows is distributed knowledge. -/
theorem sat_dist_of_know {a : Agent} (ha : a ∈ G) (h : Sat M w (.know a φ)) :
    Sat M w (.dist G φ) :=
  fun v hv => h v (hv a ha)

/-- **The fixed point of common knowledge**: `C φ ↔ φ ∧ E C φ`. -/
theorem sat_common_iff :
    Sat M w (.common G φ) ↔ Sat M w φ ∧ Sat M w (.everyone G (.common G φ)) := by
  refine ⟨fun h => ⟨h w .refl, fun v hv u hu => h u (.head hv hu)⟩, fun h v hv => ?_⟩
  rcases Relation.ReflTransGen.cases_head hv with rfl | ⟨u, hu, huv⟩
  exacts [h.1, h.2 u hu v huv]

/-- **The induction rule for common knowledge.** Let `P` be a property of worlds that implies `φ`
and that everyone in the group knows whenever it holds. Then `P` implies common knowledge of `φ`. -/
theorem sat_common_of_induction {P : World → Prop} (hφ : ∀ v, P v → Sat M v φ)
    (hstep : ∀ v u, P v → (M.rel (.everyone G)).access v u → P u) (hw : P w) :
    Sat M w (.common G φ) := by
  intro v hv
  refine hφ v ?_
  induction hv with
  | refl => exact hw
  | tail _ h ih => exact hstep _ _ ih h

/-- The induction axiom: `φ ∧ C (φ → E φ) → C φ`. -/
theorem sat_common_of_sat_common_imp (h : Sat M w φ)
    (hC : Sat M w (.common G (.imp φ (.everyone G φ)))) : Sat M w (.common G φ) := by
  intro v hv
  induction hv with
  | refl => exact h
  | tail hv hstep ih => exact hC _ hv ih _ hstep

/-- `n` times "everyone in `G` knows that". -/
def iterEveryone (G : Finset Agent) : ℕ → Formula Agent Atom → Formula Agent Atom
  | 0, φ => φ
  | n + 1, φ => .everyone G (iterEveryone G n φ)

/-- Common knowledge of `φ` is truth of `φ`, `E φ`, `E E φ`, and so on. -/
theorem sat_common_iff_iterate :
    Sat M w (.common G φ) ↔ ∀ n, Sat M w (iterEveryone G n φ) := by
  constructor
  · intro h n
    induction n generalizing w with
    | zero => exact h w .refl
    | succ n ih => exact fun v hv => ih (sat_common_iff.mp h |>.2 v hv)
  · intro h v hv
    induction hv using Relation.ReflTransGen.head_induction_on with
    | refl => exact h 0
    | head hstep _ ih => exact ih fun n => h (n + 1) _ hstep

/-- If the relations are reflexive and the group is not empty, the transitive closure gives the same
notion of common knowledge. This is the definition in Fagin, Halpern, Moses and Vardi. -/
theorem sat_common_iff_transGen (hM : ∀ a, (M.agent a).Reflexive) (hG : G.Nonempty) :
    Sat M w (.common G φ) ↔
      ∀ v, Relation.TransGen (M.rel (.everyone G)).access w v → Sat M v φ := by
  refine ⟨fun h v hv => h v hv.to_reflTransGen, fun h v hv => ?_⟩
  obtain ⟨a, ha⟩ := hG
  exact h v (.trans_right hv (.single ⟨a, ha, hM a v⟩))

end Group

end DynamicEpistemicLogic
