/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import DynamicEpistemicLogic.Formula

/-!
# Reduction of public announcements

For every form of `ψ` except common knowledge, `[φ] ψ` is equivalent to a formula in which the
announcement stands before the parts of `ψ` only. Applying these equivalences from the inside to
the outside removes all announcements. So public announcement logic without common knowledge has
the same expressive power as epistemic logic with distributed knowledge.

The translation is a function that is defined by recursion on formulas, and so it terminates. The
usual proof needs a complexity measure, because it rewrites from the outside. Working from the
inside avoids this: when an announcement is removed, the formula after it has none.

## Main definitions

* `DynamicEpistemicLogic.push`, `DynamicEpistemicLogic.translate`: the translation.
* `DynamicEpistemicLogic.Formula.AnnouncementFree`, `DynamicEpistemicLogic.Formula.CommonFree`:
  formulas without announcements, and without common knowledge.

## Main statements

* `DynamicEpistemicLogic.valid_announce_atom`, `DynamicEpistemicLogic.valid_announce_falsum`,
  `DynamicEpistemicLogic.valid_announce_imp`, `DynamicEpistemicLogic.valid_announce_op`,
  `DynamicEpistemicLogic.valid_announce_announce`: the reduction axioms.
* `DynamicEpistemicLogic.sat_translate`: the translation preserves truth.
* `DynamicEpistemicLogic.exists_announcementFree`: every formula without common knowledge is
  equivalent to one without announcements.
* `DynamicEpistemicLogic.sat_announce_common_of_induction`: a rule for common knowledge after an
  announcement, for which there is no reduction axiom.

## References

* J. Plaza, *Logics of public communications*, 1989
* H. van Ditmarsch, W. van der Hoek and B. Kooi, *Dynamic Epistemic Logic*, 2007, chapter 4
-/

@[expose] public section

universe u v w

namespace DynamicEpistemicLogic

open Formula

variable {World : Type u} {Agent : Type v} {Atom : Type w}

/-! ### The reduction axioms -/

section Axioms

variable (φ ψ χ : Formula Agent Atom)

/-- `[φ] p ↔ (φ → p)`: announcements do not change the facts. -/
theorem valid_announce_atom (p : Atom) :
    Valid.{u} (.iff (.announce φ (.atom p)) (.imp φ (.atom p))) :=
  fun _ M w => (sat_iff M w _ _).mpr Iff.rfl

/-- `[φ] ⊥ ↔ ¬φ`: a formula can be announced exactly when it is true. -/
theorem valid_announce_falsum : Valid.{u} (.iff (.announce φ .falsum) φ.neg) :=
  fun _ M w => (sat_iff M w _ _).mpr Iff.rfl

/-- `[φ] (ψ → χ) ↔ ([φ] ψ → [φ] χ)`. -/
theorem valid_announce_imp :
    Valid.{u} (.iff (.announce φ (.imp ψ χ)) (.imp (.announce φ ψ) (.announce φ χ))) :=
  fun _ M w => (sat_iff M w _ _).mpr
    ⟨fun h h' hw => h hw (h' hw), fun h hw h' => h (fun _ => h') hw⟩

/-- `[φ] ¬ψ ↔ (φ → ¬[φ] ψ)`: an announcement has exactly one outcome. -/
theorem valid_announce_neg :
    Valid.{u} (.iff (.announce φ ψ.neg) (.imp φ (.neg (.announce φ ψ)))) :=
  fun _ M w => (sat_iff M w _ _).mpr ⟨fun h hw h' => h hw (h' hw), fun h hw h' => h hw fun _ => h'⟩

/-- What an agent or a group knows after an announcement is what they know, before it, about its
effect. This holds for all operators except common knowledge. -/
theorem sat_announce_op {o : Operator Agent} (ho : ∀ G, o ≠ .common G)
    (M : Model World Agent Atom) (w : World) : Sat M w (.announce φ (.op o ψ)) ↔
      (Sat M w φ → ∀ v, (M.rel o).access w v → Sat M v (.announce φ ψ)) :=
  ⟨fun h hw v hv hφ => h hw ⟨v, hφ⟩ ((Model.rel_restrict ho).mpr hv),
    fun h hw v hv => h hw v ((Model.rel_restrict ho).mp hv) v.2⟩

/-- `[φ] K ψ ↔ (φ → K [φ] ψ)`, for the knowledge of an agent, for the knowledge of everyone in a
group and for distributed knowledge. -/
theorem valid_announce_op {o : Operator Agent} (ho : ∀ G, o ≠ .common G) :
    Valid.{u} (.iff (.announce φ (.op o ψ)) (.imp φ (.op o (.announce φ ψ)))) :=
  fun _ M w => (sat_iff M w _ _).mpr (sat_announce_op φ ψ ho M w)

/-- `[φ] [ψ] χ ↔ [φ ∧ [φ] ψ] χ`: two announcements in a row amount to a single one. -/
theorem valid_announce_announce :
    Valid.{u} (.iff (.announce φ (.announce ψ χ)) (.announce (φ.conj (.announce φ ψ)) χ)) := by
  refine fun _ M w => (sat_iff M w _ _).mpr ?_
  have hiff : ∀ v, Sat M v (φ.conj (.announce φ ψ)) ↔
      ∃ hv : Sat M v φ, Sat (M.restrict fun v => Sat M v φ) ⟨v, hv⟩ ψ := fun v =>
    (sat_conj ..).trans ⟨fun h => ⟨h.1, h.2 h.1⟩, fun ⟨h, h'⟩ => ⟨h, fun _ => h'⟩⟩
  let e := M.restrictRestrict (P := fun v => Sat M v φ)
    (Q := fun v => Sat M v (φ.conj (.announce φ ψ)))
    (R := fun v => Sat (M.restrict fun v => Sat M v φ) v ψ) hiff
  constructor
  · intro h hw
    obtain ⟨h₁, h₂⟩ := (hiff w).mp hw
    exact (sat_iff_of_iso e ⟨⟨w, h₁⟩, h₂⟩ χ).mpr (h h₁ h₂)
  · intro h h₁ h₂
    exact (sat_iff_of_iso e ⟨⟨w, h₁⟩, h₂⟩ χ).mp (h ((hiff w).mpr ⟨h₁, h₂⟩))

end Axioms

/-! ### The translation -/

/-- An equivalent of `[φ] ψ` in which the announcement has been moved inwards as far as possible. If
`ψ` has neither announcements nor common knowledge, the announcement of `φ` disappears. -/
def push (φ : Formula Agent Atom) : Formula Agent Atom → Formula Agent Atom
  | .atom p => .imp φ (.atom p)
  | .falsum => .neg φ
  | .imp ψ χ => .imp (push φ ψ) (push φ χ)
  | .op (.common G) ψ => .announce φ (.op (.common G) ψ)
  | .op (.know a) ψ => .imp φ (.op (.know a) (push φ ψ))
  | .op (.everyone G) ψ => .imp φ (.op (.everyone G) (push φ ψ))
  | .op (.dist G) ψ => .imp φ (.op (.dist G) (push φ ψ))
  | .announce ψ χ => .announce φ (.announce ψ χ)

/-- The translation of a formula into one without announcements, except before common knowledge. -/
def translate : Formula Agent Atom → Formula Agent Atom
  | .atom p => .atom p
  | .falsum => .falsum
  | .imp φ ψ => .imp (translate φ) (translate ψ)
  | .op o φ => .op o (translate φ)
  | .announce φ ψ => push (translate φ) (translate ψ)

namespace Formula

/-- The formula contains no announcements: it belongs to epistemic logic. -/
def AnnouncementFree : Formula Agent Atom → Prop
  | .atom _ => True
  | .falsum => True
  | .imp φ ψ => φ.AnnouncementFree ∧ ψ.AnnouncementFree
  | .op _ φ => φ.AnnouncementFree
  | .announce _ _ => False

/-- The formula contains no operator of common knowledge. -/
def CommonFree : Formula Agent Atom → Prop
  | .atom _ => True
  | .falsum => True
  | .imp φ ψ => φ.CommonFree ∧ ψ.CommonFree
  | .op (.common _) _ => False
  | .op _ φ => φ.CommonFree
  | .announce φ ψ => φ.CommonFree ∧ ψ.CommonFree

end Formula

/-- Moving an announcement inwards preserves truth. -/
theorem sat_push (M : Model World Agent Atom) (w : World) (φ ψ : Formula Agent Atom) :
    Sat M w (push φ ψ) ↔ Sat M w (.announce φ ψ) := by
  induction ψ generalizing w with
  | atom p => rfl
  | falsum => rfl
  | imp ψ χ ih₁ ih₂ =>
    exact (imp_congr (ih₁ w) (ih₂ w)).trans
      ((sat_iff ..).mp (valid_announce_imp φ ψ χ _ M w)).symm
  | op o ψ ih =>
    have hop : Sat M w (.imp φ (.op o (push φ ψ))) ↔
        (Sat M w φ → ∀ v, (M.rel o).access w v → Sat M v (.announce φ ψ)) :=
      imp_congr Iff.rfl (forall₂_congr fun v _ => ih v)
    cases o with
    | common G => rfl
    | know a => exact hop.trans (sat_announce_op φ ψ (by simp) M w).symm
    | everyone G => exact hop.trans (sat_announce_op φ ψ (by simp) M w).symm
    | dist G => exact hop.trans (sat_announce_op φ ψ (by simp) M w).symm
  | announce ψ χ => rfl

/-- **The translation preserves truth**, in every model. -/
theorem sat_translate (M : Model World Agent Atom) (w : World) (φ : Formula Agent Atom) :
    Sat M w (translate φ) ↔ Sat M w φ := by
  induction φ generalizing World with
  | atom p => rfl
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ M w) (ih₂ M w)
  | op o φ ih => exact forall₂_congr fun v _ => ih M v
  | announce φ ψ ih₁ ih₂ =>
    exact (sat_push M w _ _).trans <| (sat_announce_congr (ih₁ M) w _).trans <|
      forall_congr' fun _ => ih₂ _ _

/-- Pushing an announcement of `φ` through `ψ` gives a formula without announcements, if neither
formula has one and `ψ` has no common knowledge. -/
theorem announcementFree_push {φ ψ : Formula Agent Atom} (hφ : φ.AnnouncementFree)
    (hψ : ψ.AnnouncementFree) (hψ' : ψ.CommonFree) : (push φ ψ).AnnouncementFree := by
  induction ψ with
  | atom p => exact ⟨hφ, trivial⟩
  | falsum => exact ⟨hφ, trivial⟩
  | imp ψ χ ih₁ ih₂ => exact ⟨ih₁ hψ.1 hψ'.1, ih₂ hψ.2 hψ'.2⟩
  | op o ψ ih =>
    cases o with
    | common G => exact hψ'.elim
    | know a => exact ⟨hφ, ih hψ hψ'⟩
    | everyone G => exact ⟨hφ, ih hψ hψ'⟩
    | dist G => exact ⟨hφ, ih hψ hψ'⟩
  | announce ψ χ => exact hψ.elim

/-- Pushing an announcement of `φ` through `ψ` does not introduce common knowledge. -/
theorem commonFree_push {φ ψ : Formula Agent Atom} (hφ : φ.CommonFree) (hψ : ψ.CommonFree) :
    (push φ ψ).CommonFree := by
  induction ψ with
  | atom p => exact ⟨hφ, trivial⟩
  | falsum => exact ⟨hφ, trivial⟩
  | imp ψ χ ih₁ ih₂ => exact ⟨ih₁ hψ.1, ih₂ hψ.2⟩
  | op o ψ ih =>
    cases o with
    | common G => exact hψ.elim
    | know a => exact ⟨hφ, ih hψ⟩
    | everyone G => exact ⟨hφ, ih hψ⟩
    | dist G => exact ⟨hφ, ih hψ⟩
  | announce ψ χ => exact ⟨hφ, hψ⟩

/-- The translation of a formula without common knowledge has neither announcements nor common
knowledge. -/
theorem announcementFree_translate {φ : Formula Agent Atom} (h : φ.CommonFree) :
    (translate φ).AnnouncementFree ∧ (translate φ).CommonFree := by
  induction φ with
  | atom p => exact ⟨trivial, trivial⟩
  | falsum => exact ⟨trivial, trivial⟩
  | imp φ ψ ih₁ ih₂ =>
    exact ⟨⟨(ih₁ h.1).1, (ih₂ h.2).1⟩, (ih₁ h.1).2, (ih₂ h.2).2⟩
  | op o φ ih =>
    cases o with
    | common G => exact h.elim
    | know a => exact ih h
    | everyone G => exact ih h
    | dist G => exact ih h
  | announce φ ψ ih₁ ih₂ =>
    exact ⟨announcementFree_push (ih₁ h.1).1 (ih₂ h.2).1 (ih₂ h.2).2,
      commonFree_push (ih₁ h.1).2 (ih₂ h.2).2⟩

/-- **Public announcements add no expressive power** to epistemic logic with distributed knowledge.
Every formula without common knowledge is equivalent, in all models, to one that also has no
announcements. -/
theorem exists_announcementFree {φ : Formula Agent Atom} (h : φ.CommonFree) :
    ∃ ψ : Formula Agent Atom, ψ.AnnouncementFree ∧ ψ.CommonFree ∧
      ∀ (World : Type u) (M : Model World Agent Atom) (w : World), Sat M w ψ ↔ Sat M w φ :=
  ⟨translate φ, (announcementFree_translate h).1, (announcementFree_translate h).2,
    fun _ M w => sat_translate M w φ⟩

/-! ### Common knowledge after an announcement -/

/-- After the announcement of `φ`, common knowledge is about the worlds that can be reached through
worlds at which `φ` is true. -/
theorem sat_announce_common_iff {M : Model World Agent Atom} {w : World} {G : Finset Agent}
    {φ ψ : Formula Agent Atom} :
    Sat M w (.announce φ (.common G ψ)) ↔ (Sat M w φ → ∀ v, Relation.ReflTransGen
      (fun w v => (M.rel (.everyone G)).access w v ∧ Sat M v φ) w v → Sat M v (.announce φ ψ)) := by
  constructor
  · intro h hw v hv hφ
    have key : ∃ hv : Sat M v φ, ((M.restrict fun v => Sat M v φ).rel (.common G)).access
        ⟨w, hw⟩ ⟨v, hv⟩ := by
      clear hφ
      induction hv with
      | refl => exact ⟨hw, .refl⟩
      | tail _ hstep ih => exact ⟨hstep.2, let ⟨_, h⟩ := ih; h.tail hstep.1⟩
    exact h hw ⟨v, hφ⟩ key.2
  · intro h hw v hv
    exact h hw v (hv.lift Subtype.val fun _ y h => ⟨h, y.2⟩) v.2

/-- **Announcement and common knowledge.** Suppose that in the model `χ` implies `[φ] ψ`, and that
`χ ∧ φ` implies that everyone in `G` knows `χ`. Then `χ` implies `[φ] C ψ`. -/
theorem sat_announce_common_of_induction {M : Model World Agent Atom} {G : Finset Agent}
    {φ ψ χ : Formula Agent Atom} (h₁ : ∀ v, Sat M v (.imp χ (.announce φ ψ)))
    (h₂ : ∀ v, Sat M v (.imp (χ.conj φ) (.everyone G χ))) {w : World} (hw : Sat M w χ) :
    Sat M w (.announce φ (.common G ψ)) := by
  intro hφ
  refine sat_common_of_induction (P := fun v => Sat M v χ) (fun v hv => h₁ v hv v.2)
    (fun v u hv hvu => h₂ v ((sat_conj ..).mpr ⟨hv, v.2⟩) u hvu) hw

end DynamicEpistemicLogic
