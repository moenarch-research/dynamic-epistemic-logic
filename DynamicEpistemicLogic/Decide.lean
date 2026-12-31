/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import DynamicEpistemicLogic.Formula
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card

/-!
# Deciding truth in finite models

If a model has finitely many worlds, and accessibility and the atoms are decidable, truth is
decidable for the whole language. The procedure computes the set of the worlds at which a formula is
true. An announcement shrinks the set of worlds that is considered, and common knowledge is computed
by iteration.

This decides truth in a given model. It does not decide validity.

## Main definitions

* `DynamicEpistemicLogic.check`: the worlds in `D` at which a formula is true in the model
  restricted to `D`.

## Main statements

* `DynamicEpistemicLogic.mem_check`: the procedure is correct.
* `DynamicEpistemicLogic.decidableSat`: the resulting instance.
-/

@[expose] public section

universe u v w

namespace DynamicEpistemicLogic

/-- Iterating a monotone function that shrinks a finite set, as often as the set has elements, leads
to a fixed point. -/
theorem iterate_card_fixed {α : Type*} [DecidableEq α] {f : Finset α → Finset α} (hf : Monotone f)
    {D : Finset α} (hD : f D ⊆ D) : f (f^[D.card] D) = f^[D.card] D := by
  have hsub : ∀ n, f (f^[n] D) ⊆ f^[n] D := fun n => by
    induction n with
    | zero => exact hD
    | succ n ih => rw [Function.iterate_succ_apply']; exact hf ih
  have hshrink : ∀ n, f (f^[n] D) = f^[n] D ∨ (f^[n] D).card + n ≤ D.card := fun n => by
    induction n with
    | zero => exact .inr le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      by_cases h : f (f^[n] D) = f^[n] D
      · exact .inl (congrArg f h)
      · have := Finset.card_lt_card ((hsub n).ssubset_of_ne h)
        exact .inr (by have := ih.resolve_left h; omega)
  refine (hshrink _).elim id fun h => ?_
  have hempty := Finset.card_eq_zero.mp (by omega : (f^[D.card] D).card = 0)
  exact Finset.Subset.antisymm (hsub _) (hempty ▸ Finset.empty_subset _)

variable {World : Type u} {Agent : Type v} {Atom : Type w} [DecidableEq World]

/-- The worlds in `D` from which every step of `r` inside `D` ends in `A`. -/
def boxIn (D : Finset World) (r : World → World → Prop) [DecidableRel r] (A : Finset World) :
    Finset World :=
  D.filter fun w => ∀ v ∈ D, r w v → v ∈ A

variable (M : Model World Agent Atom) [∀ a, DecidableRel (M.agent a).access]
variable [∀ w p, Decidable (M.val w p)]

/-- The worlds in `D` at which the formula is true in the model restricted to `D`. -/
def check (D : Finset World) : Formula Agent Atom → Finset World
  | .atom p => D.filter fun w => M.val w p
  | .falsum => ∅
  | .imp φ ψ =>
    let A := check D φ
    let B := check D ψ
    D.filter fun w => w ∈ A → w ∈ B
  | .op (.know a) φ => boxIn D (M.agent a).access (check D φ)
  | .op (.everyone G) φ => boxIn D (fun w v => ∃ a ∈ G, (M.agent a).access w v) (check D φ)
  | .op (.dist G) φ => boxIn D (fun w v => ∀ a ∈ G, (M.agent a).access w v) (check D φ)
  | .op (.common G) φ =>
    let A := check D φ
    (fun X => A ∩ boxIn D (fun w v => ∃ a ∈ G, (M.agent a).access w v) X)^[D.card] D
  | .announce φ ψ =>
    let A := check D φ
    let B := check A ψ
    D.filter fun w => w ∈ A → w ∈ B

/-- **`check` is correct.** -/
theorem mem_check (φ : Formula Agent Atom) (D : Finset World) (w : World) :
    w ∈ check M D φ ↔ ∃ h : w ∈ D, Sat (M.restrict (· ∈ D)) ⟨w, h⟩ φ := by
  induction φ generalizing D w with
  | atom p => simp [check, Model.restrict]
  | falsum => simp [check]
  | imp φ ψ ih₁ ih₂ =>
    simp only [check, Finset.mem_filter, ih₁, ih₂, sat_imp]
    exact ⟨fun ⟨hw, h⟩ => ⟨hw, fun h' => (h ⟨hw, h'⟩).2⟩,
      fun ⟨hw, h⟩ => ⟨hw, fun h' => ⟨hw, h h'.2⟩⟩⟩
  | op o φ ih =>
    cases o with
    | know a =>
      simp only [check, boxIn, Finset.mem_filter, ih]
      exact ⟨fun ⟨hw, h⟩ => ⟨hw, fun v hv => (h v v.2 hv).2⟩,
        fun ⟨hw, h⟩ => ⟨hw, fun v hv hwv => ⟨hv, h ⟨v, hv⟩ hwv⟩⟩⟩
    | everyone G =>
      simp only [check, boxIn, Finset.mem_filter, ih]
      exact ⟨fun ⟨hw, h⟩ => ⟨hw, fun v hv => (h v v.2 hv).2⟩,
        fun ⟨hw, h⟩ => ⟨hw, fun v hv hwv => ⟨hv, h ⟨v, hv⟩ hwv⟩⟩⟩
    | dist G =>
      simp only [check, boxIn, Finset.mem_filter, ih]
      exact ⟨fun ⟨hw, h⟩ => ⟨hw, fun v hv => (h v v.2 hv).2⟩,
        fun ⟨hw, h⟩ => ⟨hw, fun v hv hwv => ⟨hv, h ⟨v, hv⟩ hwv⟩⟩⟩
    | common G =>
      let r : World → World → Prop := fun w v => ∃ a ∈ G, (M.agent a).access w v
      let f : Finset World → Finset World := fun X => check M D φ ∩ boxIn D r X
      change w ∈ f^[D.card] D ↔ _
      have hA : ∀ v, v ∈ check M D φ ↔ ∃ h : v ∈ D, Sat (M.restrict (· ∈ D)) ⟨v, h⟩ φ := ih D
      have hf : ∀ X v, v ∈ f X ↔ v ∈ check M D φ ∧ ∀ u ∈ D, r v u → u ∈ X := fun X v => by
        simp only [f, boxIn, Finset.mem_inter, Finset.mem_filter]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ((hA v).mp h.1).1, h.2⟩⟩
      have hmono : Monotone f := fun X Y h v hv => by
        rw [hf] at hv ⊢
        exact ⟨hv.1, fun u hu hvu => h (hv.2 u hu hvu)⟩
      have hD : f D ⊆ D := fun v hv => ((hA v).mp ((hf D v).mp hv).1).1
      have hfix := iterate_card_fixed hmono hD
      constructor
      · intro hw
        have hstep : ∀ v ∈ f^[D.card] D, v ∈ check M D φ ∧ ∀ u ∈ D, r v u → u ∈ f^[D.card] D :=
          fun v hv => (hf _ v).mp (hfix.symm ▸ hv)
        refine ⟨((hA w).mp (hstep w hw).1).1, fun v hv => ?_⟩
        have hvX : v.1 ∈ f^[D.card] D := by
          induction hv with
          | refl => exact hw
          | @tail x y _ hxy ih => exact (hstep x.1 ih).2 y.1 y.2 hxy
        exact ((hA v.1).mp (hstep v.1 hvX).1).2
      · rintro ⟨hw, h⟩
        have : ∀ n, ∀ v : {v // v ∈ D}, ((M.restrict (· ∈ D)).rel (.common G)).access ⟨w, hw⟩ v →
            v.1 ∈ f^[n] D := fun n => by
          induction n with
          | zero => exact fun v _ => v.2
          | succ n ih =>
            intro v hv
            rw [Function.iterate_succ_apply', hf]
            exact ⟨(hA v.1).mpr ⟨v.2, h v hv⟩, fun u hu hvu => ih ⟨u, hu⟩ (hv.tail hvu)⟩
        exact this _ ⟨w, hw⟩ .refl
  | announce φ ψ ih₁ ih₂ =>
    simp only [check, Finset.mem_filter]
    let e := M.restrictRestrict (P := (· ∈ D)) (Q := (· ∈ check M D φ))
      (R := fun v => Sat (M.restrict (· ∈ D)) v φ) fun v => ih₁ D v
    constructor
    · rintro ⟨hw, h⟩
      refine ⟨hw, fun hφ => ?_⟩
      obtain ⟨hA, hψ⟩ := (ih₂ _ w).mp (h ((ih₁ D w).mpr ⟨hw, hφ⟩))
      exact (sat_iff_of_iso e ⟨⟨w, hw⟩, hφ⟩ ψ).mp hψ
    · rintro ⟨hw, h⟩
      refine ⟨hw, fun hA => (ih₂ _ w).mpr ⟨hA, ?_⟩⟩
      obtain ⟨_, hφ⟩ := (ih₁ D w).mp hA
      exact (sat_iff_of_iso e ⟨⟨w, hw⟩, hφ⟩ ψ).mpr (h hφ)

/-- Truth at a world of a finite model is decidable. -/
instance decidableSat [Fintype World] (w : World) (φ : Formula Agent Atom) :
    Decidable (Sat M w φ) :=
  decidable_of_iff (w ∈ check M Finset.univ φ) <| by
    let e : M.Iso (M.restrict (· ∈ Finset.univ)) :=
      ⟨⟨fun w => ⟨w, Finset.mem_univ w⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩, Iff.rfl, Iff.rfl⟩
    rw [mem_check]
    exact ⟨fun ⟨_, h⟩ => (sat_iff_of_iso e w φ).mp h,
      fun h => ⟨Finset.mem_univ w, (sat_iff_of_iso e w φ).mpr h⟩⟩

end DynamicEpistemicLogic
