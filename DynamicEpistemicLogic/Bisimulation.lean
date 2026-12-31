/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import DynamicEpistemicLogic.Announcement

/-!
# Bisimulation

Truth is invariant under bisimulations for formulas without distributed knowledge, announcements and
common knowledge included. For distributed knowledge this fails.

## Main statements

* `DynamicEpistemicLogic.Bisimulation.sat_iff`: invariance.
* `DynamicEpistemicLogic.exists_bisimulation_not_dist`: distributed knowledge is not invariant.

## References

* H. van Ditmarsch, W. van der Hoek and B. Kooi, *Dynamic Epistemic Logic*, 2007
* F. Roelofsen, *Distributed knowledge*, Journal of Applied Non-Classical Logics 17, 2007
-/

@[expose] public section

universe u u' v w

namespace DynamicEpistemicLogic

variable {World : Type u} {World' : Type u'} {Agent : Type v} {Atom : Type w}

/-- `Z` is a bisimulation between the models `M` and `N`. -/
structure Bisimulation (M : Model World Agent Atom) (N : Model World' Agent Atom)
    (Z : World → World' → Prop) : Prop where
  /-- Related worlds satisfy the same atoms. -/
  atom : ∀ {w w'}, Z w w' → ∀ p, M.val w p ↔ N.val w' p
  /-- Every step of an agent in `M` is matched in `N`. -/
  forth : ∀ {a w w' v}, Z w w' → (M.agent a).access w v → ∃ v', (N.agent a).access w' v' ∧ Z v v'
  /-- Every step of an agent in `N` is matched in `M`. -/
  back : ∀ {a w w' v'}, Z w w' → (N.agent a).access w' v' → ∃ v, (M.agent a).access w v ∧ Z v v'

/-- The formula contains no operator of distributed knowledge. -/
def Formula.DistFree : Formula Agent Atom → Prop
  | .atom _ => True
  | .falsum => True
  | .imp φ ψ => φ.DistFree ∧ ψ.DistFree
  | .op (.dist _) _ => False
  | .op _ φ => φ.DistFree
  | .announce φ ψ => φ.DistFree ∧ ψ.DistFree

variable {M : Model World Agent Atom} {N : Model World' Agent Atom} {Z : World → World' → Prop}

/-- The converse of a bisimulation is a bisimulation. -/
theorem Bisimulation.symm (hZ : Bisimulation M N Z) : Bisimulation N M fun w' w => Z w w' where
  atom h p := (hZ.atom h p).symm
  forth h hv := hZ.back h hv
  back h hv := hZ.forth h hv

/-- Steps along the relation of an operator are matched, except for distributed knowledge. -/
theorem Bisimulation.forth_rel (hZ : Bisimulation M N Z) {o : Operator Agent}
    (ho : ∀ G, o ≠ .dist G) {w v : World} {w' : World'} (h : Z w w') (hv : (M.rel o).access w v) :
    ∃ v', (N.rel o).access w' v' ∧ Z v v' := by
  cases o with
  | dist G => exact (ho G rfl).elim
  | know a => exact hZ.forth h hv
  | everyone G =>
    obtain ⟨a, ha, hv⟩ := hv
    obtain ⟨v', hv', hZv⟩ := hZ.forth h hv
    exact ⟨v', ⟨a, ha, hv'⟩, hZv⟩
  | common G =>
    induction hv with
    | refl => exact ⟨w', .refl, h⟩
    | tail _ hstep ih =>
      obtain ⟨u', hu', hZu⟩ := ih
      obtain ⟨a, ha, hstep⟩ := hstep
      obtain ⟨v', hv', hZv⟩ := hZ.forth hZu hstep
      exact ⟨v', hu'.tail ⟨a, ha, hv'⟩, hZv⟩

/-- A bisimulation restricts to the worlds at which corresponding properties hold. -/
theorem Bisimulation.restrict (hZ : Bisimulation M N Z) {P : World → Prop} {Q : World' → Prop}
    (h : ∀ w w', Z w w' → (P w ↔ Q w')) :
    Bisimulation (M.restrict P) (N.restrict Q) fun w w' => Z w.1 w'.1 where
  atom h p := hZ.atom h p
  forth {_ _ _ v} hw hv :=
    let ⟨v', hv', hZv⟩ := hZ.forth hw hv
    ⟨⟨v', (h _ _ hZv).mp v.2⟩, hv', hZv⟩
  back {_ _ _ v'} hw hv :=
    let ⟨v, hv, hZv⟩ := hZ.back hw hv
    ⟨⟨v, (h _ _ hZv).mpr v'.2⟩, hv, hZv⟩

/-- **Invariance under bisimulation**, for formulas without distributed knowledge. -/
theorem Bisimulation.sat_iff (hZ : Bisimulation M N Z) {w : World} {w' : World'} (h : Z w w')
    {φ : Formula Agent Atom} (hφ : φ.DistFree) : Sat M w φ ↔ Sat N w' φ := by
  induction φ generalizing World World' with
  | atom p => exact hZ.atom h p
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ hZ h hφ.1) (ih₂ hZ h hφ.2)
  | op o φ ih =>
    have ho : ∀ G, o ≠ .dist G := by
      rintro G rfl
      exact hφ
    have hφ' : φ.DistFree := by
      cases o with
      | dist G => exact hφ.elim
      | _ => exact hφ
    constructor
    · intro hw v' hv'
      obtain ⟨v, hv, hZv⟩ := hZ.symm.forth_rel ho h hv'
      exact (ih hZ hZv hφ').mp (hw v hv)
    · intro hw v hv
      obtain ⟨v', hv', hZv⟩ := hZ.forth_rel ho h hv
      exact (ih hZ hZv hφ').mpr (hw v' hv')
  | announce φ ψ ih₁ ih₂ =>
    have hr := hZ.restrict (P := fun v => Sat M v φ) (Q := fun v => Sat N v φ)
      fun _ _ hv => ih₁ hZ hv hφ.1
    exact ⟨fun hw h' =>
        (ih₂ (w := ⟨w, (ih₁ hZ h hφ.1).mpr h'⟩) (w' := ⟨w', h'⟩) hr h hφ.2).mp (hw _),
      fun hw h' => (ih₂ (w := ⟨w, h'⟩) (w' := ⟨w', (ih₁ hZ h hφ.1).mp h'⟩) hr h hφ.2).mpr (hw _)⟩

/-- **Distributed knowledge is not invariant under bisimulation.** In the first model, both agents
can reach the world itself and one other world; in the second model the two agents reach different
copies of the other world. -/
theorem exists_bisimulation_not_dist :
    ∃ (M : Model Bool Bool Unit) (N : Model (Bool × Bool) Bool Unit)
      (Z : Bool → Bool × Bool → Prop) (w : Bool) (w' : Bool × Bool), M.IsS5 ∧ N.IsS5 ∧
      Bisimulation M N Z ∧ Z w w' ∧ ¬ Sat M w (.dist {false, true} (.atom ())) ∧
        Sat N w' (.dist {false, true} (.atom ())) := by
  -- In `N`, one agent sees the worlds that differ in the first coordinate, the other those that
  -- differ in the second. The atom is true where the coordinates agree.
  refine ⟨⟨fun _ => ⟨fun _ _ => True⟩, fun w _ => w = true⟩,
    ⟨fun a => ⟨fun w v => if a then w.1 = v.1 else w.2 = v.2⟩, fun w _ => w.1 = w.2⟩,
    fun w w' => w = decide (w'.1 = w'.2), true, (true, true),
    ⟨fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩,
    ⟨fun a w => ?_, fun a w v h => ?_, fun a w v u h h' => ?_⟩, ⟨?_, ?_, ?_⟩, rfl, ?_, ?_⟩
  · cases a <;> rfl
  · cases a <;> exact Eq.symm h
  · cases a <;> exact Eq.trans h h'
  · rintro _ w' rfl _
    simp
  · rintro (_ | _) _ ⟨x, y⟩ v rfl -
    · exact ⟨(xor (!v) y, y), by simp, by cases v <;> cases y <;> rfl⟩
    · exact ⟨(x, xor (!v) x), by simp, by cases v <;> cases x <;> rfl⟩
  · exact fun _ _ => ⟨_, trivial, rfl⟩
  · exact fun h => Bool.false_ne_true (h false fun _ _ => trivial)
  · rintro ⟨x, y⟩ hv
    have h₁ := hv false (by simp)
    have h₂ := hv true (by simp)
    exact Eq.trans (Eq.symm h₂) h₁

end DynamicEpistemicLogic
