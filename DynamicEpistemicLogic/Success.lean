/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import DynamicEpistemicLogic.Announcement

/-!
# Successful announcements and Moore sentences

A formula is successful if it is true after every truthful announcement of it. Moore sentences, "`p`
is true and `a` does not know it", are not: announcing one makes it false. Positive formulas
have no negated knowledge. They stay true under every announcement, and so they are successful.

Truth here means truth in all models. Van Ditmarsch and Kooi consider S5 models only, and so more
formulas are successful in their sense. One is "`a` does not know `p`": it is successful on
reflexive models, but not on all models. Moore sentences are unsuccessful in both senses.

## Main definitions

* `DynamicEpistemicLogic.moore`, `DynamicEpistemicLogic.Successful`,
  `DynamicEpistemicLogic.Positive`.

## Main statements

* `DynamicEpistemicLogic.valid_announce_moore`: after its announcement, a Moore sentence is false.
* `DynamicEpistemicLogic.not_successful_moore`: Moore sentences are unsuccessful, and
  `DynamicEpistemicLogic.exists_isS5_not_sat_announce_moore`: an S5 model shows it.
* `DynamicEpistemicLogic.sat_announce_neg_know`, `DynamicEpistemicLogic.not_successful_neg_know`:
  the difference between S5 and all models.
* `DynamicEpistemicLogic.Positive.preserved`, `DynamicEpistemicLogic.Positive.successful`: positive
  formulas are preserved and successful.
* `DynamicEpistemicLogic.successful_iff_common`: a formula is successful exactly when its
  announcement always makes it common knowledge.

## References

* H. van Ditmarsch and B. Kooi, *The secret of my success*, Synthese 151, 2006
* H. van Ditmarsch, W. van der Hoek and B. Kooi, *Dynamic Epistemic Logic*, 2007, chapter 4
-/

@[expose] public section

universe u u' v w

namespace DynamicEpistemicLogic

open Formula

variable {World : Type u} {World' : Type u'} {Agent : Type v} {Atom : Type w}

/-- A formula is successful if it is true whenever it has been announced truthfully, in any model.
No condition is imposed on the relations of the agents. -/
def Successful (φ : Formula Agent Atom) : Prop := Valid.{u} (.announce φ φ)

/-- The Moore sentence "`p` is true and `a` does not know that". -/
def moore (a : Agent) (p : Atom) : Formula Agent Atom :=
  conj (.atom p) (neg (know a (.atom p)))

/-- After its announcement, a Moore sentence is false. Nothing is assumed about the relations. -/
theorem valid_announce_moore (a : Agent) (p : Atom) :
    Valid.{u} (.announce (moore a p) (neg (moore a p))) := by
  intro World M w _ h
  exact ((sat_conj ..).mp h).2 fun v _ => ((sat_conj ..).mp v.2).1

/-- A model with two worlds in which no agent knows whether the atoms are true. -/
def ignorance (Agent : Type v) (Atom : Type w) : Model Bool Agent Atom :=
  ⟨fun _ => ⟨fun _ _ => True⟩, fun w _ => w = true⟩

/-- In the model of ignorance the accessibility relations are equivalence relations. -/
theorem isS5_ignorance : (ignorance Agent Atom).IsS5 :=
  ⟨fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩

/-- In that model the Moore sentence is true where the atom is. -/
theorem sat_moore_ignorance (a : Agent) (p : Atom) :
    Sat (ignorance Agent Atom) true (moore a p) :=
  (sat_conj ..).mpr ⟨rfl, fun h => Bool.false_ne_true (h false trivial)⟩

/-- Moore sentences are unsuccessful on S5 models too. -/
theorem exists_isS5_not_sat_announce_moore (a : Agent) (p : Atom) :
    ∃ (M : Model Bool Agent Atom) (w : Bool), M.IsS5 ∧ Sat M w (moore a p) ∧
      ¬ Sat M w (.announce (moore a p) (moore a p)) :=
  ⟨ignorance Agent Atom, true, isS5_ignorance, sat_moore_ignorance a p, fun h =>
    valid_announce_moore a p _ _ _ (sat_moore_ignorance a p) (h (sat_moore_ignorance a p))⟩

/-- **Moore sentences are unsuccessful.** -/
theorem not_successful_moore (a : Agent) (p : Atom) : ¬ Successful.{0} (moore a p) := fun h =>
  valid_announce_moore a p _ _ _ (sat_moore_ignorance a p) (h _ _ _ (sat_moore_ignorance a p))

/-- If the relation of `a` is reflexive, as in S5 models, then "`a` does not know `p`" is true after
it has been announced. -/
theorem sat_announce_neg_know {M : Model World Agent Atom} {a : Agent}
    (hM : (M.agent a).Reflexive) (p : Atom) (w : World) :
    Sat M w (.announce (neg (know a (.atom p))) (neg (know a (.atom p)))) := by
  intro hw hK
  refine hw fun v hv => ?_
  by_contra hp
  exact hp (hK ⟨v, fun h => hp (h v (hM v))⟩ hv)

/-- Without reflexivity this fails: the alternative at which `p` is false may be a world at which
`a` sees nothing, and there `a` "knows" `p`. -/
theorem not_successful_neg_know (a : Agent) (p : Atom) :
    ¬ Successful.{0} (neg (know a (.atom p)) : Formula Agent Atom) := by
  intro h
  let M : Model Bool Agent Atom := ⟨fun _ => ⟨fun w v => w = true ∧ v = false⟩, fun _ _ => False⟩
  have hw : Sat M true (neg (know a (.atom p))) := fun hK => hK false ⟨rfl, rfl⟩
  refine h _ M true hw fun v hv => (v.2 fun u hu => ?_).elim
  exact Bool.false_ne_true (hv.2.symm.trans hu.1)

/-! ### Positive formulas -/

/-- Positive formulas: atoms and their negations, conjunctions, disjunctions, knowledge of any kind,
and announcements of negated positive formulas. -/
inductive Positive : Formula Agent Atom → Prop
  /-- Atoms. -/
  | atom (p : Atom) : Positive (.atom p)
  /-- Negated atoms. -/
  | negAtom (p : Atom) : Positive (neg (.atom p))
  /-- Conjunctions. -/
  | conj {φ ψ : Formula Agent Atom} : Positive φ → Positive ψ → Positive (conj φ ψ)
  /-- Disjunctions. -/
  | disj {φ ψ : Formula Agent Atom} : Positive φ → Positive ψ → Positive (disj φ ψ)
  /-- Knowledge of an agent, of everyone in a group, common or distributed knowledge. -/
  | op (o : Operator Agent) {φ : Formula Agent Atom} : Positive φ → Positive (.op o φ)
  /-- Announcements `[¬φ] ψ`. -/
  | announce {φ ψ : Formula Agent Atom} : Positive φ → Positive ψ → Positive (.announce (neg φ) ψ)

/-- A homomorphism of models preserves accessibility, and preserves and reflects the atoms. -/
structure IsHom (M : Model World Agent Atom) (N : Model World' Agent Atom) (f : World → World') :
    Prop where
  /-- Accessibility is preserved. -/
  access : ∀ {a w v}, (M.agent a).access w v → (N.agent a).access (f w) (f v)
  /-- The atoms are the same. -/
  val : ∀ {w p}, M.val w p ↔ N.val (f w) p

variable {M : Model World Agent Atom} {N : Model World' Agent Atom} {f : World → World'}

/-- A homomorphism preserves the relation of every operator, among them the one for common
knowledge. -/
theorem IsHom.rel (hf : IsHom M N f) (o : Operator Agent) {w v : World}
    (h : (M.rel o).access w v) : (N.rel o).access (f w) (f v) := by
  cases o with
  | know a => exact hf.access h
  | everyone G => exact let ⟨a, ha, h⟩ := h; ⟨a, ha, hf.access h⟩
  | dist G => exact fun a ha => hf.access (h a ha)
  | common G => exact h.lift f fun _ _ ⟨a, ha, h⟩ => ⟨a, ha, hf.access h⟩

/-- The inclusion of a restricted model is a homomorphism. -/
theorem isHom_val (P : World → Prop) : IsHom (M.restrict P) M Subtype.val :=
  ⟨fun h => h, Iff.rfl⟩

/-- Positive formulas are reflected by homomorphisms: what is true at the image is true at the
world. -/
theorem Positive.of_isHom {φ : Formula Agent Atom} (hφ : Positive φ) (hf : IsHom M N f) {w : World}
    (h : Sat N (f w) φ) : Sat M w φ := by
  induction hφ generalizing World World' with
  | atom p => exact hf.val.mpr h
  | negAtom p => exact fun hp => h (hf.val.mp hp)
  | conj _ _ ih₁ ih₂ =>
    rw [sat_conj] at h ⊢
    exact ⟨ih₁ hf h.1, ih₂ hf h.2⟩
  | disj _ _ ih₁ ih₂ =>
    rw [sat_disj] at h ⊢
    exact h.imp (ih₁ hf) (ih₂ hf)
  | op o _ ih => exact fun v hv => ih hf (h (f v) (hf.rel o hv))
  | @announce φ ψ _ _ ih₁ ih₂ =>
    intro hw
    have hn : ∀ v, Sat M v (neg φ) → Sat N (f v) (neg φ) := fun v hv h => hv (ih₁ hf h)
    let g : {v // Sat M v (neg φ)} → {v // Sat N v (neg φ)} := fun v => ⟨f v.1, hn v.1 v.2⟩
    have hg : IsHom (M.restrict fun v => Sat M v (neg φ)) (N.restrict fun v => Sat N v (neg φ)) g :=
      ⟨hf.access, hf.val⟩
    exact ih₂ hg (h (hn w hw))

/-- **Positive formulas are preserved**: once true, they stay true whatever is announced. -/
theorem Positive.preserved {φ : Formula Agent Atom} (hφ : Positive φ) (ψ : Formula Agent Atom) :
    Valid.{u} (.imp φ (.announce ψ φ)) :=
  fun _ _ _ h _ => hφ.of_isHom (isHom_val _) h

/-- **Positive formulas are successful.** -/
theorem Positive.successful {φ : Formula Agent Atom} (hφ : Positive φ) : Successful.{u} φ :=
  fun _ M w h => hφ.preserved φ _ M w h h

/-- A formula is successful if and only if its announcement always makes it common knowledge. -/
theorem successful_iff_common {φ : Formula Agent Atom} (G : Finset Agent) :
    Successful.{u} φ ↔ Valid.{u} (.announce φ (.common G φ)) :=
  ⟨fun h _ M _ _ v _ => h _ M v.1 v.2, fun h _ M w hw => h _ M w hw _ .refl⟩

end DynamicEpistemicLogic
