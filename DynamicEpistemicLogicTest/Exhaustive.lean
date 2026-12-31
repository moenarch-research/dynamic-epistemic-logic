/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import DynamicEpistemicLogic

/-! Exhaustive checks with the decision procedure: the laws of announcements on all models with two
worlds, two agents and one atom. -/

namespace DynamicEpistemicLogicTest.Exhaustive

open DynamicEpistemicLogic Formula

/-- The model with two worlds, two agents and one atom that is given by the bits of a number below
1024. -/
def model (c : ℕ) : Model Bool Bool Unit where
  agent a := ⟨fun w v => c.testBit (4 * a.toNat + 2 * w.toNat + v.toNat) = true⟩
  val w _ := c.testBit (8 + w.toNat) = true

instance (c : ℕ) (a : Bool) : DecidableRel ((model c).agent a).access :=
  fun w v => inferInstanceAs (Decidable (c.testBit (4 * a.toNat + 2 * w.toNat + v.toNat) = true))

instance (c : ℕ) (w : Bool) (p : Unit) : Decidable ((model c).val w p) :=
  inferInstanceAs (Decidable (c.testBit (8 + w.toNat) = true))

/-- Truth at both worlds of all 1024 models. -/
def everywhere (φ : Formula Bool Unit) : Bool :=
  (List.range 1024).all fun c => decide (∀ w, Sat (model c) w φ)

/-- The atom. -/
abbrev p : Formula Bool Unit := .atom ()

/-- The operators for two agents. -/
def operators : List (Operator Bool) :=
  [.know false, .know true, .everyone {false, true}, .common {false, true}, .dist {false, true}]

/-- What is said to be true after an announcement: the atom, a Moore sentence, and that the atom is
known in one of the five senses. -/
def samples : List (Formula Bool Unit) := [p, moore true ()] ++ operators.map fun o => .op o p

/-- What is announced: the atom, a Moore sentence, and what one agent does not know. -/
def announced : List (Formula Bool Unit) := [p, moore true (), neg (know false p)]

#guard announced.all fun φ => samples.all fun ψ =>
  everywhere (.iff (.announce φ (neg ψ)) (.imp φ (neg (.announce φ ψ))))

#guard announced.all fun φ => operators.all fun o => o == .common {false, true} ||
  everywhere (.iff (.announce φ (.op o p)) (.imp φ (.op o (.announce φ p))))

#guard announced.all fun φ => samples.all fun ψ =>
  everywhere (.iff (translate (.announce φ ψ)) (.announce φ ψ))

#guard announced.all fun φ => announced.all fun ψ =>
  everywhere (.iff (.announce φ (.announce ψ (know true p)))
    (.announce (φ.conj (.announce φ ψ)) (know true p)))

/-! Formulas that are always true after they have been announced. The Moore sentence is not among
them; the atom and all kinds of knowledge of it are. -/

#guard samples.map (fun φ => everywhere (.announce φ φ)) =
  [true, false, true, true, true, true, true]

/-! Of the negations of knowledge, only "it is not common knowledge that `p`" stays true. Its
announcement keeps every world on a path to a world without `p`. -/

#guard operators.map (fun o => everywhere (.announce (neg (.op o p)) (neg (.op o p)))) =
  [false, false, false, true, false]

/-! Common knowledge: the fixed point, and that it is stronger than what everyone knows. -/

#guard everywhere (.iff (common {false, true} p)
  (conj p (everyone {false, true} (common {false, true} p))))
#guard everywhere (.imp (common {false, true} p) (everyone {false, true} p))
#guard !everywhere (.imp (everyone {false, true} p) (common {false, true} p))

/-! With two worlds, common knowledge is what is true and known by everyone. Neither of the two
levels alone is enough. -/

#guard everywhere (.iff (common {false, true} p)
  (conj (iterEveryone {false, true} 0 p) (iterEveryone {false, true} 1 p)))
#guard (List.range 4).all fun n =>
  everywhere (.imp (common {false, true} p) (iterEveryone {false, true} n p)) &&
    !everywhere (.imp (iterEveryone {false, true} n p) (common {false, true} p))
#guard !everywhere (.imp (dist {false, true} p) (know true p))

end DynamicEpistemicLogicTest.Exhaustive
