# dynamic-epistemic-logic

[![CI](https://github.com/moenarch-research/dynamic-epistemic-logic/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/dynamic-epistemic-logic/actions/workflows/ci.yml)

Public announcements and action models for several agents, in Lean 4 on top of Mathlib and [modal-logic](https://github.com/moenarch-research/modal-logic), with the muddy children puzzle for any number of children.

**[Tour with examples](https://moenarch-research.github.io/dynamic-epistemic-logic/)** · [all definitions and theorems](https://moenarch-research.github.io/dynamic-epistemic-logic/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`DynamicEpistemicLogic.Model`](DynamicEpistemicLogic/Model.lean) | models with one relation for each agent; the relations of everyone’s, common and distributed knowledge; restriction, which keeps S5 but not seriality |
| [`DynamicEpistemicLogic.Formula`](DynamicEpistemicLogic/Formula.lean) | formulas with announcements, truth and validity; laws and induction for common knowledge |
| [`DynamicEpistemicLogic.Announcement`](DynamicEpistemicLogic/Announcement.lean) | the reduction axioms, and the translation that removes announcements from formulas without common knowledge; common knowledge after an announcement |
| [`DynamicEpistemicLogic.Success`](DynamicEpistemicLogic/Success.lean) | Moore sentences are not successful; positive formulas are preserved and successful; success on S5 models and on all models differ |
| [`DynamicEpistemicLogic.Bisimulation`](DynamicEpistemicLogic/Bisimulation.lean) | truth without distributed knowledge is invariant under bisimulation; distributed knowledge is not |
| [`DynamicEpistemicLogic.Decide`](DynamicEpistemicLogic/Decide.lean) | truth in a finite model is decidable |
| [`DynamicEpistemicLogic.MuddyChildren`](DynamicEpistemicLogic/MuddyChildren.lean) | the solution of the puzzle for `n` children, of whom `k` are muddy |
| [`DynamicEpistemicLogic.ActionModel`](DynamicEpistemicLogic/ActionModel.lean) | product update with action models; reduction for knowledge; public announcements and secrets as special cases |

Groups of agents are finite sets. Common knowledge is truth at all worlds that can be reached in any number of steps, including none. `announceAll L ψ` says that `ψ` is true after the announcements in the list `L`.

For example:

```lean
theorem muddy_children {k : ℕ} {s : Finset (Fin n)} (hs : s.card = k + 1) :
    ¬ Sat (muddyModel n) s (announceAll (rounds n k) .falsum) ∧
      (∀ r < k, Sat (muddyModel n) s (announceAll (rounds n r) (nobodyKnows n))) ∧
      ∀ i, (Sat (muddyModel n) s (announceAll (rounds n k) (know i (.atom i))) ↔ i ∈ s) ∧
        Sat (muddyModel n) s (announceAll (rounds n k) (neg (know i (neg (.atom i)))))
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "DynamicEpistemicLogic"
git = "https://github.com/moenarch-research/dynamic-epistemic-logic"
rev = "v0.2.0"
```

Then `import DynamicEpistemicLogic`, or a single module. Version 0.2.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

Missing are:

* a proof system. The reduction axioms are proved valid, but there is no completeness theorem;
* a proof that announcements add expressive power when common knowledge is present. The translation stops at common knowledge;
* action models as operators of the language, and their composition. `ActionModel` works on models only;
* belief revision, and changes of facts.

Knowledge can be about any accessibility relation. That it is an equivalence relation, as in S5, is a hypothesis where it is needed. `Successful` therefore means success on all models, which is more than the success on S5 models of van Ditmarsch and Kooi.

## Related work

* [paulaneeley/modal](https://github.com/paulaneeley/modal) and [ljt12138/Formalization-PAL](https://github.com/ljt12138/Formalization-PAL), both in Lean 3, treat public announcements over S5 without common knowledge. Both translate announcements away and prove completeness of S5; the first also has a complete proof system with announcements.
* [formal-papers-2017](https://github.com/google-deepmind/formal-papers-2017) and [formal-papers-2018](https://github.com/google-deepmind/formal-papers-2018) contain, in Lean 4, *Quantifying over Boolean announcements* (arXiv 1712.05310) and *Coalition and Group Announcement Logic* (arXiv 1810.02769). These logics speak about all announcements of a kind, and have proof systems with completeness theorems, which are missing here.
* [formal-papers](https://github.com/google-deepmind/formal-papers), the library behind these papers, has product updates with action models in `PaperLib.Logic.NeighborhoodModal.ActionModel`, and proves that they preserve bisimilarity.
* [chapmanbe/gamen-lean](https://github.com/chapmanbe/gamen-lean) has a program for product updates with action models, for use in clinical guidelines.

This library works with models only. What it adds to these is common and distributed knowledge, positive formulas, the reduction for action models, and the muddy children for any number of children.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

## References

* J. Plaza, *Logics of public communications*, 1989
* R. Fagin, J. Y. Halpern, Y. Moses and M. Y. Vardi, *Reasoning About Knowledge*, 1995
* A. Baltag, L. S. Moss and S. Solecki, *The logic of public announcements, common knowledge, and private suspicions*, 1998
* H. van Ditmarsch and B. Kooi, *The secret of my success*, Synthese 151, 2006
* H. van Ditmarsch, W. van der Hoek and B. Kooi, *Dynamic Epistemic Logic*, 2007
* F. Roelofsen, *Distributed knowledge*, Journal of Applied Non-Classical Logics 17, 2007

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
