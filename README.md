# Reid's roundabout theorem on time scales, in Lean 4

This repository contains a Lean 4 / Mathlib formalization of **Reid's roundabout theorem** for
symplectic dynamic systems on time scales. Bohner and Peterson state it as Theorem 7.43 of
*Dynamic Equations on Time Scales* (Birkhäuser, 2001), without proof. It builds on the core
library [TimeScales](https://github.com/timescales-lean/TimeScales), which formalizes
Chapters 1–8 of that book.

Bohner and Peterson take "dense" to mean left-dense **and** right-dense (Definition 1.1). With that
reading, the implication (ii) ⇒ (i) in Theorem 7.43 is false. Hilscher's original statement reads
"dense" as left-dense **or** right-dense, and his statement is correct. This repository keeps the
book's definitions. It proves a corrected theorem and gives a counterexample on
`T = [0, 1] ∪ {2}`. See [`paper/reid-roundabout-note.pdf`](paper/reid-roundabout-note.pdf) and
[`NOTES.md`](NOTES.md).

## Main results

All declarations are in the namespace `TimeScale.Symplectic`, except Theorem 6.47, which is in
`TimeScale.Inequalities`.

| Result | Lean declaration | File |
|---|---|---|
| Definitions 7.41–7.42 | `IsAdmissibleSymp`, `sympFunctional`, `IsPosDefSymp`, `IsDenseNormal` | `Roundabout.lean` |
| (iii) ⇔ (iv) | `reid_iii_iff_iv` | `Roundabout.lean` |
| (iii) ⇒ (i), (iv) ⇒ (i) | `isPosDefSymp_of_conjoinedBasis`, `isPosDefSymp_of_isRiccatiSolOn` | `RoundaboutPicone.lean` |
| (i) ⇒ (ii), Legendre condition | `isDisconjugate_of_isPosDefSymp_of_normal`, `posSemidef_B_of_isPosDefSymp` | `RoundaboutDisconj.lean`, `RoundaboutLegendre.lean` |
| (i) ⇔ (iii), no normality | `reid_i_iff_iii` | `RoundaboutPerturb.lean` |
| (ii) ⇒ (i), Jacobi condition | `isPosDefSymp_of_isDisconjugate` | `RoundaboutJacobi.lean` |
| (i) ⇔ (ii) under normality | `reid_i_iff_ii` | `RoundaboutJacobi.lean` |
| Theorem 6.47 (Hamiltonian disconjugacy) | `TimeScale.Inequalities.HamHyp.isDisconjugate` | `HamiltonianDisconj.lean` |

There are no `sorry`s, and the only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## Building

```bash
lake exe cache get    # Mathlib cache
lake build
lake env lean scripts/audit_axioms.lean
```

This requires Lean `v4.36.0`, as pinned in `lean-toolchain`, and the TimeScales revision pinned in
`lakefile.toml`.

## Paper

The `paper/` folder holds a short amsart note, with its LaTeX source and PDF. It states the
counterexample and the corrected theorem, and sketches the proofs.

## License

The code is released under the Apache 2.0 license (see `LICENSE`).
