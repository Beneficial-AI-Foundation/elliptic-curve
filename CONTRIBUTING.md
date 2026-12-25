# Contributing to EllipticCurve

Guidelines for whoever works on this library (person or agent).
Read `README.md` first.

## Scope

The curve models used in cryptography and what their applications need: models, their groups and the maps between them, twists, point counts, x-only arithmetic and coordinate formulas.
General elliptic-curve theory belongs in Tau Ceti or Mathlib; use it from there rather than reproving it here.

## Constraints

* **Toolchain:** the Lean version is the one of the pinned Tau Ceti tag, and Mathlib comes through Tau Ceti.
  Pin Tau Ceti to a release tag (never an untagged commit), so that its oleans are in its cache; bump Lean only together with Tau Ceti.
* **Minimality:** keep the code small. Before adding a lemma, look for it in Tau Ceti and Mathlib.
* **Provenance:** when a proof follows another source, say so in the module docstring (project, file and commit, or reference, and what changed); Apache-2.0 material keeps its credit.

## Conventions

* **Module system.** Every file is `module` with `public section`; definitions are hidden by default.
  Only formulas that `decide` or other modules must evaluate are `@[expose]`.
* **Points.** A model's points are Mathlib points of a Weierstrass curve (Tau Ceti's monic Montgomery model), or, for twisted Edwards, coordinates with a group transported from the Montgomery model.
  Statements about the group take `[DecidableEq F]`, as Mathlib's point group does.
* **Imports.** `public import` only what public statements mention.
* **Computation.** `decide` must not meet a field inverse: state tested predicates without division.
* **Polynomial identities.** Identities modulo curve equations that `ring`/`grind` cannot find are proved by `linear_combination` with explicit certificates (computed, e.g., by reduction modulo the equations in a computer algebra system).
* **Style.** Mathlib style.

## Checks

```sh
lake build --wfail
lake lint
lake build --wfail EllipticCurveTest
```
