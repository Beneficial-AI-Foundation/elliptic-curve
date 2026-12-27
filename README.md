# EllipticCurve

A Lean library of the elliptic-curve models used in cryptography (Curve25519, Ed25519 and the like), built on [Tau Ceti](https://github.com/TauCetiProject/TauCeti) and Mathlib.
It is what the Lean verification of [curve25519-dalek](https://github.com/Beneficial-AI-Foundation/curve25519-dalek-fork) uses for its curves.

The library is deliberately small: whatever Tau Ceti or Mathlib provide is used from there.
Montgomery points are Mathlib's points of Tau Ceti's monic Montgomery curves, with Mathlib's group law; twisted Edwards points are the affine solutions, with the group law transported from the Montgomery model.

## Contents

- **Montgomery models** `B v² = u³ + A u² + u` (`EllipticCurve/Montgomery`):
  - the points are those of Tau Ceti's monic model `y² = x³ + A B x² + B² x`, read in Montgomery coordinates `u = x / B`, `v = y / B²`;
  - quadratic twists, rescalings `(A, B c²) ≅ (A, B)`, and the 2-descent map `Q ↦ B u(Q)` modulo squares;
  - the point count of a model and its twist (`card_add_card_twist`);
  - x-only scalar multiplication `xMul` and the Montgomery ladder of RFC 7748 computing it (`ladder_eq_xMul`, `ladderBits_eq_xMul`), proved through Tau Ceti's ladder relation.
- **Twisted Edwards models** `a x² + y² = 1 + d x² y²` (`EllipticCurve/TwistedEdwards`):
  - the complete addition formula; for a complete model, its group, isomorphic to the group of its Montgomery model (`toMontgomeryEquiv`), with the addition formula as group law (`add_x`, `add_y`);
  - the 4-torsion in coordinates, and the 2-descent subgroup containing the even points;
  - projective, extended and completed coordinates with inversion-free formulas proved correct.

The coordinate formulas and the ladder are computable without field inversion, so that the kernel can evaluate them on test vectors (`EllipticCurveTest`, including RFC 7748 §5.2).
Encodings, protocols and implementation-specific representations belong to applications built on this library.

## Building

```sh
lake exe cache get                  # Mathlib's oleans
lake cache get --package=TauCeti    # Tau Ceti's oleans
lake build
```
