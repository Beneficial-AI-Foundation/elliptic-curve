module
public import EllipticCurve.Montgomery.Basic
public import EllipticCurve.Montgomery.Count
public import EllipticCurve.Montgomery.Ladder
public import EllipticCurve.Montgomery.XOnly
public import EllipticCurve.TwistedEdwards.Basic
public import EllipticCurve.TwistedEdwards.Coords.Defs
public import EllipticCurve.TwistedEdwards.Coords.Lemmas
public import EllipticCurve.TwistedEdwards.Even
public import EllipticCurve.TwistedEdwards.Formulas.Defs
public import EllipticCurve.TwistedEdwards.Formulas.Lemmas
public import EllipticCurve.TwistedEdwards.Group

/-! # EllipticCurve: the curve models used in elliptic-curve cryptography

Montgomery and twisted Edwards models over a field, on top of Tau Ceti's Montgomery curves and
Mathlib's Weierstrass group law.

* `EllipticCurve.Montgomery.*`: the Montgomery model `B v² = u³ + A u² + u`, whose points are
  those of Tau Ceti's monic model `y² = x³ + A B x² + B² x` (`u = x / B`, `v = y / B²`), with
  quadratic twists, rescalings and the 2-descent map (`Basic`), the point count of a model and
  its twist (`Count`), x-only scalar multiplication (`XOnly`) and the RFC 7748 Montgomery ladder
  computing it (`Ladder`).
* `EllipticCurve.TwistedEdwards.*`: the twisted Edwards model `a x² + y² = 1 + d x² y²` and its
  complete addition formula (`Basic`); for a complete model, its group, isomorphic to the group
  of its Montgomery model, with the addition formula as group law (`Group`); its even points and
  4-torsion (`Even`); and the projective, extended and completed coordinate systems (`Coords`)
  with inversion-free formulas (`Formulas`). -/
