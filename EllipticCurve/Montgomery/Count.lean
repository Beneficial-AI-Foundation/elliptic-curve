/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BAIF
-/
module
public import EllipticCurve.Montgomery.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.AlgebraicGeometry.EllipticCurve.CharacterSum

/-! # Montgomery models: counting points

Over a finite field `F`, a nonsingular Montgomery model `M` and its quadratic twist `M.twist c`
by a non-square `c` have `2 |F| + 2` points in total (`card_add_card_twist`). The monic model of
`M.twist c` is Tau Ceti's quadratic twist of that of `M` by `c`, so the two Frobenius traces
`|F| + 1 - #M` are opposite (`WeierstrassCurve.frobeniusTrace_quadraticTwistOf_of_not_isSquare`). -/

public section

universe u

namespace MontgomeryModel

open WeierstrassCurve TauCeti.Montgomery

variable {F : Type u} [Field F]

/-- **The point count of a model and its twist**: over a finite field, a nonsingular model and
its quadratic twist by a non-square `c` have `2 |F| + 2` points in total. -/
theorem card_add_card_twist [Finite F] (M : MontgomeryModel F) [M.IsNonsingular] {c : F}
    (hc : ¬ IsSquare c) :
    Nat.card M.Point + Nat.card (M.twist c).Point = 2 * Nat.card F + 2 := by
  have := M.isNonsingular_twist (c := c) fun h => hc (h ▸ .zero)
  have h4 : (4 : F) ≠ 0 := by
    simpa [show (4 : F) = 2 ^ 2 by norm_num] using IsNonsingular.two_ne_zero (M := M)
  have hn : (0 : F) ^ 2 - 4 * (-c / 4) = c := by field_simp; ring
  have htwist :
      (model M.A M.B).quadraticTwistOf 0 (-c / 4) = model (M.twist c).A (M.twist c).B := by
    ext <;> simp <;> field_simp
  have h := (model M.A M.B).frobeniusTrace_quadraticTwistOf_of_not_isSquare (hn ▸ hc)
  rw [htwist, frobeniusTrace_eq_card_point, frobeniusTrace_eq_card_point] at h
  change Nat.card (model M.A M.B).toAffine.Point +
    Nat.card (model (M.twist c).A (M.twist c).B).toAffine.Point = _
  omega

end MontgomeryModel
