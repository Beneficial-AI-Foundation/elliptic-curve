/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BAIF
-/
module
public import EllipticCurve.TwistedEdwards.Coords.Defs
import all EllipticCurve.TwistedEdwards.Coords.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Twisted Edwards models: coordinate systems, lemmas

The characterising statements about the coordinate systems of
`EllipticCurve.TwistedEdwards.Coords.Defs`, for any model:

* each coordinate in terms of the represented point (`X_eq_toPoint_x_mul_Z`, …, the form the
  formula proofs use);
* the identities and negations (`onCurve_identity`, `onCurve_neg`; on a complete model, where
  `E.Point` is a group, `toPoint_identity` and `toPoint_neg`);
* the conversions between the systems and from affine points (`onCurve_toProjective`,
  `toPoint_toProjective`, …): every conversion preserves `OnCurve` and represents the same point,
  and `Point.toExtended`, `Point.toProjective`, `Point.toCompleted` are sections of `toPoint`.

Ported from curve25519-dalek's Lean verification
(`Curve25519/Models/TwistedEdwards/Coords/Lemmas.lean`, commit `d2e92e7`), without the Niels
coordinate systems, with the coordinate lemmas for any model, and with the lemmas for the
operations added in `EllipticCurve.TwistedEdwards.Coords.Defs`. -/

public section

universe u

namespace TwistedEdwardsModel

variable {F : Type u} [Field F] {E : TwistedEdwardsModel F}

/-! ### Extended coordinates -/

namespace Extended

variable {P : E.Extended}

/-- `X = x Z` for the represented point `(x, y)`. -/
theorem X_eq_toPoint_x_mul_Z (h : P.OnCurve) : P.X = P.toPoint.x * P.Z := by
  rw [toPoint_x h, div_mul_cancel₀ _ h.1]

/-- `Y = y Z` for the represented point `(x, y)`. -/
theorem Y_eq_toPoint_y_mul_Z (h : P.OnCurve) : P.Y = P.toPoint.y * P.Z := by
  rw [toPoint_y h, div_mul_cancel₀ _ h.1]

/-- `T = x y Z` for the represented point `(x, y)`. -/
theorem T_eq_toPoint_x_mul_y_mul_Z (h : P.OnCurve) :
    P.T = P.toPoint.x * P.toPoint.y * P.Z := by
  have key := h.2.1
  rw [X_eq_toPoint_x_mul_Z h, Y_eq_toPoint_y_mul_Z h] at key
  exact mul_left_cancel₀ h.1 (by linear_combination -key)

/-- The identity `(0 : 1 : 1 : 0)` is on the curve. -/
theorem onCurve_identity : (identity : E.Extended).OnCurve :=
  ⟨one_ne_zero, by simp [identity], by simpa [identity] using E.equation_zero_one⟩

/-- The identity `(0 : 1 : 1 : 0)` represents `0`. -/
theorem toPoint_identity [E.IsComplete] [DecidableEq F] :
    (identity : E.Extended).toPoint = 0 :=
  Point.ext (by rw [toPoint_x onCurve_identity, zero_x]; simp [identity])
    (by rw [toPoint_y onCurve_identity, zero_y]; simp [identity])

/-- Negation preserves `OnCurve`. -/
theorem onCurve_neg (h : P.OnCurve) : P.neg.OnCurve :=
  ⟨h.1, by simp only [neg]; linear_combination -h.2.1,
    by simpa only [neg, neg_div] using equation_neg h.2.2⟩

/-- Negation in coordinates is negation of the represented point. -/
theorem toPoint_neg [E.IsComplete] [DecidableEq F] (h : P.OnCurve) :
    P.neg.toPoint = -P.toPoint :=
  Point.ext (by rw [toPoint_x (onCurve_neg h), neg_x, toPoint_x h]; exact neg_div _ _)
    (by rw [toPoint_y (onCurve_neg h), neg_y, toPoint_y h]; rfl)

/-- Forgetting `T` preserves `OnCurve`. -/
theorem onCurve_toProjective (h : P.OnCurve) : P.toProjective.OnCurve :=
  ⟨h.1, h.2.2⟩

/-- Forgetting `T` represents the same point. -/
theorem toPoint_toProjective (h : P.OnCurve) : P.toProjective.toPoint = P.toPoint :=
  Point.ext (by rw [Projective.toPoint_x (onCurve_toProjective h), toPoint_x h]; rfl)
    (by rw [Projective.toPoint_y (onCurve_toProjective h), toPoint_y h]; rfl)

/-- `((X : Z), (Y : Z))` is on the curve when `(X : Y : Z : T)` is. -/
theorem onCurve_toCompleted (h : P.OnCurve) : P.toCompleted.OnCurve :=
  ⟨h.1, h.1, h.2.2⟩

/-- `((X : Z), (Y : Z))` represents the same point as `(X : Y : Z : T)`. -/
theorem toPoint_toCompleted (h : P.OnCurve) : P.toCompleted.toPoint = P.toPoint :=
  Point.ext (by rw [Completed.toPoint_x (onCurve_toCompleted h), toPoint_x h]; rfl)
    (by rw [Completed.toPoint_y (onCurve_toCompleted h), toPoint_y h]; rfl)

end Extended

/-! ### Projective coordinates -/

namespace Projective

variable {P : E.Projective}

/-- `X = x Z` for the represented point `(x, y)`. -/
theorem X_eq_toPoint_x_mul_Z (h : P.OnCurve) : P.X = P.toPoint.x * P.Z := by
  rw [toPoint_x h, div_mul_cancel₀ _ h.1]

/-- `Y = y Z` for the represented point `(x, y)`. -/
theorem Y_eq_toPoint_y_mul_Z (h : P.OnCurve) : P.Y = P.toPoint.y * P.Z := by
  rw [toPoint_y h, div_mul_cancel₀ _ h.1]

/-- The identity `(0 : 1 : 1)` is on the curve. -/
theorem onCurve_identity : (identity : E.Projective).OnCurve :=
  ⟨one_ne_zero, by simpa [identity] using E.equation_zero_one⟩

/-- The identity `(0 : 1 : 1)` represents `0`. -/
theorem toPoint_identity [E.IsComplete] [DecidableEq F] :
    (identity : E.Projective).toPoint = 0 :=
  Point.ext (by rw [toPoint_x onCurve_identity, zero_x]; simp [identity])
    (by rw [toPoint_y onCurve_identity, zero_y]; simp [identity])

/-- Negation preserves `OnCurve`. -/
theorem onCurve_neg (h : P.OnCurve) : P.neg.OnCurve :=
  ⟨h.1, by simpa only [neg, neg_div] using equation_neg h.2⟩

/-- Negation in coordinates is negation of the represented point. -/
theorem toPoint_neg [E.IsComplete] [DecidableEq F] (h : P.OnCurve) :
    P.neg.toPoint = -P.toPoint :=
  Point.ext (by rw [toPoint_x (onCurve_neg h), neg_x, toPoint_x h]; exact neg_div _ _)
    (by rw [toPoint_y (onCurve_neg h), neg_y, toPoint_y h]; rfl)

private theorem div_eq (h : P.OnCurve) :
    P.X * P.Z / P.Z ^ 2 = P.X / P.Z ∧ P.Y * P.Z / P.Z ^ 2 = P.Y / P.Z := by
  simp only [sq, mul_div_mul_right _ _ h.1, and_self]

/-- `(X Z : Y Z : Z² : X Y)` is on the curve when `(X : Y : Z)` is. -/
theorem onCurve_toExtended (h : P.OnCurve) : P.toExtended.OnCurve :=
  ⟨pow_ne_zero 2 h.1, by simp only [toExtended]; ring,
    by simpa only [toExtended, (div_eq h).1, (div_eq h).2] using h.2⟩

/-- `(X Z : Y Z : Z² : X Y)` represents the same point as `(X : Y : Z)`. -/
theorem toPoint_toExtended (h : P.OnCurve) : P.toExtended.toPoint = P.toPoint :=
  Point.ext (by rw [Extended.toPoint_x (onCurve_toExtended h), toPoint_x h]; exact (div_eq h).1)
    (by rw [Extended.toPoint_y (onCurve_toExtended h), toPoint_y h]; exact (div_eq h).2)

/-- `((X : Z), (Y : Z))` is on the curve when `(X : Y : Z)` is. -/
theorem onCurve_toCompleted (h : P.OnCurve) : P.toCompleted.OnCurve :=
  ⟨h.1, h.1, h.2⟩

/-- `((X : Z), (Y : Z))` represents the same point as `(X : Y : Z)`. -/
theorem toPoint_toCompleted (h : P.OnCurve) : P.toCompleted.toPoint = P.toPoint :=
  Point.ext (by rw [Completed.toPoint_x (onCurve_toCompleted h), toPoint_x h]; rfl)
    (by rw [Completed.toPoint_y (onCurve_toCompleted h), toPoint_y h]; rfl)

end Projective

/-! ### Completed coordinates -/

namespace Completed

variable {P : E.Completed}

/-- `X = x Z` for the represented point `(x, y)`. -/
theorem X_eq_toPoint_x_mul_Z (h : P.OnCurve) : P.X = P.toPoint.x * P.Z := by
  rw [toPoint_x h, div_mul_cancel₀ _ h.1]

/-- The identity `((0 : 1), (1 : 1))` is on the curve. -/
theorem onCurve_identity : (identity : E.Completed).OnCurve :=
  ⟨one_ne_zero, one_ne_zero, by simpa [identity] using E.equation_zero_one⟩

/-- The identity `((0 : 1), (1 : 1))` represents `0`. -/
theorem toPoint_identity [E.IsComplete] [DecidableEq F] :
    (identity : E.Completed).toPoint = 0 :=
  Point.ext (by rw [toPoint_x onCurve_identity, zero_x]; simp [identity])
    (by rw [toPoint_y onCurve_identity, zero_y]; simp [identity])

/-- Negation preserves `OnCurve`. -/
theorem onCurve_neg (h : P.OnCurve) : P.neg.OnCurve :=
  ⟨h.1, h.2.1, by simpa only [neg, neg_div] using equation_neg h.2.2⟩

/-- Negation in coordinates is negation of the represented point. -/
theorem toPoint_neg [E.IsComplete] [DecidableEq F] (h : P.OnCurve) :
    P.neg.toPoint = -P.toPoint :=
  Point.ext (by rw [toPoint_x (onCurve_neg h), neg_x, toPoint_x h]; exact neg_div _ _)
    (by rw [toPoint_y (onCurve_neg h), neg_y, toPoint_y h]; rfl)

private theorem div_eq (h : P.OnCurve) :
    P.X * P.T / (P.Z * P.T) = P.X / P.Z ∧ P.Y * P.Z / (P.Z * P.T) = P.Y / P.T :=
  ⟨mul_div_mul_right _ _ h.2.1, by rw [mul_comm P.Y, mul_div_mul_left _ _ h.1]⟩

/-- `(X T : Y Z : Z T : X Y)` is on the curve when `((X : Z), (Y : T))` is. -/
theorem onCurve_toExtended (h : P.OnCurve) : P.toExtended.OnCurve :=
  ⟨mul_ne_zero h.1 h.2.1, by simp only [toExtended]; ring,
    by simpa only [toExtended, (div_eq h).1, (div_eq h).2] using h.2.2⟩

/-- `(X T : Y Z : Z T : X Y)` represents the same point as `((X : Z), (Y : T))`. -/
theorem toPoint_toExtended (h : P.OnCurve) : P.toExtended.toPoint = P.toPoint :=
  Point.ext (by rw [Extended.toPoint_x (onCurve_toExtended h), toPoint_x h]; exact (div_eq h).1)
    (by rw [Extended.toPoint_y (onCurve_toExtended h), toPoint_y h]; exact (div_eq h).2)

/-- `(X T : Y Z : Z T)` is on the curve when `((X : Z), (Y : T))` is. -/
theorem onCurve_toProjective (h : P.OnCurve) : P.toProjective.OnCurve :=
  ⟨mul_ne_zero h.1 h.2.1, by simpa only [toProjective, (div_eq h).1, (div_eq h).2] using h.2.2⟩

/-- `(X T : Y Z : Z T)` represents the same point as `((X : Z), (Y : T))`. -/
theorem toPoint_toProjective (h : P.OnCurve) : P.toProjective.toPoint = P.toPoint :=
  Point.ext
    (by rw [Projective.toPoint_x (onCurve_toProjective h), toPoint_x h]; exact (div_eq h).1)
    (by rw [Projective.toPoint_y (onCurve_toProjective h), toPoint_y h]; exact (div_eq h).2)

end Completed

/-! ### From affine points -/

namespace Point

variable (P : E.Point)

/-- `(x : y : 1 : x y)` is on the curve. -/
theorem onCurve_toExtended : P.toExtended.OnCurve :=
  ⟨one_ne_zero, (one_mul _).symm, by simpa [toExtended] using P.equation⟩

/-- `(x : y : 1 : x y)` represents `(x, y)`: `Point.toExtended` is a section of `toPoint`. -/
theorem toPoint_toExtended : P.toExtended.toPoint = P :=
  Point.ext (by rw [Extended.toPoint_x (onCurve_toExtended P)]; exact div_one _)
    (by rw [Extended.toPoint_y (onCurve_toExtended P)]; exact div_one _)

/-- `(x : y : 1)` is on the curve. -/
theorem onCurve_toProjective : P.toProjective.OnCurve :=
  ⟨one_ne_zero, by simpa [toProjective] using P.equation⟩

/-- `(x : y : 1)` represents `(x, y)`: `Point.toProjective` is a section of `toPoint`. -/
theorem toPoint_toProjective : P.toProjective.toPoint = P :=
  Point.ext (by rw [Projective.toPoint_x (onCurve_toProjective P)]; exact div_one _)
    (by rw [Projective.toPoint_y (onCurve_toProjective P)]; exact div_one _)

/-- `((x : 1), (y : 1))` is on the curve. -/
theorem onCurve_toCompleted : P.toCompleted.OnCurve :=
  ⟨one_ne_zero, one_ne_zero, by simpa [toCompleted] using P.equation⟩

/-- `((x : 1), (y : 1))` represents `(x, y)`: `Point.toCompleted` is a section of `toPoint`. -/
theorem toPoint_toCompleted : P.toCompleted.toPoint = P :=
  Point.ext (by rw [Completed.toPoint_x (onCurve_toCompleted P)]; exact div_one _)
    (by rw [Completed.toPoint_y (onCurve_toCompleted P)]; exact div_one _)

end Point

end TwistedEdwardsModel
