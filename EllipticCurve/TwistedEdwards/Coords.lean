/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BAIF
-/
module
public import EllipticCurve.TwistedEdwards.Group
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Twisted Edwards models: coordinate systems

The coordinate systems of a twisted Edwards model `E` used for inversion-free arithmetic
(Bernstein–Birkner–Joye–Lange–Peters, *Twisted Edwards curves*, 2008; Hisil–Wong–Carter–Dawson,
*Twisted Edwards curves revisited*, 2008), as in curve25519-dalek:

* `E.Projective`: `(X : Y : Z)` with `x = X / Z`, `y = Y / Z`;
* `E.Extended`: `(X : Y : Z : T)`, projective coordinates with the auxiliary `T = X Y / Z`;
* `E.Completed`: `((X : Z), (Y : T)) ∈ ℙ¹ × ℙ¹` with `x = X / Z`, `y = Y / T`.

Their meaning is defined once, for projective coordinates: `Projective.OnCurve` (`Z ≠ 0` and
`(X / Z, Y / Z)` satisfies the equation) and the represented point `Projective.toPoint`. An
extended or a completed point means what its projective coordinates `toProjective` mean, and an
extended point on the curve also satisfies `X Y = Z T`. The represented point is characterised by
`toPoint_x`, `toPoint_y` in each system; `OnCurve` is decided without division
(`Projective.onCurve_iff_homogeneous`), and so is projective equality `Projective.ProjEq`
(`Projective.projEq_iff_toPoint_eq`).

The group operations in coordinates are in `EllipticCurve.TwistedEdwards.Formulas`. -/

public section

universe u

namespace TwistedEdwardsModel

variable {F : Type u} [Field F] {E : TwistedEdwardsModel F}

/-- Projective coordinates `(X : Y : Z)`: `x = X / Z`, `y = Y / Z`. -/
@[ext] structure Projective (E : TwistedEdwardsModel F) where
  /-- The `X`-coordinate. -/
  X : F
  /-- The `Y`-coordinate. -/
  Y : F
  /-- The `Z`-coordinate. -/
  Z : F
  deriving DecidableEq

/-- Extended coordinates `(X : Y : Z : T)`: `x = X / Z`, `y = Y / Z`, `x y = T / Z`. -/
@[ext] structure Extended (E : TwistedEdwardsModel F) where
  /-- The `X`-coordinate. -/
  X : F
  /-- The `Y`-coordinate. -/
  Y : F
  /-- The `Z`-coordinate. -/
  Z : F
  /-- The `T`-coordinate, `T / Z = x y`. -/
  T : F
  deriving DecidableEq

/-- Completed coordinates `((X : Z), (Y : T)) ∈ ℙ¹ × ℙ¹`: `x = X / Z`, `y = Y / T`. -/
@[ext] structure Completed (E : TwistedEdwardsModel F) where
  /-- The `X`-coordinate, `x = X / Z`. -/
  X : F
  /-- The `Y`-coordinate, `y = Y / T`. -/
  Y : F
  /-- The denominator of `x`. -/
  Z : F
  /-- The denominator of `y`. -/
  T : F
  deriving DecidableEq

/-! ### Projective coordinates -/

namespace Projective

/-- `(X : Y : Z)` represents a point of `E`: `Z ≠ 0` and `(X / Z, Y / Z)` satisfies the
equation. -/
@[expose] def OnCurve (P : E.Projective) : Prop :=
  P.Z ≠ 0 ∧ E.Equation (P.X / P.Z) (P.Y / P.Z)

/-- `OnCurve` without division: `a X² Z² + Y² Z² = Z⁴ + d X² Y²`. -/
theorem onCurve_iff_homogeneous (P : E.Projective) :
    P.OnCurve ↔ P.Z ≠ 0 ∧
      E.a * P.X ^ 2 * P.Z ^ 2 + P.Y ^ 2 * P.Z ^ 2 = P.Z ^ 4 + E.d * P.X ^ 2 * P.Y ^ 2 := by
  refine and_congr_right fun hZ => ?_
  have key : E.a * (P.X / P.Z) ^ 2 + (P.Y / P.Z) ^ 2 - (1 + E.d * (P.X / P.Z) ^ 2 * (P.Y / P.Z) ^ 2)
      = (E.a * P.X ^ 2 * P.Z ^ 2 + P.Y ^ 2 * P.Z ^ 2 - (P.Z ^ 4 + E.d * P.X ^ 2 * P.Y ^ 2)) /
        P.Z ^ 4 := by
    field_simp
  unfold Equation
  rw [← sub_eq_zero, key, div_eq_zero_iff, or_iff_left (pow_ne_zero 4 hZ), sub_eq_zero]

/-- `OnCurve` is decidable through its form without division (`onCurve_iff_homogeneous`), so
that the kernel can evaluate it. -/
instance instDecidableOnCurve [DecidableEq F] (P : E.Projective) : Decidable P.OnCurve :=
  decidable_of_iff _ (onCurve_iff_homogeneous P).symm

open scoped Classical in
/-- The point represented by `(X : Y : Z)`: `(X / Z, Y / Z)` when `OnCurve`, and `(0, 1)`
otherwise. -/
noncomputable def toPoint (P : E.Projective) : E.Point :=
  if h : P.OnCurve then ⟨P.X / P.Z, P.Y / P.Z, h.2⟩ else ⟨0, 1, E.equation_zero_one⟩

variable {P Q : E.Projective}

/-- The `x`-coordinate of the point represented by `(X : Y : Z)` is `X / Z`. -/
theorem toPoint_x (h : P.OnCurve) : P.toPoint.x = P.X / P.Z := by
  simp [toPoint, h]

/-- The `y`-coordinate of the point represented by `(X : Y : Z)` is `Y / Z`. -/
theorem toPoint_y (h : P.OnCurve) : P.toPoint.y = P.Y / P.Z := by
  simp [toPoint, h]

/-- Projective equality. -/
@[expose] def ProjEq (P Q : E.Projective) : Prop :=
  P.X * Q.Z = Q.X * P.Z ∧ P.Y * Q.Z = Q.Y * P.Z

instance instDecidableRelProjEq [DecidableEq F] : DecidableRel (ProjEq (E := E)) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Projective equality is equality of the represented points. -/
theorem projEq_iff_toPoint_eq (hP : P.OnCurve) (hQ : Q.OnCurve) :
    P.ProjEq Q ↔ P.toPoint = Q.toPoint := by
  rw [Point.ext_iff, toPoint_x hP, toPoint_x hQ, toPoint_y hP, toPoint_y hQ,
    div_eq_div_iff hP.1 hQ.1, div_eq_div_iff hP.1 hQ.1]
  rfl

/-- The identity `(0 : 1 : 1)`. -/
@[expose] def identity : E.Projective :=
  ⟨0, 1, 1⟩

/-- The identity `(0 : 1 : 1)` is on the curve. -/
theorem onCurve_identity : (identity : E.Projective).OnCurve :=
  ⟨one_ne_zero, by simpa [identity] using E.equation_zero_one⟩

/-- The identity `(0 : 1 : 1)` represents `0`. -/
theorem toPoint_identity [E.IsComplete] : (identity : E.Projective).toPoint = 0 :=
  Point.ext (by rw [toPoint_x onCurve_identity, zero_x]; simp [identity])
    (by rw [toPoint_y onCurve_identity, zero_y]; simp [identity])

end Projective

/-! ### Extended coordinates -/

namespace Extended

/-- Forget `T`. -/
@[expose] def toProjective (P : E.Extended) : E.Projective :=
  ⟨P.X, P.Y, P.Z⟩

/-- `(X : Y : Z : T)` represents a point of `E`: `(X : Y : Z)` does, and `X Y = Z T`. -/
@[expose] def OnCurve (P : E.Extended) : Prop :=
  P.toProjective.OnCurve ∧ P.X * P.Y = P.Z * P.T

instance instDecidableOnCurve [DecidableEq F] (P : E.Extended) : Decidable P.OnCurve :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The point represented by `(X : Y : Z : T)`: that of `(X : Y : Z)`. -/
@[expose] noncomputable def toPoint (P : E.Extended) : E.Point :=
  P.toProjective.toPoint

variable {P : E.Extended}

/-- Forgetting `T` represents the same point. -/
theorem toPoint_toProjective (P : E.Extended) : P.toProjective.toPoint = P.toPoint :=
  rfl

/-- The `x`-coordinate of the point represented by `(X : Y : Z : T)` is `X / Z`. -/
theorem toPoint_x (h : P.OnCurve) : P.toPoint.x = P.X / P.Z :=
  Projective.toPoint_x h.1

/-- The `y`-coordinate of the point represented by `(X : Y : Z : T)` is `Y / Z`. -/
theorem toPoint_y (h : P.OnCurve) : P.toPoint.y = P.Y / P.Z :=
  Projective.toPoint_y h.1

private theorem Z_ne_zero (h : P.OnCurve) : P.Z ≠ 0 :=
  h.1.1

/-- `X = x Z` for the represented point `(x, y)`. -/
theorem X_eq_toPoint_x_mul_Z (h : P.OnCurve) : P.X = P.toPoint.x * P.Z := by
  rw [toPoint_x h, div_mul_cancel₀ _ (Z_ne_zero h)]

/-- `Y = y Z` for the represented point `(x, y)`. -/
theorem Y_eq_toPoint_y_mul_Z (h : P.OnCurve) : P.Y = P.toPoint.y * P.Z := by
  rw [toPoint_y h, div_mul_cancel₀ _ (Z_ne_zero h)]

/-- `T = x y Z` for the represented point `(x, y)`. -/
theorem T_eq_toPoint_x_mul_y_mul_Z (h : P.OnCurve) :
    P.T = P.toPoint.x * P.toPoint.y * P.Z := by
  have key := h.2
  rw [X_eq_toPoint_x_mul_Z h, Y_eq_toPoint_y_mul_Z h] at key
  exact mul_left_cancel₀ (Z_ne_zero h) (by linear_combination -key)

/-- The identity `(0 : 1 : 1 : 0)`. -/
@[expose] def identity : E.Extended :=
  ⟨0, 1, 1, 0⟩

/-- The identity `(0 : 1 : 1 : 0)` is on the curve. -/
theorem onCurve_identity : (identity : E.Extended).OnCurve :=
  ⟨Projective.onCurve_identity, by simp [identity]⟩

/-- The identity `(0 : 1 : 1 : 0)` represents `0`. -/
theorem toPoint_identity [E.IsComplete] : (identity : E.Extended).toPoint = 0 :=
  Projective.toPoint_identity

/-- Negation `(X : Y : Z : T) ↦ (-X : Y : Z : -T)`. -/
@[expose] def neg (P : E.Extended) : E.Extended :=
  ⟨-P.X, P.Y, P.Z, -P.T⟩

/-- Negation preserves `OnCurve`. -/
theorem onCurve_neg (h : P.OnCurve) : P.neg.OnCurve :=
  ⟨⟨h.1.1, by simpa only [neg, toProjective, neg_div] using equation_neg h.1.2⟩,
    by simp only [neg]; linear_combination -h.2⟩

/-- Negation in coordinates is negation of the represented point. -/
theorem toPoint_neg [E.IsComplete] (h : P.OnCurve) : P.neg.toPoint = -P.toPoint :=
  Point.ext (by rw [toPoint_x (onCurve_neg h), neg_x, toPoint_x h]; exact neg_div _ _)
    (by rw [toPoint_y (onCurve_neg h), neg_y, toPoint_y h]; rfl)

end Extended

namespace Projective

variable {P : E.Projective}

/-- Extended coordinates `(X Z : Y Z : Z² : X Y)`. -/
@[expose] def toExtended (P : E.Projective) : E.Extended :=
  ⟨P.X * P.Z, P.Y * P.Z, P.Z ^ 2, P.X * P.Y⟩

private theorem div_eq (h : P.OnCurve) :
    P.X * P.Z / P.Z ^ 2 = P.X / P.Z ∧ P.Y * P.Z / P.Z ^ 2 = P.Y / P.Z := by
  simp only [sq, mul_div_mul_right _ _ h.1, and_self]

/-- `(X Z : Y Z : Z² : X Y)` is on the curve when `(X : Y : Z)` is. -/
theorem onCurve_toExtended (h : P.OnCurve) : P.toExtended.OnCurve :=
  ⟨⟨pow_ne_zero 2 h.1, by
      simpa only [toExtended, Extended.toProjective, (div_eq h).1, (div_eq h).2] using h.2⟩,
    by simp only [toExtended]; ring⟩

/-- `(X Z : Y Z : Z² : X Y)` represents the same point as `(X : Y : Z)`. -/
theorem toPoint_toExtended (h : P.OnCurve) : P.toExtended.toPoint = P.toPoint :=
  Point.ext (by rw [Extended.toPoint_x (onCurve_toExtended h), toPoint_x h]; exact (div_eq h).1)
    (by rw [Extended.toPoint_y (onCurve_toExtended h), toPoint_y h]; exact (div_eq h).2)

end Projective

/-! ### Completed coordinates -/

namespace Completed

/-- Projective coordinates `(X T : Y Z : Z T)`. -/
@[expose] def toProjective (P : E.Completed) : E.Projective :=
  ⟨P.X * P.T, P.Y * P.Z, P.Z * P.T⟩

/-- `((X : Z), (Y : T))` represents a point of `E`: `(X T : Y Z : Z T)` does. -/
@[expose] def OnCurve (P : E.Completed) : Prop :=
  P.toProjective.OnCurve

instance instDecidableOnCurve [DecidableEq F] (P : E.Completed) : Decidable P.OnCurve :=
  inferInstanceAs (Decidable P.toProjective.OnCurve)

/-- The point represented by `((X : Z), (Y : T))`: that of `(X T : Y Z : Z T)`. -/
@[expose] noncomputable def toPoint (P : E.Completed) : E.Point :=
  P.toProjective.toPoint

variable {P : E.Completed}

/-- `((X : Z), (Y : T))` is on the curve exactly when `Z ≠ 0`, `T ≠ 0` and `(X / Z, Y / T)`
satisfies the equation. -/
theorem onCurve_iff : P.OnCurve ↔ P.Z ≠ 0 ∧ P.T ≠ 0 ∧ E.Equation (P.X / P.Z) (P.Y / P.T) := by
  simp only [OnCurve, Projective.OnCurve, toProjective, mul_ne_zero_iff, and_assoc]
  refine and_congr_right fun hZ => and_congr_right fun hT => ?_
  rw [mul_div_mul_right _ _ hT, mul_comm P.Y, mul_div_mul_left _ _ hZ]

/-- The `x`-coordinate of the point represented by `((X : Z), (Y : T))` is `X / Z`. -/
theorem toPoint_x (h : P.OnCurve) : P.toPoint.x = P.X / P.Z :=
  (Projective.toPoint_x h).trans (mul_div_mul_right _ _ (onCurve_iff.1 h).2.1)

/-- The `y`-coordinate of the point represented by `((X : Z), (Y : T))` is `Y / T`. -/
theorem toPoint_y (h : P.OnCurve) : P.toPoint.y = P.Y / P.T :=
  (Projective.toPoint_y h).trans <| by
    simp only [toProjective]
    rw [mul_comm P.Z]
    exact mul_div_mul_right _ _ (onCurve_iff.1 h).1

/-- `(X T : Y Z : Z T)` represents the same point. -/
theorem toPoint_toProjective (P : E.Completed) : P.toProjective.toPoint = P.toPoint :=
  rfl

/-- Extended coordinates `(X T : Y Z : Z T : X Y)`. -/
@[expose] def toExtended (P : E.Completed) : E.Extended :=
  ⟨P.X * P.T, P.Y * P.Z, P.Z * P.T, P.X * P.Y⟩

/-- `(X T : Y Z : Z T : X Y)` is on the curve when `((X : Z), (Y : T))` is. -/
theorem onCurve_toExtended (h : P.OnCurve) : P.toExtended.OnCurve :=
  ⟨h, by simp only [toExtended]; ring⟩

/-- `(X T : Y Z : Z T : X Y)` represents the same point as `((X : Z), (Y : T))`. -/
theorem toPoint_toExtended (P : E.Completed) : P.toExtended.toPoint = P.toPoint :=
  rfl

end Completed

/-! ### From affine points -/

namespace Point

/-- Extended coordinates `(x : y : 1 : x y)` of an affine point. -/
@[expose] def toExtended (P : E.Point) : E.Extended :=
  ⟨P.x, P.y, 1, P.x * P.y⟩

variable (P : E.Point)

/-- `(x : y : 1 : x y)` is on the curve. -/
theorem onCurve_toExtended : P.toExtended.OnCurve :=
  ⟨⟨one_ne_zero, by simpa [toExtended, Extended.toProjective] using P.equation⟩, (one_mul _).symm⟩

/-- `(x : y : 1 : x y)` represents `(x, y)`: `Point.toExtended` is a section of `toPoint`. -/
theorem toPoint_toExtended : P.toExtended.toPoint = P :=
  Point.ext (by rw [Extended.toPoint_x (onCurve_toExtended P)]; exact div_one _)
    (by rw [Extended.toPoint_y (onCurve_toExtended P)]; exact div_one _)

end Point

end TwistedEdwardsModel
