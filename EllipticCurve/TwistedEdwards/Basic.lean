/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BAIF
-/
module

public import EllipticCurve.Montgomery.Basic
import Mathlib.Tactic.LinearCombination

/-! # Twisted Edwards models

A twisted Edwards model `E = (a, d)` over a field `F` is the equation `a x² + y² = 1 + d x² y²`
(`TwistedEdwardsModel.Equation`); its points (`E.Point`) are the affine solutions. When `E` is
*complete* (`E.IsComplete`: `a` a nonzero square, `d` a non-square, `2 ≠ 0`), the addition
formula `addX`, `addY` has no exceptional case (`addDen₁_ne_zero`, `addDen₂_ne_zero`) and the
affine points form the whole group (`EllipticCurve.TwistedEdwards.Group`).

The Montgomery model `E.toMontgomery = (2 (a + d) / (a - d), 4 / (a - d))` of `E` is defined
here; the isomorphism with it is in `EllipticCurve.TwistedEdwards.Group`.

The completeness argument `d_mul_sq_ne_one` is Bernstein–Birkner–Joye–Lange–Peters' as formalised
in FEC `EllipticCurves/Messy/Edwards/AddFormulaBase.lean` (`lam_sq_ne_one`). -/

public section

universe u

/-- A twisted Edwards model `a x² + y² = 1 + d x² y²` over `F`: the coefficients of the
equation. -/
structure TwistedEdwardsModel (F : Type u) [Field F] where
  /-- The coefficient of `x²`. -/
  a : F
  /-- The coefficient of `x² y²`. -/
  d : F

namespace TwistedEdwardsModel

variable {F : Type u} [Field F] (E : TwistedEdwardsModel F)

/-- The defining equation `a x² + y² = 1 + d x² y²` of the model. -/
@[expose] def Equation (x y : F) : Prop :=
  E.a * x ^ 2 + y ^ 2 = 1 + E.d * x ^ 2 * y ^ 2

instance instDecidableEquation [DecidableEq F] (x y : F) : Decidable (E.Equation x y) :=
  inferInstanceAs (Decidable (E.a * x ^ 2 + y ^ 2 = 1 + E.d * x ^ 2 * y ^ 2))

/-- Completeness: `a` is a nonzero square, `d` is not a square, and `2 ≠ 0` in `F`. -/
class IsComplete : Prop where
  two_ne_zero : (2 : F) ≠ 0
  isSquare_a : IsSquare E.a
  a_ne_zero : E.a ≠ 0
  not_isSquare_d : ¬ IsSquare E.d

/-- The points of `E`: the affine solutions of its equation. -/
@[ext] structure Point where
  /-- The `x`-coordinate. -/
  x : F
  /-- The `y`-coordinate. -/
  y : F
  /-- The point is on the model. -/
  equation : E.Equation x y
  deriving DecidableEq

instance instFinitePoint [Finite F] : Finite E.Point :=
  Finite.of_injective (fun P : E.Point => (P.x, P.y)) fun _ _ h =>
    Point.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-! ### The equation -/

/-- `(0, 1)` is on every model. -/
theorem equation_zero_one : E.Equation 0 1 := by
  unfold Equation
  ring

/-- `(0, -1)` is on every model. -/
theorem equation_zero_neg_one : E.Equation 0 (-1) := by
  unfold Equation
  ring

variable {E}

/-- If `(x, y)` is on the model then so is `(-x, y)`. -/
theorem equation_neg {x y : F} (h : E.Equation x y) : E.Equation (-x) y := by
  unfold Equation at h ⊢
  rwa [neg_sq]

/-! ### Consequences of completeness -/

section IsComplete

variable (E) [E.IsComplete]

/-- `a ≠ d` for a complete model (`a` is a square, `d` is not). -/
theorem a_ne_d : E.a ≠ E.d := fun h =>
  IsComplete.not_isSquare_d (E := E) (h ▸ IsComplete.isSquare_a)

variable {E}

/-- On a complete model, the points with `x = 0` are those with `y² = 1`, i.e. `(0, ±1)`. -/
theorem x_eq_zero_iff_y_sq_eq_one {x y : F} (h : E.Equation x y) : x = 0 ↔ y ^ 2 = 1 := by
  unfold Equation at h
  refine ⟨fun hx => by subst hx; linear_combination h, fun hy => ?_⟩
  have key : (E.a - E.d) * x ^ 2 = 0 := by linear_combination h - (1 - E.d * x ^ 2) * hy
  exact pow_eq_zero_iff two_ne_zero |>.mp
    ((mul_eq_zero.mp key).resolve_left (sub_ne_zero.mpr E.a_ne_d))

/-- Completeness: `λ = d x₁ x₂ y₁ y₂` satisfies `λ² ≠ 1` for two points of a complete model,
since `λ² = 1` would exhibit `d` as a square (BBJLP; after FEC `lam_sq_ne_one`). -/
private theorem d_mul_sq_ne_one {x₁ y₁ x₂ y₂ : F} (h1 : E.Equation x₁ y₁)
    (h2 : E.Equation x₂ y₂) : (E.d * x₁ * x₂ * y₁ * y₂) ^ 2 ≠ 1 := by
  unfold Equation at h1 h2
  intro hLamSq
  have hlamne : E.d * x₁ * x₂ * y₁ * y₂ ≠ 0 := by
    intro h
    rw [h] at hLamSq
    norm_num at hLamSq
  have hx1 : x₁ ≠ 0 := fun h => hlamne (by rw [h]; ring)
  have hy1 : y₁ ≠ 0 := fun h => hlamne (by rw [h]; ring)
  have hx2 : x₂ ≠ 0 := fun h => hlamne (by rw [h]; ring)
  obtain ⟨a', ha'⟩ := IsComplete.isSquare_a (E := E)
  have ha'0 : a' ≠ 0 := fun h => IsComplete.a_ne_zero (E := E) (by rw [ha', h]; ring)
  have lem1 : E.d * x₁ ^ 2 * y₁ ^ 2 * (E.a * x₂ ^ 2 + y₂ ^ 2) = E.a * x₁ ^ 2 + y₁ ^ 2 := by
    linear_combination E.d * x₁ ^ 2 * y₁ ^ 2 * h2 + hLamSq - h1
  have lem2 : (a' * x₁ + E.d * x₁ * x₂ * y₁ * y₂ * y₁) ^ 2 =
      E.d * x₁ ^ 2 * y₁ ^ 2 * (a' * x₂ + y₂) ^ 2 := by
    linear_combination (E.d * x₁ ^ 2 * y₁ ^ 2 * x₂ ^ 2 - x₁ ^ 2) * ha' + y₁ ^ 2 * hLamSq - lem1
  by_cases hcasePos : a' * x₂ + y₂ = 0
  · by_cases hcaseNeg : a' * x₂ - y₂ = 0
    · have h2x : 2 * a' * x₂ = 0 := by linear_combination hcasePos + hcaseNeg
      exact hx2 ((mul_eq_zero.mp h2x).resolve_left
        (mul_ne_zero (IsComplete.two_ne_zero (E := E)) ha'0))
    · exact IsComplete.not_isSquare_d (E := E)
        ⟨(a' * x₁ - E.d * x₁ * x₂ * y₁ * y₂ * y₁) / (x₁ * y₁ * (a' * x₂ - y₂)), by
          rw [← sq, div_pow,
            eq_div_iff (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hx1 hy1) hcaseNeg))]
          linear_combination -lem2⟩
  · exact IsComplete.not_isSquare_d (E := E)
      ⟨(a' * x₁ + E.d * x₁ * x₂ * y₁ * y₂ * y₁) / (x₁ * y₁ * (a' * x₂ + y₂)), by
        rw [← sq, div_pow,
          eq_div_iff (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hx1 hy1) hcasePos))]
        linear_combination -lem2⟩

end IsComplete

/-! ### The addition formula

The complete twisted Edwards addition law, as exposed functions of the two points, so that they
can be evaluated: `(x₁, y₁) + (x₂, y₂) = ((x₁ y₂ + x₂ y₁) / (1 + d x₁ x₂ y₁ y₂),
(y₁ y₂ - a x₁ x₂) / (1 - d x₁ x₂ y₁ y₂))`. It is the group law of a complete model (`add_x`,
`add_y` in `EllipticCurve.TwistedEdwards.Group`). -/

/-- The denominator `1 + d x₁ x₂ y₁ y₂` of the `x`-coordinate of the sum. -/
@[expose] def addDen₁ (P Q : E.Point) : F :=
  1 + E.d * P.x * Q.x * P.y * Q.y

/-- The denominator `1 - d x₁ x₂ y₁ y₂` of the `y`-coordinate of the sum. -/
@[expose] def addDen₂ (P Q : E.Point) : F :=
  1 - E.d * P.x * Q.x * P.y * Q.y

/-- The `x`-coordinate `(x₁ y₂ + x₂ y₁) / (1 + d x₁ x₂ y₁ y₂)` of the sum. -/
@[expose] def addX (P Q : E.Point) : F :=
  (P.x * Q.y + Q.x * P.y) / addDen₁ P Q

/-- The `y`-coordinate `(y₁ y₂ - a x₁ x₂) / (1 - d x₁ x₂ y₁ y₂)` of the sum. -/
@[expose] def addY (P Q : E.Point) : F :=
  (P.y * Q.y - E.a * P.x * Q.x) / addDen₂ P Q

/-- The denominator `1 + d x₁ x₂ y₁ y₂` is nonzero on a complete model. -/
theorem addDen₁_ne_zero [E.IsComplete] (P Q : E.Point) : addDen₁ P Q ≠ 0 := fun h =>
  d_mul_sq_ne_one P.equation Q.equation (by
    unfold addDen₁ at h
    linear_combination (E.d * P.x * Q.x * P.y * Q.y - 1) * h)

/-- The denominator `1 - d x₁ x₂ y₁ y₂` is nonzero on a complete model. -/
theorem addDen₂_ne_zero [E.IsComplete] (P Q : E.Point) : addDen₂ P Q ≠ 0 := fun h =>
  d_mul_sq_ne_one P.equation Q.equation (by
    unfold addDen₂ at h
    linear_combination -(E.d * P.x * Q.x * P.y * Q.y + 1) * h)

/-- Closure: the sum of two points of a complete model is on the model. -/
theorem equation_addX_addY [E.IsComplete] (P Q : E.Point) :
    E.Equation (addX P Q) (addY P Q) := by
  have hp := addDen₁_ne_zero P Q
  have hm := addDen₂_ne_zero P Q
  have h₁ := P.equation
  have h₂ := Q.equation
  unfold Equation at h₁ h₂ ⊢
  set e := E.d * P.x * Q.x * P.y * Q.y
  set NX := P.x * Q.y + Q.x * P.y
  set NY := P.y * Q.y - E.a * P.x * Q.x
  set x₃ := addX P Q
  set y₃ := addY P Q
  have hx₃ : x₃ * (1 + e) = NX := div_mul_cancel₀ _ hp
  have hy₃ : y₃ * (1 - e) = NY := div_mul_cancel₀ _ hm
  -- With `sᵢ = a xᵢ² + yᵢ²`, `y + x √-a` multiplies, so the cleared equation is a ring identity in
  -- `s₁, s₂, d (x₁ y₁)², d (x₂ y₂)²`, and the curve equations say `d (xᵢ yᵢ)² = sᵢ - 1`.
  have hred : E.a * NX ^ 2 * (1 - e) ^ 2 + NY ^ 2 * (1 + e) ^ 2 - (1 + e) ^ 2 * (1 - e) ^ 2 -
      E.d * NX ^ 2 * NY ^ 2 =
      (1 + e ^ 2) * (E.a * P.x ^ 2 + P.y ^ 2) * (E.a * Q.x ^ 2 + Q.y ^ 2) -
        E.d * (Q.x * Q.y) ^ 2 * (E.a * P.x ^ 2 + P.y ^ 2) ^ 2 -
        E.d * (P.x * P.y) ^ 2 * (E.a * Q.x ^ 2 + Q.y ^ 2) ^ 2 - (1 - e ^ 2) ^ 2 := by
    simp only [e, NX, NY]; ring
  have hp₁ : E.d * (P.x * P.y) ^ 2 = (E.a * P.x ^ 2 + P.y ^ 2) - 1 := by linear_combination -h₁
  have hp₂ : E.d * (Q.x * Q.y) ^ 2 = (E.a * Q.x ^ 2 + Q.y ^ 2) - 1 := by linear_combination -h₂
  have he : e ^ 2 = ((E.a * P.x ^ 2 + P.y ^ 2) - 1) * ((E.a * Q.x ^ 2 + Q.y ^ 2) - 1) := by
    rw [← hp₁, ← hp₂]; simp only [e]; ring
  have key : E.a * NX ^ 2 * (1 - e) ^ 2 + NY ^ 2 * (1 + e) ^ 2 - (1 + e) ^ 2 * (1 - e) ^ 2 -
      E.d * NX ^ 2 * NY ^ 2 = 0 := by
    rw [hred, he, hp₁, hp₂]; ring
  rw [show addDen₁ P Q = 1 + e from rfl] at hp
  rw [show addDen₂ P Q = 1 - e from rfl] at hm
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hp) (pow_ne_zero 2 hm))
  linear_combination key +
    (E.a * (1 - e) ^ 2 - E.d * (y₃ * (1 - e)) ^ 2) * (x₃ * (1 + e) + NX) * hx₃ +
    ((1 + e) ^ 2 - E.d * NX ^ 2) * (y₃ * (1 - e) + NY) * hy₃

/-! ### The Montgomery model of a twisted Edwards model -/

variable (E)

/-- The Montgomery model `(2 (a + d) / (a - d), 4 / (a - d))` of `E`, birationally equivalent to
it (`E.toMontgomeryEquiv`). -/
@[expose] def toMontgomery : MontgomeryModel F :=
  ⟨2 * (E.a + E.d) / (E.a - E.d), 4 / (E.a - E.d)⟩

end TwistedEdwardsModel
