/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BAIF
-/
module

public import EllipticCurve.TwistedEdwards.Basic
public import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Twisted Edwards models: the group

The points of a complete twisted Edwards model `E` are in bijection with the points of its
Montgomery model `E.toMontgomery`, i.e. with the points of Tau Ceti's monic model
`y² = x³ + A B x² + B² x`: a point `(x, y)` goes to `∞` if `y = 1` and otherwise to
`(X, Y) = (B (1 + y) / (1 - y), B X / x)`, i.e. Montgomery coordinates
`u = (1 + y) / (1 - y)`, `v = u / x`; conversely `(X, Y) ↦ (B X / Y, (X - B) / (X + B))`. The
group of `E` is *defined* by transport along this bijection, which is therefore the group
isomorphism `E.toMontgomeryEquiv`, and the addition formula is proved to be its group law
(`add_x`, `add_y`).

The identities behind `add_x` and `add_y` are polynomial identities modulo the equations of the
monic model; their certificates (`cert_chord`, `cert_tangent`) were computed by reduction modulo
the equations, which are monic in `Y`. -/

public section

universe u

namespace TwistedEdwardsModel

open WeierstrassCurve TauCeti.Montgomery

variable {F : Type u} [Field F]

/-! ### Certificates -/

section Certificates

private theorem cert_chord {A B a d X₁ Y₁ X₂ Y₂ x₁ y₁ x₂ y₂ ℓ X₃ Y₃ : F}
    (ha : a = (A + 2) / B) (hd : d = (A - 2) / B)
    (h₁ : Y₁ ^ 2 = X₁ ^ 3 + A * B * X₁ ^ 2 + B ^ 2 * X₁) (hY₁ : Y₁ ≠ 0) (hb₁ : X₁ + B ≠ 0)
    (hx₁ : x₁ = B * X₁ / Y₁) (hy₁ : y₁ = (X₁ - B) / (X₁ + B))
    (h₂ : Y₂ ^ 2 = X₂ ^ 3 + A * B * X₂ ^ 2 + B ^ 2 * X₂) (hY₂ : Y₂ ≠ 0) (hb₂ : X₂ + B ≠ 0)
    (hx₂ : x₂ = B * X₂ / Y₂) (hy₂ : y₂ = (X₂ - B) / (X₂ + B)) (hX : X₁ - X₂ ≠ 0)
    (hℓ : ℓ = (Y₁ - Y₂) / (X₁ - X₂)) (hX₃ : X₃ = ℓ ^ 2 - A * B - X₁ - X₂)
    (hY₃ : Y₃ = -(ℓ * (X₃ - X₁) + Y₁)) :
    (X₃ - B) * (1 - d * x₁ * x₂ * y₁ * y₂) = (X₃ + B) * (y₁ * y₂ - a * x₁ * x₂) ∧
      B * X₃ * (1 + d * x₁ * x₂ * y₁ * y₂) = Y₃ * (x₁ * y₂ + x₂ * y₁) := by
  subst hY₃ hX₃ hℓ hx₁ hx₂ hy₁ hy₂ ha hd
  constructor
  · rw [← sub_eq_zero]
    refine (mul_eq_zero.mp (?_ : _ * (Y₁*Y₂*(X₁ + B)*(X₂ + B)*(X₁ - X₂)^2) = 0)).resolve_right
      (by apply_rules [mul_ne_zero, pow_ne_zero])
    linear_combination (norm := (field_simp; ring)) (2*A*B^2*X₁^2*X₂ + 2*A*B^2*X₁*X₂^2 + 4*B^3*X₁*X₂
        + 4*B*X₁^2*X₂^2 + 2*B*X₁*Y₁*Y₂ - 4*B*X₁*Y₂^2 + 2*B*X₂*Y₁*Y₂ - 4*B*X₂*Y₂^2) * h₁
        + (-4*A*B^2*X₁^3 - 2*A*B^2*X₁^2*X₂ + 2*A*B^2*X₁*X₂^2 - 4*B^3*X₁^2 - 4*B*X₁^4 - 4*B*X₁^3*X₂
        + 4*B*X₁^2*X₂^2 + 2*B*X₁*Y₁*Y₂ + 2*B*X₂*Y₁*Y₂) * h₂
  · rw [← sub_eq_zero]
    refine (mul_eq_zero.mp (?_ : _ * (Y₁*Y₂*(X₁ + B)*(X₂ + B)*(X₁ - X₂)^3) = 0)).resolve_right
      (by apply_rules [mul_ne_zero, pow_ne_zero])
    linear_combination (norm := (field_simp; ring)) (A*B^4*X₁^2*X₂ - 3*A*B^4*X₁*X₂^2 + A*B^4*X₂^3
        - A*B^3*X₁^3*X₂ + 2*A*B^3*X₁^2*X₂^2 - 2*A*B^3*X₁*X₂^3 + A*B^3*X₂^4 + A*B^2*X₁^3*X₂^2
        + A*B^2*X₁^2*X₂^3 - A*B^2*X₁*X₂^4 - B^5*X₁*X₂ - B^4*X₁^2*X₂ + B^4*X₁*X₂^2 + 2*B^3*X₁^3*X₂
        + B^3*X₁^2*X₂^2 - 5*B^3*X₁*X₂^3 + B^3*X₁*Y₂^2 + 2*B^3*X₂^4 - B^3*X₂*Y₁^2 + 2*B^3*X₂*Y₁*Y₂
        - B^3*X₂*Y₂^2 - 2*B^2*X₁^3*X₂^2 + 5*B^2*X₁^2*X₂^3 + B^2*X₁^2*Y₂^2 - 5*B^2*X₁*X₂^4
        + B^2*X₁*X₂*Y₁^2 - 2*B^2*X₁*X₂*Y₁*Y₂ + 2*B^2*X₂^5 - B^2*X₂^2*Y₁^2 + 2*B^2*X₂^2*Y₁*Y₂
        - B^2*X₂^2*Y₂^2 + 3*B*X₁^2*X₂^4 + 2*B*X₁^2*X₂*Y₁*Y₂ - 5*B*X₁^2*X₂*Y₂^2 - 2*B*X₁*X₂^5
        + B*X₁*X₂^2*Y₁^2 - 4*B*X₁*X₂^2*Y₁*Y₂ + 5*B*X₁*X₂^2*Y₂^2) * h₁ + (2*A*B^4*X₁^2*X₂
        - A*B^4*X₁*X₂^2 + 2*A*B^3*X₁^3*X₂ - 3*A*B^3*X₁^2*X₂^2 + A*B^3*X₁*X₂^3 - 4*A*B^2*X₁^4*X₂
        + 4*A*B^2*X₁^3*X₂^2 - A*B^2*X₁^2*X₂^3 + B^5*X₁^2 + B^4*X₁^3 - B^4*X₁^2*X₂ - B^3*X₁^4
        - B^3*X₁^3*X₂ + 4*B^3*X₁^2*X₂^2 - 2*B^3*X₁*X₂^3 - 2*B^3*X₁*Y₁*Y₂ + B^3*X₁*Y₂^2 - B^2*X₁^5
        + 5*B^2*X₁^4*X₂ - 6*B^2*X₁^3*X₂^2 + 2*B^2*X₁^2*X₂^3 - 2*B^2*X₁^2*Y₁*Y₂ + B^2*X₁^2*Y₂^2
        + 2*B^2*X₁*X₂*Y₁*Y₂ - B^2*X₁*X₂*Y₂^2 - 3*B*X₁^5*X₂ + 2*B*X₁^4*X₂^2 + 4*B*X₁^2*X₂*Y₁*Y₂
        - B*X₁^2*X₂*Y₂^2 - 2*B*X₁*X₂^2*Y₁*Y₂) * h₂

private theorem cert_tangent {A B a d X₁ Y₁ x₁ y₁ ℓ X₃ Y₃ : F} (h2 : (2 : F) ≠ 0)
    (ha : a = (A + 2) / B) (hd : d = (A - 2) / B)
    (h₁ : Y₁ ^ 2 = X₁ ^ 3 + A * B * X₁ ^ 2 + B ^ 2 * X₁) (hY₁ : Y₁ ≠ 0) (hb₁ : X₁ + B ≠ 0)
    (hx₁ : x₁ = B * X₁ / Y₁) (hy₁ : y₁ = (X₁ - B) / (X₁ + B))
    (hℓ : ℓ = (3 * X₁ ^ 2 + 2 * (A * B) * X₁ + B ^ 2) / (2 * Y₁))
    (hX₃ : X₃ = ℓ ^ 2 - A * B - X₁ - X₁) (hY₃ : Y₃ = -(ℓ * (X₃ - X₁) + Y₁)) :
    (X₃ - B) * (1 - d * x₁ * x₁ * y₁ * y₁) = (X₃ + B) * (y₁ * y₁ - a * x₁ * x₁) ∧
      B * X₃ * (1 + d * x₁ * x₁ * y₁ * y₁) = Y₃ * (x₁ * y₁ + x₁ * y₁) := by
  subst hY₃ hX₃ hℓ hx₁ hy₁ ha hd
  constructor
  · rw [← sub_eq_zero]
    refine (mul_eq_zero.mp (?_ : _ * (Y₁^4*(X₁ + B)^2) = 0)).resolve_right
      (by apply_rules [mul_ne_zero, pow_ne_zero])
    linear_combination (norm := (field_simp; ring)) (-4*A^2*B^3*X₁^3 - 4*A*B^4*X₁^2 - 12*A*B^2*X₁^4
        - 4*A*B^2*X₁*Y₁^2 - B^5*X₁ - 6*B^3*X₁^3 - 2*B^3*Y₁^2 - 9*B*X₁^5 - 10*B*X₁^2*Y₁^2) * h₁
  · rw [← sub_eq_zero]
    refine (mul_eq_zero.mp (?_ : _ * (2*Y₁^2*(X₁ + B))^2 = 0)).resolve_right
      (by apply_rules [mul_ne_zero, pow_ne_zero])
    linear_combination (norm := (field_simp; ring)) (4*A^2*B^5*X₁^2 + 8*A^2*B^4*X₁^3
        - 12*A^2*B^3*X₁^4 + 4*A*B^6*X₁ + 8*A*B^5*X₁^2 - 4*A*B^4*Y₁^2 + 24*A*B^3*X₁^4
        - 8*A*B^3*X₁*Y₁^2 - 36*A*B^2*X₁^5 - 4*A*B^2*X₁^2*Y₁^2 + B^7 + 2*B^6*X₁ + 3*B^5*X₁^2
        + 12*B^4*X₁^3 - 9*B^3*X₁^4 - 16*B^3*X₁*Y₁^2 + 18*B^2*X₁^5 - 16*B^2*X₁^2*Y₁^2
        - 27*B*X₁^6) * h₁

private theorem cert_equation {A B a d X₁ Y₁ x₁ y₁ : F}
    (ha : a = (A + 2) / B) (hd : d = (A - 2) / B)
    (h₁ : Y₁ ^ 2 = X₁ ^ 3 + A * B * X₁ ^ 2 + B ^ 2 * X₁) (hY₁ : Y₁ ≠ 0) (hb₁ : X₁ + B ≠ 0)
    (hx₁ : x₁ = B * X₁ / Y₁) (hy₁ : y₁ = (X₁ - B) / (X₁ + B)) :
    a * x₁ ^ 2 + y₁ ^ 2 = 1 + d * x₁ ^ 2 * y₁ ^ 2 := by
  subst hx₁ hy₁ ha hd
  rw [← sub_eq_zero]
  refine (mul_eq_zero.mp (?_ : _ * (Y₁^2*(X₁ + B)^2) = 0)).resolve_right
    (by apply_rules [mul_ne_zero, pow_ne_zero])
  linear_combination (norm := (field_simp; ring)) (-4*B*X₁) * h₁

private theorem cert_twoTorsion {A B a d X₂ Y₂ x₂ y₂ ℓ X₃ Y₃ : F}
    (ha : a = (A + 2) / B) (hd : d = (A - 2) / B)
    (h₂ : Y₂ ^ 2 = X₂ ^ 3 + A * B * X₂ ^ 2 + B ^ 2 * X₂) (hY₂ : Y₂ ≠ 0) (hb₂ : X₂ + B ≠ 0)
    (hx₂ : x₂ = B * X₂ / Y₂) (hy₂ : y₂ = (X₂ - B) / (X₂ + B)) (hX : 0 - X₂ ≠ 0)
    (hℓ : ℓ = (0 - Y₂) / (0 - X₂)) (hX₃ : X₃ = ℓ ^ 2 - A * B - 0 - X₂)
    (hY₃ : Y₃ = -(ℓ * (X₃ - 0) + 0)) :
    (X₃ - B) * (1 - d * 0 * x₂ * -1 * y₂) = (X₃ + B) * (-1 * y₂ - a * 0 * x₂) ∧
      B * X₃ * (1 + d * 0 * x₂ * -1 * y₂) = Y₃ * (0 * y₂ + x₂ * -1) := by
  have hX₂ : X₂ ≠ 0 := by simpa using hX
  subst hY₃ hX₃ hℓ hx₂ hy₂ ha hd
  constructor
  · rw [← sub_eq_zero]
    refine (mul_eq_zero.mp (?_ : _ * (X₂ * (X₂ + B)) = 0)).resolve_right
      (by apply_rules [mul_ne_zero])
    linear_combination (norm := (field_simp; ring)) 2 * h₂
  · field_simp
    ring

end Certificates

variable {E : TwistedEdwardsModel F} [E.IsComplete]

local notation "𝔸" => E.toMontgomery.A
local notation "𝔹" => E.toMontgomery.B

/-! ### The Montgomery model -/

private theorem B_ne_zero : 𝔹 ≠ 0 := by
  refine div_ne_zero ?_ (sub_ne_zero.mpr E.a_ne_d)
  rw [show (4 : F) = 2 * 2 by norm_num]
  exact mul_ne_zero (IsComplete.two_ne_zero E) (IsComplete.two_ne_zero E)

private theorem a_eq : E.a = (𝔸 + 2) / 𝔹 := by
  have := sub_ne_zero.mpr E.a_ne_d
  rw [eq_div_iff B_ne_zero]; simp only [toMontgomery]; field_simp; ring

private theorem d_eq : E.d = (𝔸 - 2) / 𝔹 := by
  have := sub_ne_zero.mpr E.a_ne_d
  rw [eq_div_iff B_ne_zero]; simp only [toMontgomery]; field_simp; ring

variable (E) in
/-- The Montgomery model of a complete twisted Edwards model is nonsingular:
`A² - 4 = a d B² ≠ 0`. -/
instance instIsNonsingularToMontgomery : E.toMontgomery.IsNonsingular where
  two_ne_zero := IsComplete.two_ne_zero E
  B_ne_zero := B_ne_zero
  A_sq_ne_four h := by
    have hd : E.d ≠ 0 := fun h => IsComplete.not_isSquare_d (E := E) ⟨0, by rw [h, mul_zero]⟩
    have hB := B_ne_zero (E := E)
    refine mul_ne_zero (mul_ne_zero (IsComplete.a_ne_zero (E := E)) hd) (pow_ne_zero 2 hB) ?_
    rw [a_eq, d_eq]
    field_simp
    linear_combination h

omit [E.IsComplete] in
private theorem equation_iff' {X Y : F} :
    (model 𝔸 𝔹).toAffine.Equation X Y ↔ Y ^ 2 = X ^ 3 + 𝔸 * 𝔹 * X ^ 2 + 𝔹 ^ 2 * X := by
  rw [Affine.equation_iff]; simp

/-- On the monic model, `X + B ≠ 0` (`u ≠ -1`): `u = -1` would give `v² = d`. -/
private theorem x_add_B_ne_zero {X Y : F} (h : (model 𝔸 𝔹).toAffine.Equation X Y) :
    X + 𝔹 ≠ 0 := by
  intro hX
  have hB := B_ne_zero (E := E)
  rw [equation_iff', show X = -𝔹 by linear_combination hX] at h
  apply IsComplete.not_isSquare_d (E := E)
  refine ⟨Y / 𝔹 ^ 2, ?_⟩
  rw [d_eq, div_mul_div_comm, div_eq_div_iff hB (by positivity)]
  linear_combination (-𝔹) * h

/-- On the monic model, `Y = 0` forces `X = 0`: a root of `X² + A B X + B²` would make
`A² - 4 = a d B²`, hence `d`, a square. -/
private theorem x_eq_zero_of_y_eq_zero {X Y : F} (h : (model 𝔸 𝔹).toAffine.Equation X Y)
    (hY : Y = 0) : X = 0 := by
  rw [equation_iff', hY] at h
  refine (mul_eq_zero.mp (?_ : X * (X ^ 2 + 𝔸 * 𝔹 * X + 𝔹 ^ 2) = 0)).resolve_right fun hq => ?_
  · linear_combination -h
  obtain ⟨s, hs⟩ := IsComplete.isSquare_a (E := E)
  have hs0 : s ≠ 0 := fun h => IsComplete.a_ne_zero (E := E) (by rw [hs, h, mul_zero])
  have hB := B_ne_zero (E := E)
  apply IsComplete.not_isSquare_d (E := E)
  refine ⟨(2 * X + 𝔸 * 𝔹) / (s * 𝔹 ^ 2), ?_⟩
  have ha := a_eq (E := E)
  rw [hs, eq_div_iff hB] at ha
  rw [d_eq, div_mul_div_comm, div_eq_div_iff hB (by positivity)]
  linear_combination (-4 * 𝔹) * hq + (𝔸 - 2) * 𝔹 ^ 3 * ha

/-! ### The bijection with the Montgomery model -/

private theorem equation_ofMontgomery {X Y : F} (h : (model 𝔸 𝔹).toAffine.Equation X Y) :
    E.Equation (𝔹 * X / Y) ((X - 𝔹) / (X + 𝔹)) := by
  by_cases hY : Y = 0
  · obtain rfl := x_eq_zero_of_y_eq_zero h hY
    subst hY
    rw [zero_add, zero_sub, neg_div_self B_ne_zero, div_zero]
    exact E.equation_zero_neg_one
  · exact cert_equation a_eq d_eq (equation_iff'.mp h) hY (x_add_B_ne_zero h) rfl rfl

/-- The point of `E` of a point of its Montgomery model: `∞ ↦ (0, 1)`,
`(X, Y) ↦ (B X / Y, (X - B) / (X + B))`. -/
private noncomputable def ofMontgomery : E.toMontgomery.Point → E.Point
  | .zero => ⟨0, 1, E.equation_zero_one⟩
  | .some X Y h => ⟨𝔹 * X / Y, (X - 𝔹) / (X + 𝔹), equation_ofMontgomery h.1⟩

/-- The Weierstrass coordinate `X = B (1 + y) / (1 - y)` of the image of a point. -/
private noncomputable def monX (P : E.Point) : F := 𝔹 * (1 + P.y) / (1 - P.y)

private theorem equation_monX (P : E.Point) (hy : P.y ≠ 1) :
    (model 𝔸 𝔹).toAffine.Equation (monX P) (𝔹 * monX P / P.x) := by
  have hy' : 1 - P.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  have hB := B_ne_zero (E := E)
  by_cases hx : P.x = 0
  · have hy1 : P.y = -1 :=
      (sq_eq_one_iff.mp ((x_eq_zero_iff_y_sq_eq_one P.equation).mp hx)).resolve_left hy
    rw [hx, div_zero, monX, hy1]
    simp [Affine.equation_iff]
  · rw [equation_iff', monX]
    have hE := P.equation
    rw [Equation, a_eq, d_eq] at hE
    rw [← sub_eq_zero]
    refine (mul_eq_zero.mp (?_ : _ * (P.x ^ 2 * (1 - P.y) ^ 3) = 0)).resolve_right
      (by apply_rules [mul_ne_zero, pow_ne_zero])
    linear_combination (norm := (field_simp; ring)) (-𝔹 ^ 4 * (1 + P.y)) * hE

open scoped Classical in
/-- The point of the Montgomery model of a point of `E`: `∞` if `y = 1`, otherwise
`(X, Y) = (B (1 + y) / (1 - y), B X / x)`. -/
private noncomputable def toMontgomeryFun (P : E.Point) : E.toMontgomery.Point :=
  if hy : P.y = 1 then 0
  else .some (monX P) (𝔹 * monX P / P.x)
    (Affine.equation_iff_nonsingular.mp (equation_monX P hy))

private theorem ofMontgomery_toMontgomeryFun (P : E.Point) :
    ofMontgomery (toMontgomeryFun P) = P := by
  have hB := B_ne_zero (E := E)
  have h2 := IsComplete.two_ne_zero (E := E)
  unfold toMontgomeryFun
  split_ifs with hy
  · exact Point.ext ((x_eq_zero_iff_y_sq_eq_one P.equation).mpr (by simp [hy])).symm hy.symm
  · have hy' : 1 - P.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
    ext
    · change 𝔹 * monX P / (𝔹 * monX P / P.x) = P.x
      by_cases hx : P.x = 0
      · rw [hx, div_zero, div_zero]
      · have hy1 : 1 + P.y ≠ 0 := fun h => hx <| (x_eq_zero_iff_y_sq_eq_one P.equation).mpr
          (by rw [show P.y = -1 by linear_combination h]; norm_num)
        have : monX P ≠ 0 := div_ne_zero (mul_ne_zero hB hy1) hy'
        field_simp
    · change (monX P - 𝔹) / (monX P + 𝔹) = P.y
      have e1 : monX P + 𝔹 = 2 * 𝔹 / (1 - P.y) := by rw [monX]; field_simp; ring
      rw [div_eq_iff (by rw [e1]; exact div_ne_zero (mul_ne_zero h2 hB) hy'), e1, monX]
      field_simp
      ring

private theorem toMontgomeryFun_ofMontgomery (S : E.toMontgomery.Point) :
    toMontgomeryFun (ofMontgomery S) = S := by
  have hB := B_ne_zero (E := E)
  have h2 := IsComplete.two_ne_zero (E := E)
  rcases S with _ | ⟨X, Y, h⟩
  · simp [toMontgomeryFun, ofMontgomery, Affine.Point.zero_def]
  · have hb : X + 𝔹 ≠ 0 := x_add_B_ne_zero h.1
    have hy : (X - 𝔹) / (X + 𝔹) ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq hb]
      intro h'
      exact mul_ne_zero h2 hB (by linear_combination -h')
    have hX : monX (ofMontgomery (.some X Y h)) = X := by
      change 𝔹 * (1 + (X - 𝔹) / (X + 𝔹)) / (1 - (X - 𝔹) / (X + 𝔹)) = X
      have e : 1 - (X - 𝔹) / (X + 𝔹) = 2 * 𝔹 / (X + 𝔹) := by field_simp; ring
      rw [e, div_eq_iff (div_ne_zero (mul_ne_zero h2 hB) hb)]
      field_simp
      ring
    rw [toMontgomeryFun, dite_eq_right_of_eq_false (eq_false
      (show (ofMontgomery (E := E) (.some X Y h)).y ≠ 1 from hy)),
      Affine.Point.some.injEq]
    refine ⟨hX, ?_⟩
    rw [hX]
    change 𝔹 * X / (𝔹 * X / Y) = Y
    by_cases hY : Y = 0
    · rw [hY, div_zero, div_zero]
    · have hX0 : X ≠ 0 := by rintro rfl; exact hY (by simpa using equation_iff'.mp h.1)
      field_simp

/-- The bijection between the points of `E` and those of its Montgomery model. -/
noncomputable def equivMontgomery : E.Point ≃ E.toMontgomery.Point where
  toFun := toMontgomeryFun
  invFun := ofMontgomery
  left_inv := ofMontgomery_toMontgomeryFun
  right_inv := toMontgomeryFun_ofMontgomery

/-! ### The addition formula is the group law -/

/-- The Edwards point of an affine Montgomery point is the formula sum of `P` and `Q`, given the
cross-multiplied identities. -/
private theorem ofMontgomery_some_eq {X₃ Y₃ : F} (h₃ : (model 𝔸 𝔹).toAffine.Nonsingular X₃ Y₃)
    (P Q : E.Point)
    (h : (X₃ - 𝔹) * (1 - E.d * P.x * Q.x * P.y * Q.y) =
      (X₃ + 𝔹) * (P.y * Q.y - E.a * P.x * Q.x) ∧
      𝔹 * X₃ * (1 + E.d * P.x * Q.x * P.y * Q.y) = Y₃ * (P.x * Q.y + Q.x * P.y)) :
    ofMontgomery (.some X₃ Y₃ h₃) = ⟨addX P Q, addY P Q, equation_addX_addY P Q⟩ := by
  obtain ⟨hy, hx⟩ := h
  have hb := x_add_B_ne_zero h₃.1
  have hY : (X₃ - 𝔹) / (X₃ + 𝔹) = addY P Q := by
    rw [addY, div_eq_div_iff hb (addDen₂_ne_zero P Q), addDen₂]
    linear_combination hy
  ext
  · change 𝔹 * X₃ / Y₃ = addX P Q
    by_cases hY₃ : Y₃ = 0
    · have hX₃ := x_eq_zero_of_y_eq_zero h₃.1 hY₃
      rw [hY₃, div_zero, eq_comm]
      refine (x_eq_zero_iff_y_sq_eq_one (equation_addX_addY P Q)).mpr ?_
      rw [← hY, hX₃, zero_sub, zero_add, neg_div_self B_ne_zero, neg_one_sq]
    · rw [addX, div_eq_div_iff hY₃ (addDen₁_ne_zero P Q), addDen₁]
      linear_combination hx
  · exact hY

omit [E.IsComplete] in
private theorem addX_eq (X₁ X₂ ℓ : F) :
    (model 𝔸 𝔹).toAffine.addX X₁ X₂ ℓ = ℓ ^ 2 - 𝔸 * 𝔹 - X₁ - X₂ := by
  simp [Affine.addX]

omit [E.IsComplete] in
private theorem addY_eq (X₁ X₂ Y₁ ℓ : F) :
    (model 𝔸 𝔹).toAffine.addY X₁ X₂ Y₁ ℓ =
      -(ℓ * ((model 𝔸 𝔹).toAffine.addX X₁ X₂ ℓ - X₁) + Y₁) := by
  simp [Affine.addY, Affine.negY, Affine.negAddY]

omit [E.IsComplete] in
private theorem addX_comm (P Q : E.Point) : addX P Q = addX Q P := by
  unfold addX addDen₁; ring

omit [E.IsComplete] in
private theorem addY_comm (P Q : E.Point) : addY P Q = addY Q P := by
  unfold addY addDen₂; ring

/-- The sum of `P` and `(-x, y)` is `(0, 1)`. -/
private theorem addX_addY_of_neg {P Q : E.Point} (hx : Q.x = -P.x) (hy : Q.y = P.y) :
    addX P Q = 0 ∧ addY P Q = 1 := by
  refine ⟨?_, ?_⟩
  · rw [addX, hx, hy, neg_mul, mul_comm, add_neg_cancel, zero_div]
  · rw [addY, div_eq_one_iff_eq (addDen₂_ne_zero P Q), addDen₂, hx, hy]
    have h := P.equation
    rw [Equation] at h
    linear_combination h

private theorem ofMontgomery_zero : ofMontgomery (0 : E.toMontgomery.Point) =
    ⟨0, 1, E.equation_zero_one⟩ := rfl

private theorem ofMontgomery_add_zero (P : E.Point) :
    ⟨addX P ⟨0, 1, E.equation_zero_one⟩, addY P ⟨0, 1, E.equation_zero_one⟩,
      equation_addX_addY _ _⟩ = P := by
  ext <;> simp [addX, addY, addDen₁, addDen₂]

section

variable [DecidableEq F]

omit [E.IsComplete] in
private theorem slope_eq {X₁ X₂ Y₁ Y₂ : F} (hX : X₁ ≠ X₂) :
    (model 𝔸 𝔹).toAffine.slope X₁ X₂ Y₁ Y₂ = (Y₁ - Y₂) / (X₁ - X₂) :=
  Affine.slope_of_X_ne hX

/-- The image of `S + T` for affine `S, T` with `T` not of order two. -/
private theorem ofMontgomery_some_add_some {X₁ Y₁ X₂ Y₂ : F}
    (h₁ : (model 𝔸 𝔹).toAffine.Nonsingular X₁ Y₁) (h₂ : (model 𝔸 𝔹).toAffine.Nonsingular X₂ Y₂)
    (hY : Y₂ = 0 → Y₁ = 0) :
    ofMontgomery (.some _ _ h₁ + .some _ _ h₂) =
      ⟨addX (ofMontgomery (.some _ _ h₁)) (ofMontgomery (.some _ _ h₂)),
        addY (ofMontgomery (.some _ _ h₁)) (ofMontgomery (.some _ _ h₂)),
        equation_addX_addY _ _⟩ := by
  have hB := B_ne_zero (E := E)
  have h2 := IsComplete.two_ne_zero (E := E)
  have hb₁ := x_add_B_ne_zero h₁.1
  have hb₂ := x_add_B_ne_zero h₂.1
  have e₁ := equation_iff'.mp h₁.1
  have e₂ := equation_iff'.mp h₂.1
  have hnegY : ∀ X Y : F, (model 𝔸 𝔹).toAffine.negY X Y = -Y := fun X Y => by
    simp [Affine.negY]
  by_cases hxy : X₁ = X₂ ∧ Y₁ = (model 𝔸 𝔹).toAffine.negY X₂ Y₂
  · obtain ⟨rfl, hY⟩ := hxy
    rw [hnegY] at hY
    subst hY
    rw [Affine.Point.add_of_Y_eq rfl (hnegY _ _).symm, ofMontgomery_zero]
    obtain ⟨hx, hy⟩ := addX_addY_of_neg (P := ofMontgomery (.some _ _ h₁))
      (Q := ofMontgomery (.some _ _ h₂)) (by
        change 𝔹 * X₁ / Y₂ = -(𝔹 * X₁ / -Y₂)
        rw [div_neg, neg_neg]) rfl
    exact Point.ext hx.symm hy.symm
  have hY₂ : Y₂ ≠ 0 := fun h0 => hxy
    ⟨by rw [x_eq_zero_of_y_eq_zero h₁.1 (hY h0), x_eq_zero_of_y_eq_zero h₂.1 h0],
      by rw [hnegY, hY h0, h0, neg_zero]⟩
  rw [Affine.Point.add_some hxy]
  apply ofMontgomery_some_eq
  by_cases hX : X₁ = X₂
  · have hY : Y₁ = Y₂ := Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hX (fun h => hxy ⟨hX, h⟩)
    subst hX hY
    exact cert_tangent h2 a_eq d_eq e₁ hY₂ hb₁ rfl rfl
      (by rw [Affine.slope_of_Y_ne rfl (fun h => hxy ⟨rfl, h⟩), hnegY]; simp; ring)
      (addX_eq _ _ _) (addY_eq _ _ _ _)
  by_cases hY₁ : Y₁ = 0
  · have hX₁ := x_eq_zero_of_y_eq_zero h₁.1 hY₁
    subst hX₁ hY₁
    have hx : (ofMontgomery (E := E) (.some _ _ h₁)).x = 0 := div_zero _
    have hy : (ofMontgomery (E := E) (.some _ _ h₁)).y = -1 := by
      change (0 - 𝔹) / (0 + 𝔹) = -1
      rw [zero_sub, zero_add, neg_div_self hB]
    rw [hx, hy]
    exact cert_twoTorsion a_eq d_eq e₂ hY₂ hb₂ rfl rfl (sub_ne_zero.mpr hX)
      (slope_eq hX) (addX_eq _ _ _) (addY_eq _ _ _ _)
  exact cert_chord a_eq d_eq e₁ hY₁ hb₁ rfl rfl e₂ hY₂ hb₂ rfl rfl (sub_ne_zero.mpr hX)
    (slope_eq hX) (addX_eq _ _ _) (addY_eq _ _ _ _)

/-- The addition formula is the image of the group law of the Montgomery model. -/
private theorem ofMontgomery_add (S T : E.toMontgomery.Point) :
    ofMontgomery (S + T) = ⟨addX (ofMontgomery S) (ofMontgomery T),
      addY (ofMontgomery S) (ofMontgomery T), equation_addX_addY _ _⟩ := by
  rcases S with _ | ⟨X₁, Y₁, h₁⟩
  · rw [← Affine.Point.zero_def, zero_add, ofMontgomery_zero]
    conv_lhs => rw [← ofMontgomery_add_zero (ofMontgomery T)]
    ext <;> simp only [addX_comm, addY_comm]
  rcases T with _ | ⟨X₂, Y₂, h₂⟩
  · rw [← Affine.Point.zero_def, add_zero, ofMontgomery_zero, ofMontgomery_add_zero]
  by_cases hY : Y₂ = 0 → Y₁ = 0
  · exact ofMontgomery_some_add_some h₁ h₂ hY
  · rw [add_comm, ofMontgomery_some_add_some h₂ h₁ fun _ => (not_imp.mp hY).1]
    ext <;> simp only [addX_comm, addY_comm]

end

/-! ### The group -/

/-- The group law on the points of a complete `E`, transported from its Montgomery model. It is
the addition formula (`add_x`, `add_y`). -/
noncomputable instance instAddCommGroupPoint : AddCommGroup E.Point := by
  classical exact (equivMontgomery (E := E)).addCommGroup

/-! ### The group law in coordinates -/

private theorem add_eq_mk (P Q : E.Point) :
    P + Q = ⟨addX P Q, addY P Q, equation_addX_addY P Q⟩ := by
  classical
  rw [Equiv.add_def]
  change ofMontgomery (toMontgomeryFun P + toMontgomeryFun Q) = _
  rw [ofMontgomery_add, ofMontgomery_toMontgomeryFun, ofMontgomery_toMontgomeryFun]

/-- **The group law in coordinates**: the sum of `P` and `Q` is given by the addition formula
`((x₁ y₂ + x₂ y₁) / (1 + d x₁ x₂ y₁ y₂), (y₁ y₂ - a x₁ x₂) / (1 - d x₁ x₂ y₁ y₂))`. -/
@[simp] theorem add_x (P Q : E.Point) : (P + Q).x = addX P Q := by rw [add_eq_mk]

@[simp] theorem add_y (P Q : E.Point) : (P + Q).y = addY P Q := by rw [add_eq_mk]

/-- The identity is `(0, 1)`. -/
theorem zero_eq_mk : (0 : E.Point) = ⟨0, 1, E.equation_zero_one⟩ := by
  rw [Equiv.zero_def]
  rfl

@[simp] theorem zero_x : (0 : E.Point).x = 0 := by rw [zero_eq_mk]

@[simp] theorem zero_y : (0 : E.Point).y = 1 := by rw [zero_eq_mk]

/-- `(0, 1)` is the only point with `y = 1`. -/
theorem eq_zero_iff_y_eq_one {P : E.Point} : P = 0 ↔ P.y = 1 :=
  ⟨fun h => h ▸ zero_y, fun h => Point.ext
    (((x_eq_zero_iff_y_sq_eq_one P.equation).mpr (by simp [h])).trans zero_x.symm)
    (h.trans zero_y.symm)⟩

/-- Negation is `(x, y) ↦ (-x, y)`. -/
private theorem neg_eq_mk (P : E.Point) : -P = ⟨-P.x, P.y, equation_neg P.equation⟩ := by
  refine neg_eq_of_add_eq_zero_right ?_
  rw [add_eq_mk, zero_eq_mk]
  obtain ⟨hx, hy⟩ := addX_addY_of_neg (P := P) (Q := ⟨-P.x, P.y, equation_neg P.equation⟩) rfl rfl
  exact Point.ext hx hy

@[simp] theorem neg_x (P : E.Point) : (-P).x = -P.x := by rw [neg_eq_mk]

@[simp] theorem neg_y (P : E.Point) : (-P).y = P.y := by rw [neg_eq_mk]

/-- The `2`-torsion of a complete model is `{(0, 1), (0, -1)}`: `2 • P = 0` exactly when
`x = 0`. -/
theorem two_nsmul_eq_zero_iff (P : E.Point) : 2 • P = 0 ↔ P.x = 0 := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.ext_iff, neg_x, neg_y, and_iff_left rfl,
    eq_neg_iff_add_eq_zero, ← two_mul, mul_eq_zero, or_iff_right (IsComplete.two_ne_zero E)]

/-! ### The isomorphism with the Montgomery model -/

variable [DecidableEq F]

variable (E) in
/-- The points of `E` are the points of its Montgomery model, as groups:
`(x, y) ↦ (u, v) = ((1 + y) / (1 - y), u / x)`, `(0, 1) ↦ ∞` (`u_toMontgomeryEquiv`,
`v_toMontgomeryEquiv`). -/
noncomputable def toMontgomeryEquiv : E.Point ≃+ E.toMontgomery.Point where
  toEquiv := equivMontgomery
  map_add' P Q := by
    obtain rfl : ‹DecidableEq F› = fun a b => Classical.propDecidable (a = b) :=
      Subsingleton.elim _ _
    exact equivMontgomery.apply_symm_apply _

private theorem toMontgomeryEquiv_apply (P : E.Point) :
    E.toMontgomeryEquiv P = toMontgomeryFun P := rfl

private theorem toMontgomeryEquiv_symm_apply (S : E.toMontgomery.Point) :
    E.toMontgomeryEquiv.symm S = ofMontgomery S := rfl

@[simp] theorem u_toMontgomeryEquiv (P : E.Point) :
    (E.toMontgomeryEquiv P).u = (1 + P.y) / (1 - P.y) := by
  rw [toMontgomeryEquiv_apply, toMontgomeryFun]
  split_ifs with hy
  · rw [MontgomeryModel.Point.u_zero, hy, sub_self, div_zero]
  · rw [MontgomeryModel.Point.u_some, monX, mul_div_assoc, mul_div_cancel_left₀ _ B_ne_zero]

@[simp] theorem v_toMontgomeryEquiv (P : E.Point) :
    (E.toMontgomeryEquiv P).v = (1 + P.y) / ((1 - P.y) * P.x) := by
  rw [toMontgomeryEquiv_apply, toMontgomeryFun]
  split_ifs with hy
  · rw [MontgomeryModel.Point.v_zero, hy, sub_self, zero_mul, div_zero]
  rw [MontgomeryModel.Point.v_some, monX]
  have hB := B_ne_zero (E := E)
  have hy' : 1 - P.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  by_cases hx : P.x = 0
  · simp [hx]
  · field_simp

/-- `(0, -1)` goes to the point `(0, 0)` of order two. -/
theorem toMontgomeryEquiv_of_y_eq_neg_one {P : E.Point} (h : P.y = -1) :
    E.toMontgomeryEquiv P = E.toMontgomery.point E.toMontgomery.equation_zero_zero := by
  have hP : P ≠ 0 := fun h0 => IsComplete.two_ne_zero E <| by
    rw [eq_zero_iff_y_eq_one.mp h0] at h; linear_combination h
  refine (MontgomeryModel.Point.u_eq_zero_iff.mp ?_).resolve_left
    ((map_ne_zero_iff _ E.toMontgomeryEquiv.injective).mpr hP)
  rw [u_toMontgomeryEquiv, h, add_neg_cancel, zero_div]

@[simp] theorem toMontgomeryEquiv_symm_x (Q : E.toMontgomery.Point) :
    (E.toMontgomeryEquiv.symm Q).x = Q.u / Q.v := by
  rw [toMontgomeryEquiv_symm_apply]
  rcases Q with _ | ⟨X, Y, h⟩
  · exact (div_zero (0 : F)).symm
  · have hB := B_ne_zero (E := E)
    change 𝔹 * X / Y = _
    rw [MontgomeryModel.Point.u_some, MontgomeryModel.Point.v_some]
    rcases eq_or_ne Y 0 with rfl | hY
    · simp
    · field_simp

theorem toMontgomeryEquiv_symm_y (Q : E.toMontgomery.Point) (hQ : Q ≠ 0) :
    (E.toMontgomeryEquiv.symm Q).y = (Q.u - 1) / (Q.u + 1) := by
  rw [toMontgomeryEquiv_symm_apply]
  rcases Q with _ | ⟨X, Y, h⟩
  · exact absurd rfl hQ
  · have hB := B_ne_zero (E := E)
    change (X - 𝔹) / (X + 𝔹) = _
    rw [MontgomeryModel.Point.u_some, div_sub_one hB, div_add_one hB, div_div_div_cancel_right₀ hB]

end TwistedEdwardsModel
