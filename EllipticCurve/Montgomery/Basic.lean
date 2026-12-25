/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BAIF
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Montgomery.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Montgomery models

A Montgomery model `M = (A, B)` over a field `F` is the equation `B v² = u³ + A u² + u`
(`MontgomeryModel.Equation`). Its points are those of Tau Ceti's monic model
`TauCeti.Montgomery.model A B`, the Weierstrass curve `y² = x³ + A B x² + B² x` reached by
`x = B u`, `y = B² v`, with Mathlib's group law: `M.Point` is
`(TauCeti.Montgomery.model M.A M.B).toAffine.Point`. The Montgomery coordinates of a point are
`Point.u = x / B` and `Point.v = y / B²` (`0` at infinity).

* `M.IsNonsingular`: `2 ≠ 0`, `B ≠ 0`, `A² ≠ 4`, i.e. the monic model is elliptic.
* `M.twist c`: the quadratic twist `B c v² = u³ + A u² + u`.
* `rescaleEquiv`: the models `(A, B)` and `(A, B')` with `B = B' c²` have isomorphic groups,
  by `(u, v) ↦ (u, c v)`. -/

public section

universe u

/-- A Montgomery model `B v² = u³ + A u² + u` over `F`: the coefficients of the equation. -/
structure MontgomeryModel (F : Type u) [Field F] where
  /-- The coefficient of `u²`. -/
  A : F
  /-- The coefficient of `v²`. -/
  B : F

namespace MontgomeryModel

open WeierstrassCurve TauCeti.Montgomery

variable {F : Type u} [Field F] (M : MontgomeryModel F)

/-- The defining equation `B v² = u³ + A u² + u` of the model. -/
@[expose] def Equation (u v : F) : Prop :=
  M.B * v ^ 2 = u ^ 3 + M.A * u ^ 2 + u

/-- The right-hand side `u³ + A u² + u` of the equation. -/
@[expose] def rhs (u : F) : F :=
  u ^ 3 + M.A * u ^ 2 + u

/-- Nonsingularity of the model: `2 ≠ 0`, `B ≠ 0` and `A² ≠ 4`; equivalently its monic model
is elliptic (`TauCeti.Montgomery.isElliptic_model_iff_ne_zero`). -/
class IsNonsingular : Prop where
  two_ne_zero : (2 : F) ≠ 0
  B_ne_zero : M.B ≠ 0
  A_sq_ne_four : M.A ^ 2 ≠ 4

instance instIsEllipticModel [M.IsNonsingular] : (model M.A M.B).IsElliptic :=
  isElliptic_model_iff_ne_zero.mpr
    ⟨IsNonsingular.two_ne_zero (M := M), IsNonsingular.B_ne_zero, IsNonsingular.A_sq_ne_four⟩

/-- The points of `M`: the points of the monic model `y² = x³ + A B x² + B² x` (`x = B u`,
`y = B² v`), with Mathlib's group law. -/
abbrev Point : Type u :=
  (model M.A M.B).toAffine.Point

namespace Point

variable {M}

/-- The `u`-coordinate `x / B` of a point, with `∞ ↦ 0` (the x-only convention). -/
@[expose] def u : M.Point → F
  | .zero => 0
  | .some x _ _ => x / M.B

/-- The `v`-coordinate `y / B²` of a point, with `∞ ↦ 0`. -/
@[expose] def v : M.Point → F
  | .zero => 0
  | .some _ y _ => y / M.B ^ 2

@[simp] theorem u_zero : (0 : M.Point).u = 0 := rfl

@[simp] theorem v_zero : (0 : M.Point).v = 0 := rfl

@[simp] theorem u_some {x y : F} (h : (model M.A M.B).toAffine.Nonsingular x y) :
    Point.u (M := M) (.some x y h) = x / M.B := rfl

@[simp] theorem v_some {x y : F} (h : (model M.A M.B).toAffine.Nonsingular x y) :
    Point.v (M := M) (.some x y h) = y / M.B ^ 2 := rfl

@[simp] theorem u_neg (P : M.Point) : (-P).u = P.u := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

@[simp] theorem v_neg (P : M.Point) : (-P).v = -P.v := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [← Affine.Point.zero_def]
  · simp only [Affine.Point.neg_some, Affine.negY]
    simp [v, neg_div]

/-- The Montgomery coordinates of an affine point are on the model. -/
theorem equation_u_v [M.IsNonsingular] {x y : F} (h : (model M.A M.B).toAffine.Nonsingular x y) :
    M.Equation (MontgomeryModel.Point.u (M := M) (.some x y h))
      (MontgomeryModel.Point.v (M := M) (.some x y h)) := by
  have hB : M.B ≠ 0 := IsNonsingular.B_ne_zero
  have := h.1
  rw [u_some, v_some, Equation, ← equation_model_iff hB, mul_div_cancel₀ _ hB,
    mul_div_cancel₀ _ (pow_ne_zero 2 hB)]
  exact this

end Point

/-- The affine point of `M` with Montgomery coordinates `(u, v)`. -/
@[expose] noncomputable def point [M.IsNonsingular] {u v : F} (h : M.Equation u v) : M.Point :=
  .some (M.B * u) (M.B ^ 2 * v) (Affine.equation_iff_nonsingular.mp
    ((equation_model_iff IsNonsingular.B_ne_zero u v).mpr h))

variable {M} in
@[simp] theorem u_point [M.IsNonsingular] {u v : F} (h : M.Equation u v) : (M.point h).u = u :=
  mul_div_cancel_left₀ u IsNonsingular.B_ne_zero

variable {M} in
@[simp] theorem v_point [M.IsNonsingular] {u v : F} (h : M.Equation u v) : (M.point h).v = v :=
  mul_div_cancel_left₀ v (pow_ne_zero 2 IsNonsingular.B_ne_zero)

variable {M} in
/-- Every point is `0` or `M.point h` for its Montgomery coordinates. -/
theorem Point.cases [M.IsNonsingular] (P : M.Point) :
    P = 0 ∨ ∃ h : M.Equation P.u P.v, P = M.point h := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact .inl rfl
  · refine .inr ⟨Point.equation_u_v hxy, ?_⟩
    have hB : M.B ≠ 0 := IsNonsingular.B_ne_zero
    simp only [point, Point.u_some, Point.v_some, Affine.Point.some.injEq]
    exact ⟨(mul_div_cancel₀ x hB).symm, (mul_div_cancel₀ y (pow_ne_zero 2 hB)).symm⟩

variable {M} in
/-- A point is determined by its Montgomery coordinates, apart from `∞` and `(0, 0)`, which both
have coordinates `(0, 0)`. -/
theorem Point.u_eq_zero_iff [M.IsNonsingular] {P : M.Point} :
    P.u = 0 ↔ P = 0 ∨ P = twoTorsionPoint M.A (IsNonsingular.B_ne_zero (M := M)) := by
  have hB : M.B ≠ 0 := IsNonsingular.B_ne_zero
  rcases P with _ | ⟨x, y, h⟩
  · simp [← Affine.Point.zero_def]
  · rw [some_eq_twoTorsionPoint_iff hB h, u_some, div_eq_zero_iff]
    simp [hB, (Affine.Point.some_ne_zero h)]

/-! ### Twists -/

/-- The quadratic twist of `M` by `c`: the model `B c v² = u³ + A u² + u`. -/
@[expose] def twist (c : F) : MontgomeryModel F :=
  ⟨M.A, M.B * c⟩

@[simp] theorem twist_A (c : F) : (M.twist c).A = M.A := rfl

@[simp] theorem twist_B (c : F) : (M.twist c).B = M.B * c := rfl

/-- The twist of a nonsingular model by `c ≠ 0` is nonsingular. -/
theorem isNonsingular_twist [M.IsNonsingular] {c : F} (hc : c ≠ 0) :
    (M.twist c).IsNonsingular where
  two_ne_zero := IsNonsingular.two_ne_zero (M := M)
  B_ne_zero := mul_ne_zero IsNonsingular.B_ne_zero hc
  A_sq_ne_four := IsNonsingular.A_sq_ne_four (M := M)

/-! ### Rescaling -/

section Rescale

variable (M M' : MontgomeryModel F) (hA : M'.A = M.A) (c : F) (hc : c ≠ 0)
  (hB : M'.B * c ^ 2 = M.B)

/-- The change of variables `(x, y) ↦ (c² x, c³ y)` of monic models. -/
private def rescaleChange : VariableChange F :=
  ⟨Units.mk0 c hc, 0, 0, 0⟩

include hA hB in
private theorem rescaleChange_smul :
    rescaleChange c hc • model M.A M.B = model M'.A M'.B := by
  rw [hA, ← hB]
  ext <;> simp [rescaleChange, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆] <;> field_simp

variable [DecidableEq F]

/-- **Rescaling**: the models `(A, B)` and `(A, B')` with `B = B' c²` have isomorphic groups,
by `(u, v) ↦ (u, c v)` (`u_rescaleEquiv`, `v_rescaleEquiv`). -/
noncomputable def rescaleEquiv : M.Point ≃+ M'.Point :=
  ((Affine.Point.addEquivVariableChange (model M.A M.B) (rescaleChange c hc)).symm.trans
    (AddEquiv.cast (M := fun W : WeierstrassCurve F ↦ W.toAffine.Point)
      (rescaleChange_smul M M' hA c hc hB)))

variable {M M' hA c hc hB}

@[simp] theorem rescaleEquiv_zero : rescaleEquiv M M' hA c hc hB 0 = 0 :=
  map_zero _

/-- On the monic models, rescaling is `(x, y) ↦ (x / c², y / c³)`. -/
theorem rescaleEquiv_some {x y : F} (h : (model M.A M.B).toAffine.Nonsingular x y) :
    ∃ h', rescaleEquiv M M' hA c hc hB (.some x y h) = .some (x / c ^ 2) (y / c ^ 3) h' := by
  have key : ∀ {W : WeierstrassCurve.Affine F} {a b a' b' : F} (h : W.Nonsingular a b),
      a = a' → b = b' → ∃ h', (Affine.Point.some a b h : W.Point) = .some a' b' h' := by
    rintro _ _ _ _ _ h rfl rfl; exact ⟨h, rfl⟩
  simp only [rescaleEquiv, AddEquiv.trans_apply, Affine.Point.coe_addEquivVariableChange_symm,
    Affine.Point.equivVariableChange_symm_some, AddEquiv.cast_apply]
  rw [Affine.Point.cast_some]
  · exact key _ (by simp [rescaleChange, VariableChange.inv_def, div_eq_mul_inv, mul_comm])
      (by simp [rescaleChange, VariableChange.inv_def, div_eq_mul_inv, mul_comm])
  · exact rescaleChange_smul M M' hA c hc hB

theorem u_rescaleEquiv (P : M.Point) : Point.u (rescaleEquiv M M' hA c hc hB P) = P.u := by
  rcases P with _ | ⟨x, y, h⟩
  · exact congrArg Point.u (rescaleEquiv_zero (hA := hA) (hB := hB))
  · obtain ⟨h', e⟩ := rescaleEquiv_some (hA := hA) (hB := hB) (hc := hc) h
    rw [e, Point.u_some, Point.u_some, ← hB]
    field_simp

theorem v_rescaleEquiv (P : M.Point) : Point.v (rescaleEquiv M M' hA c hc hB P) = c * P.v := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [show (Affine.Point.zero : M.Point) = 0 from rfl, rescaleEquiv_zero]; simp
  · obtain ⟨h', e⟩ := rescaleEquiv_some (hA := hA) (hB := hB) (hc := hc) h
    rw [e, Point.v_some, Point.v_some, ← hB]
    field_simp

theorem u_rescaleEquiv_symm (Q : M'.Point) : ((rescaleEquiv M M' hA c hc hB).symm Q).u = Q.u := by
  conv_rhs => rw [← (rescaleEquiv M M' hA c hc hB).apply_symm_apply Q]
  rw [u_rescaleEquiv]

theorem v_rescaleEquiv_symm (Q : M'.Point) :
    ((rescaleEquiv M M' hA c hc hB).symm Q).v = Q.v / c := by
  conv_rhs => rw [← (rescaleEquiv M M' hA c hc hB).apply_symm_apply Q]
  rw [v_rescaleEquiv, mul_div_cancel_left₀ _ hc]

end Rescale

/-! ### The 2-descent map `Q ↦ B u(Q)` modulo squares

`B u = x` is the Weierstrass `x`-coordinate, and for three collinear affine points of the monic
model `x₁ x₂ x₃` is the square of the intercept of the line (Vieta). So `B u` modulo squares is
additive: the doubles, and the sums of points with `B u` a square, have `B u` a square. -/

section Descent

variable {M} [M.IsNonsingular] [DecidableEq F]

omit [DecidableEq F] in
private theorem B_mul_u_some {x y : F} (h : (model M.A M.B).toAffine.Nonsingular x y) :
    M.B * Point.u (M := M) (.some x y h) = x :=
  mul_div_cancel₀ x IsNonsingular.B_ne_zero

omit [M.IsNonsingular] [DecidableEq F] in
private theorem equation_iff' {x y : F} :
    (model M.A M.B).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + M.A * M.B * x ^ 2 + M.B ^ 2 * x := by
  rw [Affine.equation_iff]; simp

omit [M.IsNonsingular] [DecidableEq F] in
private theorem negY_eq (x y : F) : (model M.A M.B).toAffine.negY x y = -y := by
  simp [Affine.negY]

omit [M.IsNonsingular] [DecidableEq F] in
private theorem addX_eq (x₁ x₂ ℓ : F) :
    (model M.A M.B).toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - M.A * M.B - x₁ - x₂ := by
  simp [Affine.addX]

omit [M.IsNonsingular] in
/-- Vieta: `x₁ x₂ x₃ = (y₁ - ℓ x₁)²` for the third point `x₃` of the line through two affine
points. -/
private theorem x_mul_x_mul_addX {x₁ y₁ x₂ y₂ : F}
    (h₁ : (model M.A M.B).toAffine.Equation x₁ y₁) (h₂ : (model M.A M.B).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (model M.A M.B).toAffine.negY x₂ y₂)) :
    x₁ * x₂ * (model M.A M.B).toAffine.addX x₁ x₂ ((model M.A M.B).toAffine.slope x₁ x₂ y₁ y₂) =
      (y₁ - (model M.A M.B).toAffine.slope x₁ x₂ y₁ y₂ * x₁) ^ 2 := by
  have e₁ := equation_iff'.mp h₁
  have e₂ := equation_iff'.mp h₂
  set ℓ := (model M.A M.B).toAffine.slope x₁ x₂ y₁ y₂ with hℓ
  rw [addX_eq]
  by_cases hx : x₁ = x₂
  · have hy : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁ h₂ hx fun h => hxy ⟨hx, h⟩
    subst hx hy
    have hy' : y₁ - (model M.A M.B).toAffine.negY x₁ y₁ ≠ 0 :=
      sub_ne_zero.mpr fun h => hxy ⟨rfl, h⟩
    have hl : ℓ * (2 * y₁) = 3 * x₁ ^ 2 + 2 * (M.A * M.B) * x₁ + M.B ^ 2 := by
      rw [hℓ, Affine.slope_of_Y_ne rfl fun h => hxy ⟨rfl, h⟩, div_mul_eq_mul_div,
        div_eq_iff hy', negY_eq]
      simp only [model_a₁, model_a₂, model_a₄, zero_mul, sub_zero]
      ring
    linear_combination x₁ * hl - e₁
  · have hl : ℓ * (x₁ - x₂) = y₁ - y₂ := by
      rw [hℓ, Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
    apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
    linear_combination (-x₁ ^ 2 * ℓ + x₁ * x₂ * ℓ + x₁ * y₁ + x₁ * y₂) * hl + x₂ * e₁ - x₁ * e₂

omit [M.IsNonsingular] in
/-- Adding `(0, 0)` to an affine point `(x, y)` with `x ≠ 0` gives `x₃ = B² / x`. -/
private theorem x_mul_addX_zero {x y : F} (h : (model M.A M.B).toAffine.Equation x y)
    (hx : x ≠ 0) :
    x * (model M.A M.B).toAffine.addX 0 x ((model M.A M.B).toAffine.slope 0 x 0 y) = M.B ^ 2 := by
  have e := equation_iff'.mp h
  set ℓ := (model M.A M.B).toAffine.slope 0 x 0 y with hℓ
  have hl : ℓ * (0 - x) = 0 - y := by
    rw [hℓ, Affine.slope_of_X_ne (Ne.symm hx), div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hx))]
  rw [addX_eq]
  apply mul_right_cancel₀ hx
  linear_combination (-x * ℓ - y) * hl + e

omit [M.IsNonsingular] [DecidableEq F] in
private theorem y_eq_zero_of_x_eq_zero {x y : F} (h : (model M.A M.B).toAffine.Equation x y)
    (hx : x = 0) : y = 0 := by
  have e := equation_iff'.mp h
  subst hx
  exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (by linear_combination e)

/-- `B u(2 Q)` is a square: the doubles lie in the kernel of the 2-descent map. -/
theorem isSquare_B_mul_u_two_nsmul (Q : M.Point) : IsSquare (M.B * (2 • Q).u) := by
  rcases Q with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, smul_zero, Point.u_zero, mul_zero]
    exact .zero
  rw [two_nsmul]
  by_cases hy : y = (model M.A M.B).toAffine.negY x y
  · rw [Affine.Point.add_self_of_Y_eq hy, Point.u_zero, mul_zero]
    exact .zero
  have hxy : ¬(x = x ∧ y = (model M.A M.B).toAffine.negY x y) := fun h => hy h.2
  have hx : x ≠ 0 := fun hx => hy (by
    rw [negY_eq, y_eq_zero_of_x_eq_zero h.1 hx, neg_zero])
  rw [Affine.Point.add_some hxy, B_mul_u_some]
  have key := x_mul_x_mul_addX h.1 h.1 hxy
  rw [show (model M.A M.B).toAffine.addX x x _ = ((y - (model M.A M.B).toAffine.slope x x y y * x)
    / x) ^ 2 by rw [div_pow, eq_div_iff (pow_ne_zero 2 hx)]; linear_combination key]
  exact .sq _

/-- The 2-descent kernel is closed under addition: if `B u(Q₁)` and `B u(Q₂)` are squares then
so is `B u(Q₁ + Q₂)`. -/
theorem isSquare_B_mul_u_add {Q₁ Q₂ : M.Point} (hQ₁ : IsSquare (M.B * Q₁.u))
    (hQ₂ : IsSquare (M.B * Q₂.u)) : IsSquare (M.B * (Q₁ + Q₂).u) := by
  rcases Q₁ with _ | ⟨x₁, y₁, h₁⟩
  · rwa [← Affine.Point.zero_def, zero_add]
  rcases Q₂ with _ | ⟨x₂, y₂, h₂⟩
  · rwa [← Affine.Point.zero_def, add_zero]
  rw [B_mul_u_some] at hQ₁ hQ₂
  by_cases hxy : x₁ = x₂ ∧ y₁ = (model M.A M.B).toAffine.negY x₂ y₂
  · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2, Point.u_zero, mul_zero]
    exact .zero
  have hB : M.B ≠ 0 := IsNonsingular.B_ne_zero
  have both : ¬(x₁ = 0 ∧ x₂ = 0) := fun h => hxy ⟨h.1.trans h.2.symm, by
    rw [negY_eq, y_eq_zero_of_x_eq_zero h₁.1 h.1, y_eq_zero_of_x_eq_zero h₂.1 h.2, neg_zero]⟩
  by_cases hx₁ : x₁ = 0
  · have hx₂ : x₂ ≠ 0 := fun h => both ⟨hx₁, h⟩
    obtain rfl := hx₁
    obtain rfl := y_eq_zero_of_x_eq_zero h₁.1 rfl
    rw [Affine.Point.add_some hxy, B_mul_u_some]
    obtain ⟨r, hr⟩ := hQ₂
    have hr0 : r ≠ 0 := fun h => hx₂ (by rw [hr, h, mul_zero])
    have key := x_mul_addX_zero h₂.1 hx₂
    rw [show (model M.A M.B).toAffine.addX 0 x₂ _ = (M.B / r) ^ 2 by
      rw [div_pow, eq_div_iff (pow_ne_zero 2 hr0)]; linear_combination key - _ * hr]
    exact .sq _
  by_cases hx₂ : x₂ = 0
  · obtain rfl := hx₂
    obtain rfl := y_eq_zero_of_x_eq_zero h₂.1 rfl
    rw [add_comm, Affine.Point.add_some (fun h => hxy ⟨h.1.symm, by
      rw [negY_eq] at h ⊢; linear_combination h.2⟩), B_mul_u_some]
    obtain ⟨r, hr⟩ := hQ₁
    have hr0 : r ≠ 0 := fun h => hx₁ (by rw [hr, h, mul_zero])
    have key := x_mul_addX_zero h₁.1 hx₁
    rw [show (model M.A M.B).toAffine.addX 0 x₁ _ = (M.B / r) ^ 2 by
      rw [div_pow, eq_div_iff (pow_ne_zero 2 hr0)]; linear_combination key - _ * hr]
    exact .sq _
  rw [Affine.Point.add_some hxy, B_mul_u_some]
  obtain ⟨r₁, hr₁⟩ := hQ₁
  obtain ⟨r₂, hr₂⟩ := hQ₂
  have h0 : r₁ * r₂ ≠ 0 := mul_ne_zero (fun h => hx₁ (by rw [hr₁, h, mul_zero]))
    (fun h => hx₂ (by rw [hr₂, h, mul_zero]))
  have key := x_mul_x_mul_addX h₁.1 h₂.1 hxy
  set ℓ := (model M.A M.B).toAffine.slope x₁ x₂ y₁ y₂
  have hr : (r₁ * r₂) ^ 2 = x₁ * x₂ := by rw [hr₁, hr₂]; ring
  rw [show (model M.A M.B).toAffine.addX x₁ x₂ ℓ = ((y₁ - ℓ * x₁) / (r₁ * r₂)) ^ 2 by
      rw [div_pow, eq_div_iff (pow_ne_zero 2 h0), hr]
      linear_combination key]
  exact .sq _

end Descent

end MontgomeryModel
