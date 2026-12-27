/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BAIF
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Montgomery.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FinitePoint
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Collinear
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Montgomery models

A Montgomery model `M = (A, B)` over a field `F` is the equation `B v² = u³ + A u² + u`
(`MontgomeryModel.Equation`). Its points are those of Tau Ceti's monic model
`TauCeti.Montgomery.model A B`, the Weierstrass curve `y² = x³ + A B x² + B² x` reached by
`x = B u`, `y = B² v`, with Mathlib's group law: `M.Point` is
`(TauCeti.Montgomery.model M.A M.B).toAffine.Point`. The Montgomery coordinates of a point are
`Point.u = x / B` and `Point.v = y / B²` (`0` at infinity); conversely `M.point h` is the point
with Montgomery coordinates `(u, v)`, given `h : M.Equation u v`.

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

/-- The right-hand side `u³ + A u² + u` of the equation. -/
@[expose] def rhs (u : F) : F :=
  u ^ 3 + M.A * u ^ 2 + u

/-- The defining equation `B v² = u³ + A u² + u` of the model. -/
@[expose] def Equation (u v : F) : Prop :=
  M.B * v ^ 2 = M.rhs u

/-- The equation is decidable when equality in `F` is. -/
instance instDecidableEquation [DecidableEq F] (u v : F) : Decidable (M.Equation u v) :=
  inferInstanceAs (Decidable (_ = _))

/-- `(0, 0)` is on every model. -/
theorem equation_zero_zero : M.Equation 0 0 := by
  simp [Equation, rhs]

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
private theorem equation_u_v [M.IsNonsingular] {x y : F}
    (h : (model M.A M.B).toAffine.Nonsingular x y) :
    M.Equation (MontgomeryModel.Point.u (M := M) (.some x y h))
      (MontgomeryModel.Point.v (M := M) (.some x y h)) := by
  have hB : M.B ≠ 0 := IsNonsingular.B_ne_zero
  have := h.1
  rw [u_some, v_some, Equation, rhs, ← equation_model_iff hB, mul_div_cancel₀ _ hB,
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

/-- The point `(0, 0)` is Tau Ceti's distinguished point of order two of the monic model. -/
theorem point_zero_zero [M.IsNonsingular] :
    M.point M.equation_zero_zero = twoTorsionPoint M.A (IsNonsingular.B_ne_zero (M := M)) := by
  simp [point, twoTorsionPoint_def]

variable {M} in
/-- The points with `u = 0` are `∞` and `(0, 0)`. -/
theorem Point.u_eq_zero_iff [M.IsNonsingular] {P : M.Point} :
    P.u = 0 ↔ P = 0 ∨ P = M.point M.equation_zero_zero := by
  have hB : M.B ≠ 0 := IsNonsingular.B_ne_zero
  rcases P with _ | ⟨x, y, h⟩
  · simp [← Affine.Point.zero_def]
  · rw [point_zero_zero, some_eq_twoTorsionPoint_iff hB h, u_some, div_eq_zero_iff]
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

/-- On the monic models, rescaling is `(x, y) ↦ (x / c², y / c³)`. -/
private theorem rescaleEquiv_some {x y : F} (h : (model M.A M.B).toAffine.Nonsingular x y) :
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

/-- Rescaling in Montgomery coordinates: `(u, v) ↦ (u, c v)`. -/
theorem rescaleEquiv_point [M.IsNonsingular] [M'.IsNonsingular] {u v : F} (h : M.Equation u v)
    (h' : M'.Equation u (c * v)) : rescaleEquiv M M' hA c hc hB (M.point h) = M'.point h' := by
  obtain ⟨_, e⟩ := rescaleEquiv_some (hA := hA) (hB := hB) (hc := hc)
    (Affine.equation_iff_nonsingular.mp ((equation_model_iff IsNonsingular.B_ne_zero u v).mpr h))
  rw [point, e, point, Affine.Point.some.injEq, ← hB]
  constructor <;> field_simp

theorem u_rescaleEquiv (P : M.Point) : Point.u (rescaleEquiv M M' hA c hc hB P) = P.u := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [show (Affine.Point.zero : M.Point) = 0 from rfl, map_zero]; simp
  · obtain ⟨h', e⟩ := rescaleEquiv_some (hA := hA) (hB := hB) (hc := hc) h
    rw [e, Point.u_some, Point.u_some, ← hB]
    field_simp

theorem v_rescaleEquiv (P : M.Point) : Point.v (rescaleEquiv M M' hA c hc hB P) = c * P.v := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [show (Affine.Point.zero : M.Point) = 0 from rfl, map_zero]; simp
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

`B u = x` is the Weierstrass `x`-coordinate. For three affine points on a line `y = ℓ x + ν` of
the monic model, `x₁ x₂ x₃ = ν²` (Vieta), and translating by `(0, 0)` gives `x(Q + T) x(Q) = B²`;
so `B u` modulo squares is additive: the doubles, and the sums of points with `B u` a square, have
`B u` a square. -/

section Descent

variable {M} [M.IsNonsingular] [DecidableEq F]

omit [DecidableEq F] in
private theorem B_mul_u (P : M.Point) : M.B * P.u = P.xCoord := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [← Affine.Point.zero_def]
  · rw [Point.u_some, Affine.Point.xCoord_some, mul_div_cancel₀ x IsNonsingular.B_ne_zero]

omit [M.IsNonsingular] [DecidableEq F] in
private theorem polynomialY_zero_zero : (model M.A M.B).toAffine.polynomialY.evalEval 0 0 = 0 := by
  simp [Affine.evalEval_polynomialY]

/-- Translating by `T = (0, 0)` keeps `x` a square: `x(Q + T) x(Q) = B²`. -/
private theorem isSquare_xCoord_add_twoTorsionPoint {Q : M.Point} (hQ : IsSquare Q.xCoord) :
    IsSquare (Q + twoTorsionPoint M.A IsNonsingular.B_ne_zero).xCoord := by
  have hB : M.B ≠ 0 := IsNonsingular.B_ne_zero
  rcases Q with _ | ⟨x, y, h⟩
  · simp [← Affine.Point.zero_def, twoTorsionPoint_def]
  by_cases hx : x = 0
  · rw [(some_eq_twoTorsionPoint_iff hB h).mpr hx, twoTorsionPoint_add_self]
    exact ⟨0, by simp⟩
  obtain ⟨r, hr⟩ := hQ
  rw [Affine.Point.xCoord_some] at hr
  have key := Affine.Point.xCoord_add_sub_mul_sub
    ((nonsingular_model_zero_zero M.A M.B).mpr (pow_ne_zero 2 hB)) polynomialY_zero_zero h hx
  rw [← twoTorsionPoint_def M.A hB] at key
  simp only [sub_zero, Affine.evalEval_polynomialX, model_a₁, model_a₂, model_a₄] at key
  have hr0 : r ≠ 0 := by rintro rfl; exact hx (by simpa using hr)
  exact ⟨M.B / r, by
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hr0 hr0), ← hr]; linear_combination key⟩

/-- `B u(2 Q)` is a square: the doubles lie in the kernel of the 2-descent map. -/
theorem isSquare_B_mul_u_two_nsmul (Q : M.Point) : IsSquare (M.B * (2 • Q).u) := by
  rw [B_mul_u, two_nsmul]
  rcases Q with _ | ⟨x, y, h⟩
  · exact ⟨0, by simp [← Affine.Point.zero_def]⟩
  by_cases hy : (model M.A M.B).toAffine.polynomialY.evalEval x y = 0
  · rw [(Affine.Point.some_add_self_eq_zero_iff h).2 hy]
    exact ⟨0, by simp⟩
  have key := Affine.Point.xCoord_add_self_sub_mul_sq
    ((nonsingular_model_zero_zero M.A M.B).mpr (pow_ne_zero 2 IsNonsingular.B_ne_zero)).1
    polynomialY_zero_zero h hy
  rw [sub_zero] at key
  exact ⟨(x ^ 2 + (model M.A M.B).toAffine.polynomialX.evalEval 0 0) /
    (model M.A M.B).toAffine.polynomialY.evalEval x y, by
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hy hy)]; linear_combination key⟩

/-- The 2-descent kernel is closed under addition: if `B u(Q₁)` and `B u(Q₂)` are squares then
so is `B u(Q₁ + Q₂)`. -/
theorem isSquare_B_mul_u_add {Q₁ Q₂ : M.Point} (hQ₁ : IsSquare (M.B * Q₁.u))
    (hQ₂ : IsSquare (M.B * Q₂.u)) : IsSquare (M.B * (Q₁ + Q₂).u) := by
  have hB : M.B ≠ 0 := IsNonsingular.B_ne_zero
  rw [B_mul_u] at hQ₁ hQ₂ ⊢
  rcases Q₁ with _ | ⟨x₁, y₁, h₁⟩
  · rwa [← Affine.Point.zero_def, zero_add]
  rcases Q₂ with _ | ⟨x₂, y₂, h₂⟩
  · rwa [← Affine.Point.zero_def, add_zero]
  by_cases hx₁ : x₁ = 0
  · rw [(some_eq_twoTorsionPoint_iff hB h₁).mpr hx₁, add_comm]
    exact isSquare_xCoord_add_twoTorsionPoint hQ₂
  by_cases hx₂ : x₂ = 0
  · rw [(some_eq_twoTorsionPoint_iff hB h₂).mpr hx₂]
    exact isSquare_xCoord_add_twoTorsionPoint hQ₁
  set S := Affine.Point.some x₁ y₁ h₁ + .some x₂ y₂ h₂
  rw [← Affine.Point.xCoord_neg]
  rcases hS : -S with _ | ⟨x₃, y₃, h₃⟩
  · exact ⟨0, by simp [← Affine.Point.zero_def]⟩
  obtain ⟨ℓ, ν, -, -, -, hW⟩ := (Affine.Point.some_add_some_add_some_eq_zero_iff h₁ h₂ h₃).1
    (by rw [← hS]; exact add_neg_cancel S)
  have key : ν ^ 2 = x₁ * x₂ * x₃ := by
    simpa [Affine.polynomial] using congrArg (Polynomial.eval 0) hW
  obtain ⟨r₁, hr₁⟩ := hQ₁
  obtain ⟨r₂, hr₂⟩ := hQ₂
  simp only [Affine.Point.xCoord_some] at hr₁ hr₂ ⊢
  have h0 : r₁ * r₂ ≠ 0 := by
    rintro h
    rcases mul_eq_zero.mp h with rfl | rfl
    · exact hx₁ (by simpa using hr₁)
    · exact hx₂ (by simpa using hr₂)
  exact ⟨ν / (r₁ * r₂), by
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero h0 h0)]
    linear_combination -key - x₃ * r₂ * r₂ * hr₁ - x₃ * x₁ * hr₂⟩

end Descent

end MontgomeryModel
