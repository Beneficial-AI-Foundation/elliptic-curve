/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BAIF
-/
module

public import EllipticCurve.Montgomery.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # x-only scalar multiplication on Montgomery models

Every `u ∈ F` is the `u`-coordinate of a point of some twist `M.twist c`, `c ≠ 0`
(`exists_twist_point`), and the `u`-coordinate of `n • Q` depends only on that of `Q`, even across
twists. So the x-only scalar multiplication `M.xMul n u` is a total function of `u`, characterised
by `xMul_eq_u_nsmul` and `xMul_eq_u_nsmul_twist`. It is what the Montgomery ladder computes
(`EllipticCurve.Montgomery.Ladder`). -/

public section

universe u

namespace MontgomeryModel

open WeierstrassCurve

variable {F : Type u} [Field F] {M : MontgomeryModel F}

variable (M) in
open Classical in
/-- x-only scalar multiplication `u ↦ u(n • Q)`, through a point `Q` with `Q.u = u` of a twist
`M.twist c`, `c ≠ 0`. Such a point exists (`exists_twist_point`), and the result does not depend
on its choice (`xMul_eq_u_nsmul`, `xMul_eq_u_nsmul_twist`). -/
noncomputable def xMul (n : ℕ) (u : F) : F :=
  if h : ∃ c ≠ 0, ∃ Q : (M.twist c).Point, Q.u = u then (n • h.choose_spec.2.choose).u else 0

section Nonsingular

variable [M.IsNonsingular]

/-- Every `u` is the `u`-coordinate of a point of a twist of `M`: of `(u, 0)` on `M.twist 1` if
`rhs u = 0`, else of `(u, 1)` on the twist by `rhs u / B`. -/
theorem exists_twist_point (u : F) : ∃ c ≠ 0, ∃ Q : (M.twist c).Point, Q.u = u := by
  have hB : M.B ≠ 0 := IsNonsingular.B_ne_zero
  by_cases hr : M.rhs u = 0
  · have := M.isNonsingular_twist one_ne_zero
    have h : (M.twist 1).Equation u 0 := by
      change M.B * 1 * 0 ^ 2 = M.rhs u
      rw [hr]; ring
    exact ⟨1, one_ne_zero, _, u_point h⟩
  · have hc : M.rhs u / M.B ≠ 0 := div_ne_zero hr hB
    have := M.isNonsingular_twist hc
    have h : (M.twist (M.rhs u / M.B)).Equation u 1 := by
      change M.B * (M.rhs u / M.B) * 1 ^ 2 = M.rhs u
      field_simp
    exact ⟨_, hc, _, u_point h⟩

/-- Every point satisfies `B v² = rhs u`, `∞` included. -/
private theorem B_mul_v_sq (P : M.Point) : M.B * P.v ^ 2 = M.rhs P.u := by
  rcases Point.cases P with rfl | ⟨h, -⟩
  · simp [rhs]
  · exact h

private theorem v_eq_zero_of_B_mul_v_sq_eq_zero {P : M.Point} (h : M.B * P.v ^ 2 = 0) :
    P.v = 0 :=
  pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp h).resolve_left IsNonsingular.B_ne_zero)

/-- Two points with the same nonzero `u`-coordinate are equal or opposite. -/
private theorem eq_or_eq_neg_of_u_eq {Q Q' : M.Point} (h : Q.u = Q'.u) (hu : Q.u ≠ 0) :
    Q' = Q ∨ Q' = -Q := by
  have hB : M.B ≠ 0 := IsNonsingular.B_ne_zero
  rcases Q with _ | ⟨x, y, hQ⟩
  · exact absurd Point.u_zero hu
  rcases Q' with _ | ⟨x', y', hQ'⟩
  · exact absurd (h.trans Point.u_zero) hu
  rw [Point.u_some, Point.u_some, div_left_inj₀ hB] at h
  subst h
  rcases Affine.Y_eq_of_X_eq hQ'.1 hQ.1 rfl with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (by rw [Affine.Point.neg_some])

variable [DecidableEq F]

/-- A point with `v = 0` (`∞` or a point of order two) has its multiples alternate between `∞`
and itself. -/
private theorem u_nsmul_of_v_eq_zero {P : M.Point} (h : P.v = 0) (n : ℕ) :
    (n • P).u = if n % 2 = 0 then 0 else P.u := by
  have h2 : 2 • P = 0 := by
    rcases P with _ | ⟨x, y, hP⟩
    · rfl
    · rw [Point.v_some, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 IsNonsingular.B_ne_zero)] at h
      exact (two_nsmul _).trans (Affine.Point.add_self_of_Y_eq (by simp [Affine.negY, h]))
  rw [nsmul_eq_mod_nsmul n h2]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- Two points with the same `u` on models with the same `A` have multiples with the same `u`:
both have `v = 0`, or the models are isomorphic by `(u, v) ↦ (u, c v)` and the points are equal
or opposite there. -/
private theorem u_nsmul_eq_u_nsmul {M' : MontgomeryModel F} [M'.IsNonsingular] (hA : M'.A = M.A)
    {P : M.Point} {Q : M'.Point} (h : P.u = Q.u) (n : ℕ) : (n • P).u = (n • Q).u := by
  have hv : M.B * P.v ^ 2 = M'.B * Q.v ^ 2 := by rw [B_mul_v_sq, B_mul_v_sq, h, rhs, rhs, hA]
  by_cases hP : P.v = 0
  · have hQ : Q.v = 0 := v_eq_zero_of_B_mul_v_sq_eq_zero (by rw [← hv, hP]; ring)
    rw [u_nsmul_of_v_eq_zero hP, u_nsmul_of_v_eq_zero hQ, h]
  have hQ : Q.v ≠ 0 := fun hQ => hP (v_eq_zero_of_B_mul_v_sq_eq_zero (by rw [hv, hQ]; ring))
  have hu : Q.u ≠ 0 := fun hu =>
    hQ (v_eq_zero_of_B_mul_v_sq_eq_zero (by rw [B_mul_v_sq, hu, rhs]; ring))
  have hc : Q.v / P.v ≠ 0 := div_ne_zero hQ hP
  have hB : M'.B * (Q.v / P.v) ^ 2 = M.B := by field_simp; linear_combination -hv
  let e := rescaleEquiv M M' hA _ hc hB
  have he (n : ℕ) : (n • e P).u = (n • P).u := by rw [← map_nsmul]; exact u_rescaleEquiv _
  have h' : (e P).u = Q.u := (u_rescaleEquiv P).trans h
  rcases eq_or_eq_neg_of_u_eq h' (fun h0 => hu (h'.symm.trans h0)) with hQ | hQ <;>
    simp only [hQ, neg_nsmul, Point.u_neg, he]

private theorem xMul_eq {M' : MontgomeryModel F} [M'.IsNonsingular] (hA : M'.A = M.A) (n : ℕ)
    (Q : M'.Point) : M.xMul n Q.u = (n • Q).u := by
  have h := exists_twist_point (M := M) Q.u
  rw [xMul, dite_eq_left h]
  have := M.isNonsingular_twist h.choose_spec.1
  convert u_nsmul_eq_u_nsmul (M := M.twist _) hA h.choose_spec.2.choose_spec n

/-- `xMul` computes `u(n • Q)` on the `u`-coordinate of any point `Q` of `M`. -/
theorem xMul_eq_u_nsmul (n : ℕ) (Q : M.Point) : M.xMul n Q.u = (n • Q).u :=
  xMul_eq rfl n Q

/-- `xMul` computes `u(n • Q)` on the `u`-coordinate of any point `Q` of a twist of `M`. -/
theorem xMul_eq_u_nsmul_twist {c : F} (hc : c ≠ 0) (n : ℕ) (Q : (M.twist c).Point) :
    M.xMul n Q.u = (n • Q).u :=
  have := M.isNonsingular_twist hc
  xMul_eq (M := M) (M' := M.twist c) rfl n Q

omit [DecidableEq F]

/-- `xMul` at `u = 0` is `0`. -/
@[simp]
theorem xMul_zero_right (n : ℕ) : M.xMul n 0 = 0 := by
  classical
  simpa using xMul_eq_u_nsmul (M := M) n 0

/-- `xMul` by `1` is the identity. -/
@[simp]
theorem xMul_one (u : F) : M.xMul 1 u = u := by
  classical
  obtain ⟨c, hc, Q, rfl⟩ := exists_twist_point (M := M) u
  rw [xMul_eq_u_nsmul_twist hc, one_nsmul]

/-- `xMul` by `m * n` is `xMul` by `n` followed by `xMul` by `m`. -/
theorem xMul_mul (m n : ℕ) (u : F) : M.xMul (m * n) u = M.xMul m (M.xMul n u) := by
  classical
  obtain ⟨c, hc, Q, rfl⟩ := exists_twist_point (M := M) u
  rw [xMul_eq_u_nsmul_twist hc, xMul_eq_u_nsmul_twist hc, xMul_eq_u_nsmul_twist hc, mul_nsmul']

end Nonsingular

end MontgomeryModel
