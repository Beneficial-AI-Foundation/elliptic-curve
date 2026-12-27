/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BAIF
-/
module

public import EllipticCurve.Montgomery.Basic
public import Mathlib.Algebra.Group.Even
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # x-only arithmetic on Montgomery models

The `u`-coordinate of `n • Q` depends only on the `u`-coordinate of `Q`, and over a finite field
every `u` is the `u`-coordinate of a point of `M` or of its twist `M.twist c` by a non-square `c`
(`exists_point_u_or_twist`). This makes the x-only scalar multiplication `M.xMul c n u` a total
function of `u`, characterised by `xMul_eq_u_nsmul` and `xMul_eq_u_nsmul_twist`. It is what the
Montgomery ladder computes (`EllipticCurve.Montgomery.Ladder`). -/

public section

universe u

namespace MontgomeryModel

open WeierstrassCurve TauCeti.Montgomery

variable {F : Type u} [Field F] {M : MontgomeryModel F}

/-! ### Points with a given `u`-coordinate -/

section Points

variable [M.IsNonsingular]

/-- `u` is the `u`-coordinate of a point of `M` iff `u = 0` (the points `∞` and `(0, 0)`) or
`rhs u / B` is a square. -/
theorem exists_point_with_u_iff (u : F) :
    (∃ P : M.Point, P.u = u) ↔ u = 0 ∨ IsSquare (M.rhs u / M.B) := by
  have hB : M.B ≠ 0 := IsNonsingular.B_ne_zero
  constructor
  · rintro ⟨P, rfl⟩
    rcases Point.cases P with rfl | ⟨h, -⟩
    · exact Or.inl Point.u_zero
    · refine Or.inr ⟨P.v, ?_⟩
      rw [Equation, rhs] at h
      rw [rhs, div_eq_iff hB]
      linear_combination -h
  · rintro (rfl | ⟨r, hr⟩)
    · exact ⟨0, Point.u_zero⟩
    · have h : M.Equation u r := by
        rw [rhs, div_eq_iff hB] at hr
        rw [Equation, rhs]
        linear_combination -hr
      exact ⟨M.point h, u_point h⟩

/-- Over a finite field, every `u` is the `u`-coordinate of a point of `M` or of its twist by a
non-square `c`: `rhs u / B` or `rhs u / (B c)` is a square. -/
theorem exists_point_u_or_twist [Finite F] {c : F} (hc : ¬ IsSquare c) (u : F) :
    (∃ P : M.Point, P.u = u) ∨ ∃ P : (M.twist c).Point, P.u = u := by
  classical
  have hc0 : c ≠ 0 := fun h => hc (h ▸ .zero)
  have := M.isNonsingular_twist hc0
  have hB : M.B ≠ 0 := IsNonsingular.B_ne_zero
  rw [exists_point_with_u_iff, exists_point_with_u_iff, twist_B]
  by_cases hu : u = 0
  · exact Or.inl (Or.inl hu)
  by_cases hr : IsSquare (M.rhs u / M.B)
  · exact Or.inl (Or.inr hr)
  refine Or.inr (Or.inr ?_)
  change IsSquare (M.rhs u / (M.B * c))
  by_cases hr0 : M.rhs u = 0
  · rw [hr0, zero_div]
    exact .zero
  let _ := Fintype.ofFinite F
  have h1 := quadraticChar_neg_one_iff_not_isSquare.mpr hr
  have h2 := quadraticChar_neg_one_iff_not_isSquare.mpr hc
  rw [← quadraticChar_one_iff_isSquare (div_ne_zero hr0 (mul_ne_zero hB hc0))]
  have h : M.rhs u / M.B = M.rhs u / (M.B * c) * c := by field_simp
  rw [h, map_mul, h2] at h1
  linear_combination -h1

end Points

/-! ### Multiples of 2-torsion points and of points with the same `u` -/

private theorem nsmul_of_add_self_eq_zero {G : Type*} [AddMonoid G] {Q : G} (h : Q + Q = 0)
    (n : ℕ) : n • Q = if Even n then 0 else Q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ih]
    by_cases hn : Even n
    · rw [ite_eq_left hn, ite_eq_right (by rwa [Nat.even_add_one, not_not]), zero_add]
    · rw [ite_eq_right hn, ite_eq_left (by rwa [Nat.even_add_one]), h]

section Nsmul

variable [M.IsNonsingular] [DecidableEq F]

/-- A point with `v = 0` (`∞` or a point of order two) is 2-torsion. -/
theorem add_self_eq_zero_of_v_eq_zero {Q : M.Point} (h : Q.v = 0) : Q + Q = 0 := by
  rcases Q with _ | ⟨x, y, hQ⟩
  · rfl
  · rw [Point.v_some, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 IsNonsingular.B_ne_zero)] at h
    exact Affine.Point.add_self_of_Y_eq (by simp [Affine.negY, h])

omit [DecidableEq F] in
/-- `u = 0` forces `v = 0`. -/
theorem v_eq_zero_of_u_eq_zero {Q : M.Point} (h : Q.u = 0) : Q.v = 0 := by
  rcases Point.cases Q with rfl | ⟨hQ, -⟩
  · rfl
  · rw [Equation, rhs, h] at hQ
    have hB : M.B ≠ 0 := IsNonsingular.B_ne_zero
    exact pow_eq_zero_iff two_ne_zero |>.mp
      ((mul_eq_zero.mp (by linear_combination hQ : M.B * Q.v ^ 2 = 0)).resolve_left hB)

private theorem u_nsmul_of_v_eq_zero {Q : M.Point} (h : Q.v = 0) (n : ℕ) :
    (n • Q).u = if Even n then 0 else Q.u := by
  rw [nsmul_of_add_self_eq_zero (add_self_eq_zero_of_v_eq_zero h)]
  split_ifs <;> rfl

/-- All multiples of a point with `u = 0` have `u = 0`. -/
theorem u_nsmul_of_u_eq_zero {Q : M.Point} (h : Q.u = 0) (n : ℕ) : (n • Q).u = 0 := by
  rw [u_nsmul_of_v_eq_zero (v_eq_zero_of_u_eq_zero h), h, ite_self]

omit [DecidableEq F] in
/-- Two points with the same nonzero `u`-coordinate are equal or opposite. -/
theorem eq_or_eq_neg_of_u_eq {Q Q' : M.Point} (h : Q.u = Q'.u) (hu : Q.u ≠ 0) :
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

/-- The `u`-coordinate of `n • Q` only depends on the `u`-coordinate of `Q`. -/
theorem u_nsmul_eq_of_u_eq {Q Q' : M.Point} (h : Q.u = Q'.u) (n : ℕ) :
    (n • Q).u = (n • Q').u := by
  by_cases hu : Q.u = 0
  · rw [u_nsmul_of_u_eq_zero hu, u_nsmul_of_u_eq_zero (h ▸ hu)]
  · rcases eq_or_eq_neg_of_u_eq h hu with rfl | rfl
    · rfl
    · rw [neg_nsmul, Point.u_neg]

/-- A `u`-coordinate attained both on `M` and on its twist by a non-square `c` is that of points
of order at most two, so the multiples of the two points have the same `u`. -/
theorem u_nsmul_eq_u_nsmul_twist {c : F} (hc : ¬ IsSquare c) [(M.twist c).IsNonsingular]
    {P : M.Point} {Q : (M.twist c).Point} (h : P.u = Q.u) (n : ℕ) : (n • P).u = (n • Q).u := by
  have hc0 : c ≠ 0 := fun h => hc (h ▸ .zero)
  have hB : M.B ≠ 0 := IsNonsingular.B_ne_zero
  by_cases hu : P.u = 0
  · rw [u_nsmul_of_u_eq_zero hu, u_nsmul_of_u_eq_zero (h ▸ hu)]
  rcases Point.cases P with rfl | ⟨hP, -⟩
  · exact absurd Point.u_zero hu
  rcases Point.cases Q with rfl | ⟨hQ, -⟩
  · exact absurd (h.trans Point.u_zero) hu
  rw [Equation, rhs] at hP hQ
  rw [twist_A, twist_B, ← h] at hQ
  by_cases hv : P.v = 0
  · have hw : Q.v = 0 := by
      have h0 : M.B * c * Q.v ^ 2 = 0 := by linear_combination hQ - hP + M.B * P.v * hv
      exact pow_eq_zero_iff two_ne_zero |>.mp
        ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero hB hc0))
    rw [u_nsmul_of_v_eq_zero hv, u_nsmul_of_v_eq_zero hw, h]
  · exfalso
    have hw : Q.v ≠ 0 := by
      intro hw
      apply hv
      have h0 : M.B * P.v ^ 2 = 0 := by linear_combination hP - hQ + M.B * c * Q.v * hw
      exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp h0).resolve_left hB)
    apply hc
    refine ⟨P.v / Q.v, ?_⟩
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hw hw)]
    apply mul_left_cancel₀ hB
    linear_combination hQ - hP

end Nsmul

/-! ### `xMul` -/

variable (M) in
open Classical in
/-- x-only scalar multiplication `u ↦ u(n • Q)`, total in `u`: through a point `Q` of `M` with
`Q.u = u` if one exists, else through a point of the twist `M.twist c` with that `u` if one
exists, else `0`. Characterised by `xMul_eq_u_nsmul` and `xMul_eq_u_nsmul_twist` (for `c` a
non-square); over a finite field every `u` lifts to `M` or to the twist
(`exists_point_u_or_twist`). -/
noncomputable def xMul (c : F) (n : ℕ) (u : F) : F :=
  if h : ∃ Q : M.Point, Q.u = u then (n • h.choose).u
  else if c = 0 then 0
  else if h' : ∃ Q : (M.twist c).Point, Q.u = u then (n • h'.choose).u else 0

section XMul

variable [M.IsNonsingular]

/-- `xMul` computes `u(n • Q)` on the `u`-coordinate of any point `Q` of `M`. -/
theorem xMul_eq_u_nsmul [DecidableEq F] (c : F) (n : ℕ) (Q : M.Point) :
    M.xMul c n Q.u = (n • Q).u := by
  have h : ∃ P : M.Point, P.u = Q.u := ⟨Q, rfl⟩
  unfold xMul
  rw [dite_eq_left h]
  convert u_nsmul_eq_of_u_eq h.choose_spec n

/-- `xMul` computes `u(n • Q)` on the `u`-coordinate of any point `Q` of the twist by a
non-square `c`. -/
theorem xMul_eq_u_nsmul_twist [DecidableEq F] {c : F} (hc : ¬ IsSquare c)
    [(M.twist c).IsNonsingular] (n : ℕ) (Q : (M.twist c).Point) :
    M.xMul c n Q.u = (n • Q).u := by
  have hc0 : c ≠ 0 := fun h => hc (h ▸ .zero)
  unfold xMul
  by_cases h : ∃ P : M.Point, P.u = Q.u
  · rw [dite_eq_left h]
    convert u_nsmul_eq_u_nsmul_twist hc h.choose_spec n
  · have h' : ∃ Q' : (M.twist c).Point, Q'.u = Q.u := ⟨Q, rfl⟩
    rw [dite_eq_right h, ite_eq_right hc0, dite_eq_left h']
    convert u_nsmul_eq_of_u_eq h'.choose_spec n

/-- `xMul` at `u = 0` is `0`. -/
@[simp]
theorem xMul_zero_right (c : F) (n : ℕ) : M.xMul c n 0 = 0 := by
  classical
  have h := xMul_eq_u_nsmul c n (0 : M.Point)
  rwa [Point.u_zero, smul_zero, Point.u_zero] at h

omit [M.IsNonsingular] in
/-- `xMul` by `0` is `0`. -/
@[simp]
theorem xMul_zero_left (c : F) (u : F) : M.xMul c 0 u = 0 := by
  unfold xMul
  split_ifs <;> simp only [zero_nsmul, Point.u_zero]

/-- `xMul` by `1` is the identity, over a finite field and for a non-square `c` (every `u`
lifts to `M` or to the twist). -/
theorem xMul_one [Finite F] {c : F} (hc : ¬ IsSquare c) (u : F) : M.xMul c 1 u = u := by
  classical
  have := M.isNonsingular_twist (c := c) fun h => hc (h ▸ .zero)
  rcases exists_point_u_or_twist (M := M) hc u with ⟨Q, rfl⟩ | ⟨Q, rfl⟩
  · rw [xMul_eq_u_nsmul, one_nsmul]
  · rw [xMul_eq_u_nsmul_twist hc, one_nsmul]

/-- `xMul` by `m * n` is `xMul` by `n` followed by `xMul` by `m`, over a finite field and for a
non-square `c`. -/
theorem xMul_mul [Finite F] {c : F} (hc : ¬ IsSquare c) (m n : ℕ) (u : F) :
    M.xMul c (m * n) u = M.xMul c m (M.xMul c n u) := by
  classical
  have := M.isNonsingular_twist (c := c) fun h => hc (h ▸ .zero)
  rcases exists_point_u_or_twist (M := M) hc u with ⟨Q, rfl⟩ | ⟨Q, rfl⟩
  · rw [xMul_eq_u_nsmul, xMul_eq_u_nsmul, xMul_eq_u_nsmul, mul_nsmul']
  · rw [xMul_eq_u_nsmul_twist hc, xMul_eq_u_nsmul_twist hc, xMul_eq_u_nsmul_twist hc,
      mul_nsmul']

end XMul

end MontgomeryModel
