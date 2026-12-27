/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BAIF
-/
module
public import EllipticCurve.TwistedEdwards.Coords
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Twisted Edwards models: formulas in coordinates

The group operations in the coordinate systems of `EllipticCurve.TwistedEdwards.Coords`, as
exposed formulas for every `a`, as in curve25519-dalek:

* `Projective.double`: "dbl-2008-bbjlp" of the Explicit-Formulas Database
  (Bernstein–Birkner–Joye–Lange–Peters, *Twisted Edwards curves*, 2008), into completed
  coordinates;
* `Extended.add`: "add-2008-hwcd" (Hisil–Wong–Carter–Dawson, *Twisted Edwards curves revisited*,
  2008), the complete addition in extended coordinates;
* `Extended.double`: through projective coordinates, `P.toProjective.double.toExtended`;
* `Extended.nsmul`: double-and-add by structural recursion.

Field inversion appears nowhere, so that kernel `decide` can evaluate them on constants. On a
complete model, each operation sends points on the curve to points on the curve (`onCurve_add`,
…) and represents the group operation (`toPoint_add`, …). `Point.nsmul_eq_iff_projEq` and
`Point.nsmul_eq_zero_iff` reduce `n • P = Q` and `n • P = 0` to an inversion-free check that the
kernel can decide.

`Completed.onCurve_and_toPoint_eq_add` recognises a sum in completed coordinates; every formula
here is proved by it, and it proves other formulas built on these coordinates. -/

public section

universe u

namespace TwistedEdwardsModel

variable {F : Type u} [Field F] {E : TwistedEdwardsModel F}

/-! ### The formulas -/

/-- Doubling `(X : Y : Z) ↦ ((X : Z), (Y : T))` by "dbl-2008-bbjlp": `XX = X²`, `YY = Y²`,
`aXX = a XX`; the result is `((X + Y)² - XX - YY, YY - aXX, aXX + YY, 2 Z² - (aXX + YY))`, i.e.
`x = 2 X Y / (a X² + Y²)` and `y = (Y² - a X²) / (2 Z² - a X² - Y²)`. -/
@[expose] def Projective.double (P : E.Projective) : E.Completed :=
  let XX := P.X ^ 2
  let YY := P.Y ^ 2
  let aXX := E.a * XX
  ⟨(P.X + P.Y) ^ 2 - XX - YY, YY - aXX, aXX + YY, 2 * P.Z ^ 2 - (aXX + YY)⟩

namespace Extended

/-- The complete addition "add-2008-hwcd" (Hisil–Wong–Carter–Dawson 2008, §3.1):
`A = X₁ X₂`, `B = Y₁ Y₂`, `C = d T₁ T₂`, `D = Z₁ Z₂`, `E = (X₁ + Y₁) (X₂ + Y₂) - A - B`,
`F = D - C`, `G = D + C`, `H = B - a A`; the result is `(E F : G H : F G : E H)`. -/
@[expose] def add (P Q : E.Extended) : E.Extended :=
  let A := P.X * Q.X
  let B := P.Y * Q.Y
  let C := E.d * P.T * Q.T
  let D := P.Z * Q.Z
  let e := (P.X + P.Y) * (Q.X + Q.Y) - A - B
  let f := D - C
  let G := D + C
  let H := B - E.a * A
  ⟨e * f, G * H, f * G, e * H⟩

/-- Doubling through projective coordinates, as curve25519-dalek's `EdwardsPoint::double`. -/
@[expose] def double (P : E.Extended) : E.Extended :=
  P.toProjective.double.toExtended

/-- Double-and-add with fuel `k`: `nsmulAux P k n` represents `n • P` for `n < 2 ^ k`.
Structural recursion on the fuel, so that kernel `decide` can evaluate it. -/
@[expose] def nsmulAux (P : E.Extended) : ℕ → ℕ → E.Extended
  | 0, _ => identity
  | k + 1, n =>
    if n = 0 then identity
    else
      let Q := nsmulAux P k (n / 2)
      if n % 2 = 0 then Q.double else Q.double.add P

/-- Scalar multiplication `n • P` by double-and-add (`toPoint_nsmul`). -/
@[expose] def nsmul (n : ℕ) (P : E.Extended) : E.Extended :=
  nsmulAux P n n

end Extended

variable [E.IsComplete]

/-! ### Recognising a sum -/

/-- A completed point `c • (x₁ y₂ + x₂ y₁, y₁ y₂ - a x₁ x₂, addDen₁ p q, addDen₂ p q)` with
`c ≠ 0` is on the curve and represents `p + q`. -/
theorem Completed.onCurve_and_toPoint_eq_add {R : E.Completed} {c : F} (hc : c ≠ 0)
    (p q : E.Point) (hX : R.X = c * (p.x * q.y + q.x * p.y))
    (hY : R.Y = c * (p.y * q.y - E.a * p.x * q.x)) (hZ : R.Z = c * addDen₁ p q)
    (hT : R.T = c * addDen₂ p q) : R.OnCurve ∧ R.toPoint = p + q := by
  have hx : R.X / R.Z = addX p q := by rw [hX, hZ, mul_div_mul_left _ _ hc]; rfl
  have hy : R.Y / R.T = addY p q := by rw [hY, hT, mul_div_mul_left _ _ hc]; rfl
  have hR : R.OnCurve := onCurve_iff.2
    ⟨by rw [hZ]; exact mul_ne_zero hc (addDen₁_ne_zero p q),
      by rw [hT]; exact mul_ne_zero hc (addDen₂_ne_zero p q),
      by rw [hx, hy]; exact equation_addX_addY p q⟩
  exact ⟨hR, Point.ext (by rw [toPoint_x hR, hx, add_x]) (by rw [toPoint_y hR, hy, add_y])⟩

/-! ### Doubling in projective coordinates -/

namespace Projective

variable {P : E.Projective}

private theorem double_spec (h : P.OnCurve) :
    P.double.OnCurve ∧ P.double.toPoint = 2 • P.toPoint := by
  have hX : P.X = P.toPoint.x * P.Z := by rw [toPoint_x h, div_mul_cancel₀ _ h.1]
  have hY : P.Y = P.toPoint.y * P.Z := by rw [toPoint_y h, div_mul_cancel₀ _ h.1]
  have he := P.toPoint.equation
  unfold Equation at he
  rw [two_nsmul]
  refine Completed.onCurve_and_toPoint_eq_add (pow_ne_zero 2 h.1) _ _ ?_ ?_ ?_ ?_ <;>
    simp only [double, hX, hY, addDen₁, addDen₂]
  · ring
  · ring
  · linear_combination P.Z ^ 2 * he
  · linear_combination (-P.Z ^ 2) * he

/-- "dbl-2008-bbjlp" sends points on the curve to points on the curve. -/
theorem onCurve_double (h : P.OnCurve) : P.double.OnCurve :=
  (double_spec h).1

/-- "dbl-2008-bbjlp" doubles the represented point. -/
theorem toPoint_double (h : P.OnCurve) : P.double.toPoint = 2 • P.toPoint :=
  (double_spec h).2

end Projective

/-! ### Addition, doubling and scalar multiplication in extended coordinates -/

namespace Extended

variable {P Q : E.Extended}

/-- "add-2008-hwcd" is the extended form `(E F : G H : F G : E H)` of the completed point
`((E : G), (H : F))`, which is recognised as the sum with scale `Z₁ Z₂`. -/
private theorem add_spec (hP : P.OnCurve) (hQ : Q.OnCurve) : ∃ R : E.Completed,
    P.add Q = R.toExtended ∧ R.OnCurve ∧ R.toPoint = P.toPoint + Q.toPoint := by
  refine ⟨⟨(P.X + P.Y) * (Q.X + Q.Y) - P.X * Q.X - P.Y * Q.Y, P.Y * Q.Y - E.a * (P.X * Q.X),
    P.Z * Q.Z + E.d * P.T * Q.T, P.Z * Q.Z - E.d * P.T * Q.T⟩,
    by ext <;> simp only [add, Completed.toExtended] <;> ring,
    Completed.onCurve_and_toPoint_eq_add
      (mul_ne_zero (show P.Z ≠ 0 from hP.1.1) (show Q.Z ≠ 0 from hQ.1.1)) _ _ ?_ ?_ ?_ ?_⟩ <;>
  · simp only [X_eq_toPoint_x_mul_Z hP, Y_eq_toPoint_y_mul_Z hP, T_eq_toPoint_x_mul_y_mul_Z hP,
      X_eq_toPoint_x_mul_Z hQ, Y_eq_toPoint_y_mul_Z hQ, T_eq_toPoint_x_mul_y_mul_Z hQ, addDen₁,
      addDen₂]
    ring

/-- "add-2008-hwcd" sends points on the curve to points on the curve. -/
theorem onCurve_add (hP : P.OnCurve) (hQ : Q.OnCurve) : (P.add Q).OnCurve := by
  obtain ⟨R, h, hR, -⟩ := add_spec hP hQ
  exact h ▸ Completed.onCurve_toExtended hR

/-- "add-2008-hwcd" adds the represented points. -/
theorem toPoint_add (hP : P.OnCurve) (hQ : Q.OnCurve) :
    (P.add Q).toPoint = P.toPoint + Q.toPoint := by
  obtain ⟨R, h, -, hR⟩ := add_spec hP hQ
  rw [h, Completed.toPoint_toExtended, hR]

/-- Doubling sends points on the curve to points on the curve. -/
theorem onCurve_double (hP : P.OnCurve) : P.double.OnCurve :=
  Completed.onCurve_toExtended (Projective.onCurve_double hP.1)

/-- Doubling doubles the represented point. -/
theorem toPoint_double (hP : P.OnCurve) : P.double.toPoint = 2 • P.toPoint :=
  Projective.toPoint_double hP.1

private theorem nsmulAux_spec (hP : P.OnCurve) (k n : ℕ) (hn : n < 2 ^ k) :
    (nsmulAux P k n).OnCurve ∧ (nsmulAux P k n).toPoint = n • P.toPoint := by
  induction k generalizing n with
  | zero =>
    obtain rfl : n = 0 := by simpa using hn
    exact ⟨onCurve_identity, by rw [zero_nsmul]; exact toPoint_identity⟩
  | succ k ih =>
    obtain ⟨hQ, hQe⟩ :=
      ih (n / 2) ((Nat.div_lt_iff_lt_mul two_pos).mpr (by rw [← pow_succ]; exact hn))
    simp only [nsmulAux]
    split_ifs with h0 h2
    · exact ⟨onCurve_identity, by rw [h0, zero_nsmul]; exact toPoint_identity⟩
    · refine ⟨onCurve_double hQ, ?_⟩
      rw [toPoint_double hQ, hQe, smul_smul]
      congr 1
      omega
    · refine ⟨onCurve_add (onCurve_double hQ) hP, ?_⟩
      rw [toPoint_add (onCurve_double hQ) hP, toPoint_double hQ, hQe, smul_smul, ← succ_nsmul]
      congr 1
      omega

/-- `nsmul` sends points on the curve to points on the curve. -/
theorem onCurve_nsmul (hP : P.OnCurve) (n : ℕ) : (nsmul n P).OnCurve :=
  (nsmulAux_spec hP n n Nat.lt_two_pow_self).1

/-- `nsmul n` computes `n • P` on the represented points. -/
theorem toPoint_nsmul (hP : P.OnCurve) (n : ℕ) : (nsmul n P).toPoint = n • P.toPoint :=
  (nsmulAux_spec hP n n Nat.lt_two_pow_self).2

end Extended

/-! ### Deciding `n • P = Q` without inversion -/

namespace Point

/-- `n • P = Q` exactly when `Extended.nsmul n` on `(x : y : 1 : x y)` is projectively equal to
`(x' : y' : 1)`, a check without inversion that the kernel can decide on constants. -/
theorem nsmul_eq_iff_projEq (n : ℕ) (P Q : E.Point) :
    n • P = Q ↔ (Extended.nsmul n P.toExtended).toProjective.ProjEq ⟨Q.x, Q.y, 1⟩ := by
  have h := Projective.projEq_iff_toPoint_eq
    (Extended.onCurve_nsmul (onCurve_toExtended P) n).1 (onCurve_toExtended Q).1
  rw [Extended.toPoint_toProjective, Extended.toPoint_toProjective, Extended.toPoint_nsmul
    (onCurve_toExtended P), toPoint_toExtended, toPoint_toExtended] at h
  exact h.symm

/-- `n • P = 0` exactly when `Extended.nsmul n` on `(x : y : 1 : x y)` is projectively equal to
the identity `(0 : 1 : 1)`. -/
theorem nsmul_eq_zero_iff (n : ℕ) (P : E.Point) :
    n • P = 0 ↔ (Extended.nsmul n P.toExtended).toProjective.ProjEq Projective.identity := by
  rw [nsmul_eq_iff_projEq, zero_x, zero_y]
  rfl

end Point

end TwistedEdwardsModel
