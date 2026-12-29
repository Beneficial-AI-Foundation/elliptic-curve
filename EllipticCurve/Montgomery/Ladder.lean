/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BAIF
-/
module

public import EllipticCurve.Montgomery.XOnly
public import Mathlib.Data.Nat.Digits.Defs
import TauCeti.AlgebraicGeometry.EllipticCurve.Montgomery.Ladder.Relations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The Montgomery ladder of RFC 7748

`RFC7748.step` is the loop body of the pseudocode of RFC 7748 §5, with its variable names
(`x_2` written `x₂`), and `RFC7748.ladderXZ` runs it over the bits of the scalar, most
significant first, and returns `(x₂, z₂)`. These only need a commutative ring, so that the kernel
can evaluate them. The ladder of a model `M` divides, `x₂ / z₂`, with `M.a24 = (A - 2) / 4`:

* `ladderBits_eq_xMul`, `ladder_eq_xMul`: it is the x-only scalar multiplication `M.xMul`;
* `ladder_eq_u_nsmul`, `ladder_eq_u_nsmul_twist`: it maps `u(Q)` to `u(k • Q)` for `k < 2 ^ bits`
  and `Q` a point of `M` or of a twist of `M`.

The proof identifies the RFC formulas with Tau Ceti's binary ladder relation
`TauCeti.Montgomery.LadderRel`. The same projective doubling gives the `u`-coordinate doubling
map `dblU` (`u_two_nsmul`, `xMul_two_pow`). -/

public section

universe u

namespace MontgomeryModel

open WeierstrassCurve TauCeti.Montgomery

namespace RFC7748

variable {F : Type u}

/-- The conditional swap `cswap` of RFC 7748. -/
@[expose] def cswap (swap : Bool) (a b : F) : F × F :=
  if swap then (b, a) else (a, b)

/-- The variables of the ladder loop of RFC 7748 §5. -/
structure State (F : Type u) where
  /-- `x₂`. -/
  x₂ : F
  /-- `z₂`. -/
  z₂ : F
  /-- `x₃`. -/
  x₃ : F
  /-- `z₃`. -/
  z₃ : F
  /-- `swap`. -/
  swap : Bool

variable [CommRing F]

/-- One iteration of the ladder loop of RFC 7748 §5, at the scalar bit `kₜ`, for the base
coordinate `x₁ = u` and the constant `a24`. -/
@[expose] def step (a24 x₁ : F) (s : State F) (kₜ : Bool) : State F :=
  let swap := s.swap ^^ kₜ
  let (x₂, x₃) := cswap swap s.x₂ s.x₃
  let (z₂, z₃) := cswap swap s.z₂ s.z₃
  let swap := kₜ
  let A := x₂ + z₂
  let AA := A ^ 2
  let B := x₂ - z₂
  let BB := B ^ 2
  let E := AA - BB
  let C := x₃ + z₃
  let D := x₃ - z₃
  let DA := D * A
  let CB := C * B
  ⟨AA * BB, E * (AA + a24 * E), (DA + CB) ^ 2, x₁ * (DA - CB) ^ 2, swap⟩

/-- The ladder of RFC 7748 §5 on `u` over the bits `bs` of the scalar, most significant first:
from `x₂ = 1`, `z₂ = 0`, `x₃ = u`, `z₃ = 1`, `swap = 0`, run `step` on each bit, and return
`(x₂, z₂)` after the final `cswap`. -/
@[expose] def ladderXZ (a24 : F) (bs : List Bool) (u : F) : F × F :=
  let s := bs.foldl (step a24 u) ⟨1, 0, u, 1, false⟩
  ((cswap s.swap s.x₂ s.x₃).1, (cswap s.swap s.z₂ s.z₃).1)

/-! ### The RFC formulas as Tau Ceti's ladder relation -/

/-- The pairs `(x₂ : z₂)`, `(x₃ : z₃)` with the pending swap undone. -/
private def unswap (s : State F) : Pair F × Pair F :=
  (⟨(cswap s.swap s.x₂ s.x₃).1, (cswap s.swap s.z₂ s.z₃).1⟩,
    ⟨(cswap s.swap s.x₂ s.x₃).2, (cswap s.swap s.z₂ s.z₃).2⟩)

private theorem ladderRel_step {a24 u : F} {n : ℕ} {s : State F}
    (h : LadderRel (a24 + 1) 1 ⟨u, 1⟩ n (unswap s).1 (unswap s).2) (kt : Bool) :
    LadderRel (a24 + 1) 1 ⟨u, 1⟩ (2 * n + kt.toNat) (unswap (step a24 u s kt)).1
      (unswap (step a24 u s kt)).2 := by
  obtain ⟨x₂, z₂, x₃, z₃, swap⟩ := s
  convert h.bit kt using 1 <;> cases swap <;> cases kt <;>
    simp only [unswap, step, cswap, Bool.false_eq_true, Bool.xor_false, Bool.xor_true,
      Bool.not_false, Bool.not_true, ite_true, ite_false] <;>
    ext <;> simp only [double_x, double_z, diffAdd_x, diffAdd_z, Pair.cross_def] <;> ring

/-- After the final swap, the ladder over the bits `bs` is the first output of a derivation of the
binary ladder relation at the integer with these bits, from the seed `(u : 1)`. -/
private theorem ladderRel_foldl (a24 u : F) (bs : List Bool) :
    LadderRel (a24 + 1) 1 ⟨u, 1⟩ (Nat.ofDigits 2 (bs.reverse.map Bool.toNat))
      (unswap (bs.foldl (step a24 u) ⟨1, 0, u, 1, false⟩)).1
      (unswap (bs.foldl (step a24 u) ⟨1, 0, u, 1, false⟩)).2 := by
  induction bs using List.reverseRecOn with
  | nil => exact .zero
  | append_singleton bs b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.map_cons, Nat.ofDigits_cons,
      add_comm b.toNat]
    exact ladderRel_step ih b

end RFC7748

/-! ### The ladder of a model -/

variable {F : Type u} [Field F] (M : MontgomeryModel F)

/-- The ladder constant `a24 = (A - 2) / 4` of RFC 7748 (`121665` for Curve25519). -/
@[expose] def a24 : F := (M.A - 2) / 4

/-- The Montgomery ladder of `M` on `u` over a sequence of scalar bits, most significant first:
`x₂ / z₂`, with `x / 0 = 0` (in `ZMod p` this is the RFC's `x₂ * z₂ ^ (p - 2)`). -/
@[expose] def ladderBits (bs : List Bool) (u : F) : F :=
  let R := RFC7748.ladderXZ M.a24 bs u
  R.1 / R.2

/-- The Montgomery ladder of RFC 7748 §5 of `M` on `u` over the bits `bits - 1, …, 0` of `k`. -/
@[expose] def ladder (bits k : ℕ) (u : F) : F :=
  M.ladderBits ((List.range bits).reverse.map k.testBit) u

/-- The `u`-coordinate doubling map `u ↦ (u² - 1)² / (4 u (u² + A u + 1))`, which is `0` where
the denominator vanishes. -/
@[expose] def dblU (u : F) : F :=
  (u ^ 2 - 1) ^ 2 / (4 * u * (u ^ 2 + M.A * u + 1))

variable {M} [M.IsNonsingular]

private theorem four_ne_zero_of_isNonsingular (M : MontgomeryModel F) [M.IsNonsingular] :
    (4 : F) ≠ 0 := by
  have h2 : (2 : F) ≠ 0 := IsNonsingular.two_ne_zero (M := M)
  rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2

/-- A nonzero pair `S` with vanishing cross difference with the coordinate pair of `P` gives its
`u`-coordinate. -/
private theorem u_eq_div_of_cross {P : M.Point} {S : Pair F} (hS : S ≠ 0)
    (h : S.cross (coordinates M.A M.B P) = 0) : P.u = S.x / S.z := by
  have hB : M.B ≠ 0 := IsNonsingular.B_ne_zero
  rcases P with _ | ⟨x, y, hP⟩
  · rw [← Affine.Point.zero_def, coordinates_zero, Pair.cross_def] at h
    simp only [mul_zero, one_mul, zero_sub, neg_eq_zero] at h
    rw [h, div_zero]
    rfl
  · rw [coordinates_some, Pair.cross_def] at h
    have hz : S.z ≠ 0 := fun hz => hS (Pair.eq_zero_iff.mpr
      ⟨(mul_eq_zero.mp (by linear_combination h + x * hz)).resolve_right hB, hz⟩)
    rw [Point.u_some, div_eq_div_iff hB hz]
    linear_combination -h

private theorem cross_coordinates {P : M.Point} (hP : P ≠ 0) :
    (⟨P.u, 1⟩ : Pair F).cross (coordinates M.A M.B P) = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl hP
  · simp only [coordinates_some, Pair.cross_def, Point.u_some, mul_one]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ IsNonsingular.B_ne_zero)

/-- The `u`-coordinate of `2 • Q` is `dblU` of that of `Q`. -/
theorem u_two_nsmul [DecidableEq F] (Q : M.Point) : (2 • Q).u = M.dblU Q.u := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · simp [dblU]
  have h4 := four_ne_zero_of_isNonsingular M
  obtain ⟨hS, h⟩ := double_coordinates_of_cross_eq_zero h4 (mul_comm _ _)
    (by simp [Pair.ne_zero_iff]) (cross_coordinates hQ)
  rw [two_nsmul, u_eq_div_of_cross hS h, double_x, double_z, dblU,
    ← mul_div_mul_left ((Q.u ^ 2 - 1) ^ 2) _ h4]
  dsimp only
  congr 1 <;> ring

/-- The ladder over the bits `bs` maps `u(Q)` to `u(n • Q)` for the integer `n` with these bits,
if `u(Q) ≠ 0`. -/
private theorem ladderBits_eq_u_nsmul [DecidableEq F] {Q : M.Point} (hu : Q.u ≠ 0)
    (bs : List Bool) :
    M.ladderBits bs Q.u = (Nat.ofDigits 2 (bs.reverse.map Bool.toNat) • Q).u := by
  have hB : M.B ≠ 0 := IsNonsingular.B_ne_zero
  have h2 : (2 : F) ≠ 0 := IsNonsingular.two_ne_zero (M := M)
  have h4 := four_ne_zero_of_isNonsingular M
  have hND : 4 * (M.a24 + 1) = (M.A + 2) * 1 := by rw [a24]; field_simp; ring
  have hQ : Q ≠ 0 := fun h => hu (h ▸ Point.u_zero)
  have hQT : Q ≠ twoTorsionPoint M.A hB := fun h =>
    hu (Point.u_eq_zero_iff.mpr (.inr (h.trans M.point_zero_zero.symm)))
  obtain ⟨hU, hcross, -⟩ := (RFC7748.ladderRel_foldl M.a24 Q.u bs).coordinates h2 hB
    one_ne_zero hND (by simp [Pair.ne_zero_iff]) (cross_coordinates hQ) hQ hQT
  exact (u_eq_div_of_cross hU hcross).symm

/-- The ladder over a bit sequence `bs`, most significant first, is `xMul` by the integer
`Nat.ofDigits 2 bs.reverse` with these bits. -/
theorem ladderBits_eq_xMul (bs : List Bool) (u : F) :
    M.ladderBits bs u = M.xMul (Nat.ofDigits 2 (bs.reverse.map Bool.toNat)) u := by
  classical
  rcases eq_or_ne u 0 with rfl | hu
  · rw [xMul_zero_right]
    exact div_eq_zero_iff.mpr
      (.inr ((RFC7748.ladderRel_foldl M.a24 0 bs).z_eq_zero_of_x_eq_zero rfl))
  obtain ⟨c, hc, Q, rfl⟩ := exists_twist_point (M := M) u
  have := M.isNonsingular_twist hc
  rw [xMul_eq_u_nsmul_twist hc]
  exact ladderBits_eq_u_nsmul (M := M.twist c) hu bs

private theorem ofDigits_testBit (k t : ℕ) :
    Nat.ofDigits 2 (((List.range t).reverse.map k.testBit).reverse.map Bool.toNat) =
      k % 2 ^ t := by
  simp only [List.map_reverse, List.reverse_reverse, List.map_map]
  induction t with
  | zero => simp [Nat.mod_one]
  | succ t ih =>
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, ih, List.length_map,
      List.length_range, List.map_singleton, Nat.ofDigits_singleton, Nat.mod_pow_succ,
      Function.comp_apply, Nat.toNat_testBit]

/-- The ladder over `bits` bits of `k` is `xMul` by `k % 2 ^ bits`. -/
theorem ladder_eq_xMul (bits k : ℕ) (u : F) : M.ladder bits k u = M.xMul (k % 2 ^ bits) u := by
  rw [ladder, ladderBits_eq_xMul, ofDigits_testBit]

/-- The ladder over `bits` bits computes `u(k • Q)` on `u(Q)`, for `k < 2 ^ bits`. -/
theorem ladder_eq_u_nsmul [DecidableEq F] (Q : M.Point) {bits k : ℕ} (hk : k < 2 ^ bits) :
    M.ladder bits k Q.u = (k • Q).u := by
  rw [ladder_eq_xMul, Nat.mod_eq_of_lt hk, xMul_eq_u_nsmul]

/-- The ladder of `M` computes `u(k • Q)` for a point `Q` of a twist, too, for `k < 2 ^ bits`. -/
theorem ladder_eq_u_nsmul_twist [DecidableEq F] {c : F} (hc : c ≠ 0) (Q : (M.twist c).Point)
    {bits k : ℕ} (hk : k < 2 ^ bits) : M.ladder bits k Q.u = (k • Q).u := by
  rw [ladder_eq_xMul, Nat.mod_eq_of_lt hk, xMul_eq_u_nsmul_twist hc]

/-- `xMul` by `2 ^ k` is `dblU` iterated `k` times. -/
theorem xMul_two_pow (k : ℕ) (u : F) : M.xMul (2 ^ k) u = M.dblU^[k] u := by
  classical
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc, Q, rfl⟩ := exists_twist_point (M := M) u
    have := M.isNonsingular_twist hc
    rw [pow_succ, xMul_mul, xMul_eq_u_nsmul_twist hc 2, u_two_nsmul, ih,
      Function.iterate_succ_apply]
    rfl

end MontgomeryModel
