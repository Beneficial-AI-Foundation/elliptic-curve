/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BAIF
-/
module

public import EllipticCurve.Montgomery.XOnly
public import TauCeti.AlgebraicGeometry.EllipticCurve.Montgomery.Ladder.Relations
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The Montgomery ladder of RFC 7748

The x-only Montgomery ladder written as the pseudocode of RFC 7748 §5 (conditional swaps, bits
from the top) on projective x-only points `XZ F`, Tau Ceti's raw pairs `(X : Z)`. The formulas
are exposed so that the kernel can evaluate them, and only need a commutative ring; only `toU`
and `M.a24` divide. They are parametrised by the constant `a24 = (A - 2) / 4` rather than by the
model, so the ladder of a twist is the ladder of `M` (`ladder_twist`).

Correctness reduces to Tau Ceti's binary ladder relation `TauCeti.Montgomery.LadderRel`: the RFC
doubling is `double (a24 + 1) 1` and the RFC differential addition is `diffAdd` with the
difference `(u : 1)` (`dbl_eq_double`, `add_eq_diffAdd`), and after the final swap the RFC state
is a derivation of `LadderRel` (`ladderRel_ladderBitsXZ`). Tau Ceti's invariant then gives

* `ladder_eq_u_mod_nsmul`: the ladder over `bits` bits of `k` maps `u(Q)` to
  `u((k % 2 ^ bits) • Q)`, on `M` and on its twists;
* `ladder_eq_xMul`, `ladderBits_eq_xMul`: over a finite field it is the x-only scalar
  multiplication `M.xMul c`. -/

public section

universe u

namespace MontgomeryModel

open WeierstrassCurve TauCeti.Montgomery

/-- A projective x-only point `(U : W)`: the `u`-coordinate `U / W`, with `W = 0` for the
point at infinity. Tau Ceti's raw pair, with fields `x` and `z`. -/
abbrev XZ (F : Type u) : Type u := Pair F

instance XZ.instDecidableEq {F : Type u} [DecidableEq F] : DecidableEq (XZ F) := fun P Q =>
  decidable_of_iff (P.x = Q.x ∧ P.z = Q.z) Pair.ext_iff.symm

namespace XZ

section Swap

variable {F : Type u}

/-- The conditional swap `cswap` of RFC 7748, on a pair of projective points. -/
@[expose] def cswap (swap : Bool) (P Q : XZ F) : XZ F × XZ F :=
  if swap then (Q, P) else (P, Q)

/-- The state of the Montgomery ladder: the RFC's `(x_2 : z_2)`, `(x_3 : z_3)` and the pending
swap bit. -/
structure LadderState (F : Type u) where
  /-- `(x_2 : z_2)`. -/
  R₀ : XZ F
  /-- `(x_3 : z_3)`. -/
  R₁ : XZ F
  /-- The swap bit (the previous scalar bit). -/
  swap : Bool

end Swap

section CommRing

variable {F : Type u} [CommRing F]

/-- x-only doubling, RFC 7748 §5: `A = U + W`, `AA = A²`, `B = U - W`, `BB = B²`,
`E = AA - BB`, result `(AA · BB : E · (AA + a24 · E))`. -/
@[expose] def dbl (a24 : F) (P : XZ F) : XZ F :=
  let A := P.x + P.z
  let AA := A ^ 2
  let B := P.x - P.z
  let BB := B ^ 2
  let E := AA - BB
  ⟨AA * BB, E * (AA + a24 * E)⟩

/-- x-only differential addition, RFC 7748 §5: for `P = (x₂ : z₂)`, `Q = (x₃ : z₃)` and the
affine `u`-coordinate `u₁` of the difference, `A = x₂ + z₂`, `B = x₂ - z₂`, `C = x₃ + z₃`,
`D = x₃ - z₃`, `DA = D · A`, `CB = C · B`, result `((DA + CB)² : u₁ · (DA - CB)²)`. -/
@[expose] def add (P Q : XZ F) (u₁ : F) : XZ F :=
  let A := P.x + P.z
  let B := P.x - P.z
  let C := Q.x + Q.z
  let D := Q.x - Q.z
  let DA := D * A
  let CB := C * B
  ⟨(DA + CB) ^ 2, u₁ * (DA - CB) ^ 2⟩

/-- One iteration of the RFC 7748 ladder at a bit `k_t` of the scalar: `swap ^= k_t`,
`cswap`, `swap = k_t`, then `(x_2 : z_2) ← xDBL`, `(x_3 : z_3) ← xADD` with the base
coordinate `x₁`. -/
@[expose] def ladderStep (a24 x₁ : F) (s : LadderState F) (kt : Bool) : LadderState F :=
  let R := cswap (s.swap ^^ kt) s.R₀ s.R₁
  ⟨dbl a24 R.1, add R.1 R.2 x₁, kt⟩

/-- The ladder loop over the bits `t - 1, …, 0` of `k`, from the top. Structural recursion on
the bit index, so that the kernel can evaluate it. -/
@[expose] def ladderLoop (a24 x₁ : F) (k : ℕ) : ℕ → LadderState F → LadderState F
  | 0, s => s
  | t + 1, s => ladderLoop a24 x₁ k t (ladderStep a24 x₁ s (k.testBit t))

/-- The projective result `(x_2 : z_2)` of the RFC 7748 ladder over `bits` bits of `k` on the
base coordinate `u`: start from `(1 : 0)`, `(u : 1)`, `swap = 0`, run the loop, and apply the
final `cswap`. -/
@[expose] def ladderXZ (a24 : F) (bits k : ℕ) (u : F) : XZ F :=
  let s := ladderLoop a24 u k bits ⟨⟨1, 0⟩, ⟨u, 1⟩, false⟩
  (cswap s.swap s.R₀ s.R₁).1

/-- The projective result of the ladder over a sequence of bits `bs`, most significant first. -/
@[expose] def ladderBitsXZ (a24 : F) (bs : List Bool) (u : F) : XZ F :=
  let s := bs.foldl (ladderStep a24 u) ⟨⟨1, 0⟩, ⟨u, 1⟩, false⟩
  (cswap s.swap s.R₀ s.R₁).1

end CommRing

section Field

variable {F : Type u} [Field F]

/-- The affine `u`-coordinate `U / W`, `0` at infinity. -/
@[expose] def toU (P : XZ F) : F :=
  P.x / P.z

/-- The Montgomery ladder of RFC 7748 §5 on field elements: `x_2 / z_2` after `ladderXZ`, with
`x / 0 = 0` (in `ZMod p` this is the RFC's `x_2 · z_2^(p - 2)`). -/
@[expose] def ladder (a24 : F) (bits k : ℕ) (u : F) : F :=
  (ladderXZ a24 bits k u).toU

/-- The ladder over a sequence of bits, most significant first. -/
@[expose] def ladderBits (a24 : F) (bs : List Bool) (u : F) : F :=
  (ladderBitsXZ a24 bs u).toU

end Field

/-! ### The RFC formulas as Tau Ceti's ladder relation -/

section Relation

variable {F : Type u} [CommRing F]

theorem dbl_eq_double (a24 : F) (P : XZ F) : dbl a24 P = double (a24 + 1) 1 P := by
  ext
  · simp only [dbl, double_x]; ring
  · simp only [dbl, double_z]; ring

theorem add_eq_diffAdd (P Q : XZ F) (u : F) : add P Q u = diffAdd Q P ⟨u, 1⟩ := by
  ext
  · simp only [add, diffAdd_x]; ring
  · simp only [add, diffAdd_z, Pair.cross_def]; ring

/-- The RFC state with its pending swap undone. -/
private def unswap (s : LadderState F) : XZ F × XZ F := cswap s.swap s.R₀ s.R₁

private theorem ladderRel_ladderStep {a24 u : F} {n : ℕ} {s : LadderState F}
    (h : LadderRel (a24 + 1) 1 ⟨u, 1⟩ n (unswap s).1 (unswap s).2) (kt : Bool) :
    LadderRel (a24 + 1) 1 ⟨u, 1⟩ (2 * n + kt.toNat) (unswap (ladderStep a24 u s kt)).1
      (unswap (ladderStep a24 u s kt)).2 := by
  obtain ⟨R₀, R₁, swap⟩ := s
  have key := h.bit kt
  cases swap <;> cases kt <;>
    simpa [unswap, ladderStep, cswap, dbl_eq_double, add_eq_diffAdd, diffAdd_comm] using key

/-- The integer with the big-endian bits `bs`, after the prefix `n`. -/
private def ofBitsBEFrom (n : ℕ) (bs : List Bool) : ℕ :=
  bs.foldl (fun n b => 2 * n + b.toNat) n

private theorem ladderRel_foldl {a24 u : F} (bs : List Bool) :
    ∀ (n : ℕ) (s : LadderState F), LadderRel (a24 + 1) 1 ⟨u, 1⟩ n (unswap s).1 (unswap s).2 →
      LadderRel (a24 + 1) 1 ⟨u, 1⟩ (ofBitsBEFrom n bs)
        (unswap (bs.foldl (ladderStep a24 u) s)).1 (unswap (bs.foldl (ladderStep a24 u) s)).2 := by
  induction bs with
  | nil => exact fun _ _ h => h
  | cons b bs ih => exact fun n s h => ih _ _ (ladderRel_ladderStep h b)

/-- After the final swap, the RFC ladder over the bits `bs` is the first output of a derivation
of Tau Ceti's binary ladder relation at the integer with these bits, from the seed `(u : 1)`. -/
theorem ladderRel_ladderBitsXZ (a24 u : F) (bs : List Bool) :
    ∃ V, LadderRel (a24 + 1) 1 ⟨u, 1⟩ (bs.foldl (fun n b => 2 * n + b.toNat) 0)
      (ladderBitsXZ a24 bs u) V :=
  ⟨_, ladderRel_foldl bs 0 ⟨⟨1, 0⟩, ⟨u, 1⟩, false⟩ .zero⟩

end Relation

/-! ### Bits -/

/-- The ladder loop over the bits `t - 1, …, 0` of `k` is the loop body folded over those bits. -/
theorem ladderLoop_eq_foldl {F : Type u} [CommRing F] (a24 x₁ : F) (k t : ℕ)
    (s : LadderState F) :
    ladderLoop a24 x₁ k t s =
      ((List.range t).reverse.map k.testBit).foldl (ladderStep a24 x₁) s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [ladderLoop, ih, List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, List.foldl_cons]

/-- The ladder over `bits` bits of `k` is the ladder over the bit sequence
`k.testBit (bits - 1), …, k.testBit 0`. -/
theorem ladderXZ_eq_ladderBitsXZ {F : Type u} [CommRing F] (a24 : F) (bits k : ℕ) (u : F) :
    ladderXZ a24 bits k u = ladderBitsXZ a24 ((List.range bits).reverse.map k.testBit) u := by
  simp only [ladderXZ, ladderBitsXZ, ladderLoop_eq_foldl]

private theorem foldl_testBit (k t : ℕ) : ∀ a : ℕ,
    ((List.range t).reverse.map k.testBit).foldl (fun n b => 2 * n + b.toNat) a =
      a * 2 ^ t + k % 2 ^ t := by
  induction t with
  | zero => intro a; simp [Nat.mod_one]
  | succ t ih =>
    intro a
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.foldl_cons, ih, Nat.mod_pow_succ, Nat.toNat_testBit]
    ring

end XZ

/-! ### The ladder of a model -/

variable {F : Type u} [Field F] (M : MontgomeryModel F)

/-- The ladder constant `a24 = (A - 2) / 4` of RFC 7748 (`121665` for Curve25519). -/
@[expose] def a24 : F := (M.A - 2) / 4

/-- The Montgomery ladder of `M` over `bits` bits: `XZ.ladder` at `M.a24`. -/
@[expose] def ladder (bits k : ℕ) (u : F) : F :=
  XZ.ladder M.a24 bits k u

/-- The Montgomery ladder of `M` over a sequence of bits, most significant first. -/
@[expose] def ladderBits (bs : List Bool) (u : F) : F :=
  XZ.ladderBits M.a24 bs u

variable {M}

/-- The twist has the same ladder constant. -/
@[simp] theorem a24_twist (c : F) : (M.twist c).a24 = M.a24 := by
  simp only [a24, twist_A]

/-- The ladder only depends on `A`: the twist has the same ladder. -/
@[simp] theorem ladder_twist (c : F) : (M.twist c).ladder = M.ladder := by
  funext bits k u
  simp only [ladder, a24_twist]

/-- The twist has the same ladder over bit sequences. -/
@[simp] theorem ladderBits_twist (c : F) : (M.twist c).ladderBits = M.ladderBits := by
  funext bs u
  simp only [ladderBits, a24_twist]

/-- The ladder at `u = 0` returns `0`. -/
@[simp] theorem ladderBits_zero (bs : List Bool) : M.ladderBits bs 0 = 0 := by
  obtain ⟨V, h⟩ := XZ.ladderRel_ladderBitsXZ M.a24 0 bs
  rw [ladderBits, XZ.ladderBits, XZ.toU, h.z_eq_zero_of_x_eq_zero rfl, div_zero]

/-- The ladder at `u = 0` returns `0`. -/
@[simp] theorem ladder_zero (bits k : ℕ) : M.ladder bits k 0 = 0 := by
  have := ladderBits_zero (M := M) ((List.range bits).reverse.map k.testBit)
  rwa [ladderBits, XZ.ladderBits, ← XZ.ladderXZ_eq_ladderBitsXZ] at this

section LadderXMul

variable [M.IsNonsingular] [DecidableEq F]

/-- The ladder over the bits `bs`, most significant first, maps `u(Q)` to `u(n • Q)` for the
integer `n` with these bits. -/
theorem ladderBits_eq_u_nsmul (Q : M.Point) (bs : List Bool) :
    M.ladderBits bs Q.u = ((bs.foldl (fun n b => 2 * n + b.toNat) 0) • Q).u := by
  by_cases hu : Q.u = 0
  · rw [u_nsmul_of_u_eq_zero hu, hu, ladderBits_zero]
  set n := bs.foldl (fun n b => 2 * n + b.toNat) 0
  obtain ⟨V, h⟩ := XZ.ladderRel_ladderBitsXZ M.a24 Q.u bs
  have hB : M.B ≠ 0 := IsNonsingular.B_ne_zero
  have h2 : (2 : F) ≠ 0 := IsNonsingular.two_ne_zero (M := M)
  have hND : 4 * (M.a24 + 1) = (M.A + 2) * 1 := by
    have h4 : (4 : F) ≠ 0 := by
      rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    rw [a24]; field_simp; ring
  have hQ0 : Q ≠ 0 := fun h => hu (h ▸ Point.u_zero)
  have hQT : Q ≠ twoTorsionPoint M.A hB := fun h =>
    hu (Point.u_eq_zero_iff.mpr (.inr (h.trans M.point_zero_zero.symm)))
  obtain ⟨x, y, hxy, rfl⟩ : ∃ x y h, Q = .some x y h := by
    rcases Q with _ | ⟨x, y, hh⟩
    · exact absurd rfl hQ0
    · exact ⟨x, y, hh, rfl⟩
  have hSP : (⟨Point.u (M := M) (.some x y hxy), 1⟩ : Pair F).cross
      (coordinates M.A M.B (.some x y hxy)) = 0 := by
    rw [coordinates_some, Pair.cross_def, Point.u_some]
    field_simp
    ring
  have hz := h.z_eq_zero_iff h2 hB one_ne_zero hND (by simp [Pair.ne_zero_iff]) hSP
  have hcross := (h.cross_coordinates_eq_zero hND hSP).1
  rw [ladderBits, XZ.ladderBits]
  generalize XZ.ladderBitsXZ M.a24 bs _ = U at hz hcross
  by_cases hU : U.z = 0
  · rw [XZ.toU, hU, div_zero, (hz.mp hU).resolve_right hQT, Point.u_zero]
  · rcases hnQ : n • Affine.Point.some x y hxy with _ | ⟨x', y', h'⟩
    · exact absurd (hz.mpr (.inl hnQ)) hU
    · rw [hnQ, coordinates_some, Pair.cross_def] at hcross
      rw [XZ.toU, Point.u_some, div_eq_div_iff hU hB]
      linear_combination hcross

/-- The ladder over `bits` bits computes `u((k % 2 ^ bits) • Q)` on `u(Q)`, for every point `Q`
and every `k`. -/
theorem ladder_eq_u_mod_nsmul (Q : M.Point) (bits k : ℕ) :
    M.ladder bits k Q.u = ((k % 2 ^ bits) • Q).u := by
  have := ladderBits_eq_u_nsmul Q ((List.range bits).reverse.map k.testBit)
  rwa [ladderBits, XZ.ladderBits, ← XZ.ladderXZ_eq_ladderBitsXZ, XZ.foldl_testBit, zero_mul,
    zero_add] at this

/-- The ladder over `bits` bits computes `u(k • Q)` on `u(Q)`, for `k < 2 ^ bits`. -/
theorem ladder_eq_u_nsmul (Q : M.Point) {bits k : ℕ} (hk : k < 2 ^ bits) :
    M.ladder bits k Q.u = (k • Q).u := by
  rw [ladder_eq_u_mod_nsmul, Nat.mod_eq_of_lt hk]

omit [M.IsNonsingular] in
/-- The ladder of `M` computes `u(k • Q)` for a point `Q` of a twist, too, for `k < 2 ^ bits`. -/
theorem ladder_eq_u_nsmul_twist {c : F} [(M.twist c).IsNonsingular] (Q : (M.twist c).Point)
    {bits k : ℕ} (hk : k < 2 ^ bits) : M.ladder bits k Q.u = (k • Q).u := by
  rw [← ladder_twist c]
  exact ladder_eq_u_nsmul Q hk

omit [DecidableEq F] in
/-- Over a finite field, the ladder is `xMul` for a non-square `c` and `k < 2 ^ bits`. -/
theorem ladder_eq_xMul [Finite F] {c : F} (hc : ¬ IsSquare c) {bits k : ℕ} (hk : k < 2 ^ bits)
    (u : F) : M.ladder bits k u = M.xMul c k u := by
  classical
  have := M.isNonsingular_twist (c := c) fun h => hc (h ▸ .zero)
  rcases exists_point_u_or_twist (M := M) hc u with ⟨Q, rfl⟩ | ⟨Q, rfl⟩
  · rw [ladder_eq_u_nsmul Q hk, xMul_eq_u_nsmul]
  · rw [ladder_eq_u_nsmul_twist Q hk, xMul_eq_u_nsmul_twist hc]

private theorem foldl_eq_ofDigits (bs : List Bool) :
    bs.foldl (fun n b => 2 * n + b.toNat) 0 = Nat.ofDigits 2 (bs.reverse.map Bool.toNat) := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton bs b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.map_cons, Nat.ofDigits_cons, ih]
    ring

omit [DecidableEq F] in
/-- Over a finite field, the ladder over a bit sequence `bs`, most significant first, is `xMul`
for a non-square `c` at the integer `n = Nat.ofDigits 2 bs.reverse` with these bits. -/
theorem ladderBits_eq_xMul [Finite F] {c : F} (hc : ¬ IsSquare c) (bs : List Bool) (u : F) :
    M.ladderBits bs u = M.xMul c (Nat.ofDigits 2 (bs.reverse.map Bool.toNat)) u := by
  classical
  have := M.isNonsingular_twist (c := c) fun h => hc (h ▸ .zero)
  rw [← foldl_eq_ofDigits]
  rcases exists_point_u_or_twist (M := M) hc u with ⟨Q, rfl⟩ | ⟨Q, rfl⟩
  · rw [ladderBits_eq_u_nsmul, xMul_eq_u_nsmul]
  · rw [← ladderBits_twist c, ladderBits_eq_u_nsmul, xMul_eq_u_nsmul_twist hc]

end LadderXMul

end MontgomeryModel
