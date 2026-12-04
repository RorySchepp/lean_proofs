import LeanProofs.Bounded.E0

/-!
# A computable model of dyadic Gaussian matrices

The kernel evaluates `Nat` arithmetic on literals natively (GMP), while `Int` arithmetic goes
through several layers of definitions.  Here a Gaussian integer is `GN`, four naturals
`(rp - rn) + (ip - iN) i`, and a `4 × 4` matrix is a structure `ZM` of sixteen entries, so
products need no list traversal.  `toMatS e A` is the matrix `A / 2ᵉ` over `GaussRat`; it
commutes with products and conjugate transposes.  Integrality of a product is checked mod
`MR = 2¹⁶` (`ZR`, `rmul`, `rdiv`): `RelM A R` says that `R` is `A` mod `MR`, and
`isIntMat4_of_rdiv` gives integrality.  This is the model used by the near-one certificates
(`PairCerts*`).
-/

namespace TwoLevel.Bounded

open GaussRat Matrix TwoLevel.ThreeWire

/-- The Gaussian integer `(rp - rn) + (ip - iN) i`. -/
structure GN where
  rp : ℕ
  rn : ℕ
  ip : ℕ
  iN : ℕ

namespace GN

/-- The real part. -/
def re (a : GN) : ℤ := (a.rp : ℤ) - a.rn

/-- The imaginary part. -/
def im (a : GN) : ℤ := (a.ip : ℤ) - a.iN

/-- Product. -/
def mul (a b : GN) : GN :=
  ⟨a.rp * b.rp + a.rn * b.rn + a.ip * b.iN + a.iN * b.ip,
    a.rp * b.rn + a.rn * b.rp + a.ip * b.ip + a.iN * b.iN,
    a.rp * b.ip + a.rn * b.iN + a.ip * b.rp + a.iN * b.rn,
    a.rp * b.iN + a.rn * b.ip + a.ip * b.rn + a.iN * b.rp⟩

/-- Sum. -/
def add (a b : GN) : GN := ⟨a.rp + b.rp, a.rn + b.rn, a.ip + b.ip, a.iN + b.iN⟩

/-- Complex conjugate. -/
def conj (a : GN) : GN := ⟨a.rp, a.rn, a.iN, a.ip⟩

@[simp] theorem re_mul (a b : GN) : (mul a b).re = a.re * b.re - a.im * b.im := by
  simp only [re, im, mul]; push_cast; ring

@[simp] theorem im_mul (a b : GN) : (mul a b).im = a.re * b.im + a.im * b.re := by
  simp only [re, im, mul]; push_cast; ring

@[simp] theorem re_add (a b : GN) : (add a b).re = a.re + b.re := by
  simp only [re, add]; push_cast; ring

@[simp] theorem im_add (a b : GN) : (add a b).im = a.im + b.im := by
  simp only [im, add]; push_cast; ring

@[simp] theorem re_conj (a : GN) : (conj a).re = a.re := rfl

@[simp] theorem im_conj (a : GN) : (conj a).im = -a.im := by
  simp only [im, conj]; ring

end GN

/-- A `4 × 4` matrix of Gaussian integers. -/
structure ZM where
  e00 : GN
  e01 : GN
  e02 : GN
  e03 : GN
  e10 : GN
  e11 : GN
  e12 : GN
  e13 : GN
  e20 : GN
  e21 : GN
  e22 : GN
  e23 : GN
  e30 : GN
  e31 : GN
  e32 : GN
  e33 : GN

/-- The entry `(i, j)`. -/
def ZM.get (A : ZM) : Fin 4 → Fin 4 → GN
  | 0, 0 => A.e00
  | 0, 1 => A.e01
  | 0, 2 => A.e02
  | 0, 3 => A.e03
  | 1, 0 => A.e10
  | 1, 1 => A.e11
  | 1, 2 => A.e12
  | 1, 3 => A.e13
  | 2, 0 => A.e20
  | 2, 1 => A.e21
  | 2, 2 => A.e22
  | 2, 3 => A.e23
  | 3, 0 => A.e30
  | 3, 1 => A.e31
  | 3, 2 => A.e32
  | 3, 3 => A.e33

/-- Product. -/
def zmul (A B : ZM) : ZM :=
  ⟨GN.add (GN.add (GN.mul A.e00 B.e00) (GN.mul A.e01 B.e10)) (GN.add (GN.mul A.e02 B.e20) (GN.mul A.e03 B.e30)),
    GN.add (GN.add (GN.mul A.e00 B.e01) (GN.mul A.e01 B.e11)) (GN.add (GN.mul A.e02 B.e21) (GN.mul A.e03 B.e31)),
    GN.add (GN.add (GN.mul A.e00 B.e02) (GN.mul A.e01 B.e12)) (GN.add (GN.mul A.e02 B.e22) (GN.mul A.e03 B.e32)),
    GN.add (GN.add (GN.mul A.e00 B.e03) (GN.mul A.e01 B.e13)) (GN.add (GN.mul A.e02 B.e23) (GN.mul A.e03 B.e33)),
    GN.add (GN.add (GN.mul A.e10 B.e00) (GN.mul A.e11 B.e10)) (GN.add (GN.mul A.e12 B.e20) (GN.mul A.e13 B.e30)),
    GN.add (GN.add (GN.mul A.e10 B.e01) (GN.mul A.e11 B.e11)) (GN.add (GN.mul A.e12 B.e21) (GN.mul A.e13 B.e31)),
    GN.add (GN.add (GN.mul A.e10 B.e02) (GN.mul A.e11 B.e12)) (GN.add (GN.mul A.e12 B.e22) (GN.mul A.e13 B.e32)),
    GN.add (GN.add (GN.mul A.e10 B.e03) (GN.mul A.e11 B.e13)) (GN.add (GN.mul A.e12 B.e23) (GN.mul A.e13 B.e33)),
    GN.add (GN.add (GN.mul A.e20 B.e00) (GN.mul A.e21 B.e10)) (GN.add (GN.mul A.e22 B.e20) (GN.mul A.e23 B.e30)),
    GN.add (GN.add (GN.mul A.e20 B.e01) (GN.mul A.e21 B.e11)) (GN.add (GN.mul A.e22 B.e21) (GN.mul A.e23 B.e31)),
    GN.add (GN.add (GN.mul A.e20 B.e02) (GN.mul A.e21 B.e12)) (GN.add (GN.mul A.e22 B.e22) (GN.mul A.e23 B.e32)),
    GN.add (GN.add (GN.mul A.e20 B.e03) (GN.mul A.e21 B.e13)) (GN.add (GN.mul A.e22 B.e23) (GN.mul A.e23 B.e33)),
    GN.add (GN.add (GN.mul A.e30 B.e00) (GN.mul A.e31 B.e10)) (GN.add (GN.mul A.e32 B.e20) (GN.mul A.e33 B.e30)),
    GN.add (GN.add (GN.mul A.e30 B.e01) (GN.mul A.e31 B.e11)) (GN.add (GN.mul A.e32 B.e21) (GN.mul A.e33 B.e31)),
    GN.add (GN.add (GN.mul A.e30 B.e02) (GN.mul A.e31 B.e12)) (GN.add (GN.mul A.e32 B.e22) (GN.mul A.e33 B.e32)),
    GN.add (GN.add (GN.mul A.e30 B.e03) (GN.mul A.e31 B.e13)) (GN.add (GN.mul A.e32 B.e23) (GN.mul A.e33 B.e33))⟩

/-- Conjugate transpose. -/
def zct (A : ZM) : ZM :=
  ⟨A.e00.conj, A.e10.conj, A.e20.conj, A.e30.conj, A.e01.conj, A.e11.conj, A.e21.conj, A.e31.conj, A.e02.conj, A.e12.conj, A.e22.conj, A.e32.conj, A.e03.conj, A.e13.conj, A.e23.conj, A.e33.conj⟩

/-- The identity. -/
def zone : ZM :=
  ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩

/-- The matrix `A / 2ᵉ`. -/
def toMatS (e : ℕ) (A : ZM) : Mat 4 :=
  fun i j => ⟨((A.get i j).re : ℚ) / 2 ^ e, ((A.get i j).im : ℚ) / 2 ^ e⟩

theorem get_mul (A B : ZM) (i j : Fin 4) :
    (zmul A B).get i j = GN.add (GN.add (GN.mul (A.get i 0) (B.get 0 j)) (GN.mul (A.get i 1) (B.get 1 j)))
      (GN.add (GN.mul (A.get i 2) (B.get 2 j)) (GN.mul (A.get i 3) (B.get 3 j))) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem get_ct (A : ZM) (i j : Fin 4) : (zct A).get i j = (A.get j i).conj := by
  fin_cases i <;> fin_cases j <;> rfl

theorem toMatS_mul (a b : ℕ) (A B : ZM) :
    toMatS a A * toMatS b B = toMatS (a + b) (zmul A B) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [toMatS, get_mul, GN.re_add, GN.im_add, GN.re_mul, GN.im_mul]
  ext <;> simp [pow_add] <;> field_simp <;> ring

theorem toMatS_ct (a : ℕ) (A : ZM) : (toMatS a A)ᴴ = toMatS a (zct A) := by
  refine Matrix.ext fun i j => ?_
  simp only [conjTranspose_apply, toMatS, get_ct, GN.re_conj, GN.im_conj]
  ext <;> simp [neg_div]

theorem toMatS_one : toMatS 0 zone = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> ext <;> simp [toMatS, zone, ZM.get, GN.re, GN.im]

/-! ### The model mod `2¹⁶`

A certificate only asks for divisibility by `2ᵉ` with `e ≤ 16`, so the products can be computed
mod `MR = 2¹⁶`: `GR` holds the two parts of a Gaussian integer mod `MR` (subtraction is
multiplication by `MR - 1`), and `RelM A R` says that `R` is `A` mod `MR`.  This keeps the
numbers small and needs a quarter of the operations of `ZM`. -/

/-- The modulus. -/
def MR : ℕ := 2 ^ 16

/-- A Gaussian integer mod `MR`. -/
structure GR where
  re : ℕ
  im : ℕ

namespace GR

/-- Product. -/
def mul (a b : GR) : GR :=
  ⟨(a.re * b.re + (MR - 1) * (a.im * b.im)) % MR, (a.re * b.im + a.im * b.re) % MR⟩

/-- Sum. -/
def add (a b : GR) : GR := ⟨(a.re + b.re) % MR, (a.im + b.im) % MR⟩

/-- Complex conjugate. -/
def conj (a : GR) : GR := ⟨a.re, (MR - 1) * a.im % MR⟩

/-- Both parts are divisible by `m`. -/
def dvd (m : ℕ) (a : GR) : Bool := a.re % m == 0 && a.im % m == 0

end GR

/-- The reduction of `x` mod `MR`. -/
def GN.red (x : GN) : GR := ⟨(x.rp + (MR - 1) * x.rn) % MR, (x.ip + (MR - 1) * x.iN) % MR⟩

/-- `y` is `x` mod `MR`. -/
def RelG (x : GN) (y : GR) : Prop :=
  ((x.re : ℤ) : ZMod MR) = (y.re : ZMod MR) ∧ ((x.im : ℤ) : ZMod MR) = (y.im : ZMod MR)

theorem MR_sub_one : ((MR - 1 : ℕ) : ZMod MR) = -1 := by
  rw [Nat.cast_sub (by unfold MR; norm_num), ZMod.natCast_self]; ring

theorem relG_red (x : GN) : RelG x x.red := by
  refine ⟨?_, ?_⟩ <;> simp only [GN.red, GN.re, GN.im, ZMod.natCast_mod, Nat.cast_add,
    Nat.cast_mul, MR_sub_one] <;> push_cast <;> ring

theorem RelG.mul {x x' : GN} {y y' : GR} (h : RelG x y) (h' : RelG x' y') :
    RelG (GN.mul x x') (GR.mul y y') := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨h1', h2'⟩ := h'
  refine ⟨?_, ?_⟩ <;> simp only [GN.re_mul, GN.im_mul, GR.mul, ZMod.natCast_mod, Nat.cast_add,
    Nat.cast_mul, MR_sub_one, Int.cast_add, Int.cast_mul, Int.cast_sub, h1, h2, h1', h2']
  ring

theorem RelG.add {x x' : GN} {y y' : GR} (h : RelG x y) (h' : RelG x' y') :
    RelG (GN.add x x') (GR.add y y') := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨h1', h2'⟩ := h'
  refine ⟨?_, ?_⟩ <;> simp only [GN.re_add, GN.im_add, GR.add, ZMod.natCast_mod, Nat.cast_add,
    Int.cast_add, h1, h2, h1', h2']

theorem RelG.conj {x : GN} {y : GR} (h : RelG x y) : RelG x.conj y.conj := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩ <;> simp only [GN.re_conj, GN.im_conj, GR.conj, ZMod.natCast_mod,
    Nat.cast_mul, MR_sub_one, Int.cast_neg, h1, h2]
  ring

theorem RelG.dvd {x : GN} {y : GR} {e : ℕ} (he : e ≤ 16) (h : RelG x y) (hd : y.dvd (2 ^ e) = true) :
    ((2 ^ e : ℕ) : ℤ) ∣ x.re ∧ ((2 ^ e : ℕ) : ℤ) ∣ x.im := by
  simp only [GR.dvd, Bool.and_eq_true, beq_iff_eq] at hd
  have hM : ((2 ^ e : ℕ) : ℤ) ∣ (MR : ℤ) := by
    unfold MR; exact_mod_cast Nat.pow_dvd_pow 2 he
  have key : ∀ (a : ℤ) (b : ℕ), (a : ZMod MR) = (b : ZMod MR) → b % 2 ^ e = 0 →
      ((2 ^ e : ℕ) : ℤ) ∣ a := by
    intro a b hab hb
    have h1 : (MR : ℤ) ∣ a - b := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hab]; ring
    have h2 : ((2 ^ e : ℕ) : ℤ) ∣ (b : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero hb
    have := dvd_add (hM.trans h1) h2
    simpa using this
  exact ⟨key _ _ h.1 hd.1, key _ _ h.2 hd.2⟩

/-- A `4 × 4` matrix of Gaussian integers mod `MR`. -/
structure ZR where
  e00 : GR
  e01 : GR
  e02 : GR
  e03 : GR
  e10 : GR
  e11 : GR
  e12 : GR
  e13 : GR
  e20 : GR
  e21 : GR
  e22 : GR
  e23 : GR
  e30 : GR
  e31 : GR
  e32 : GR
  e33 : GR

/-- The entry `(i, j)`. -/
def ZR.get (A : ZR) : Fin 4 → Fin 4 → GR
  | 0, 0 => A.e00
  | 0, 1 => A.e01
  | 0, 2 => A.e02
  | 0, 3 => A.e03
  | 1, 0 => A.e10
  | 1, 1 => A.e11
  | 1, 2 => A.e12
  | 1, 3 => A.e13
  | 2, 0 => A.e20
  | 2, 1 => A.e21
  | 2, 2 => A.e22
  | 2, 3 => A.e23
  | 3, 0 => A.e30
  | 3, 1 => A.e31
  | 3, 2 => A.e32
  | 3, 3 => A.e33

/-- Product. -/
def rmul (A B : ZR) : ZR :=
  ⟨GR.add (GR.add (GR.mul A.e00 B.e00) (GR.mul A.e01 B.e10)) (GR.add (GR.mul A.e02 B.e20) (GR.mul A.e03 B.e30)),
    GR.add (GR.add (GR.mul A.e00 B.e01) (GR.mul A.e01 B.e11)) (GR.add (GR.mul A.e02 B.e21) (GR.mul A.e03 B.e31)),
    GR.add (GR.add (GR.mul A.e00 B.e02) (GR.mul A.e01 B.e12)) (GR.add (GR.mul A.e02 B.e22) (GR.mul A.e03 B.e32)),
    GR.add (GR.add (GR.mul A.e00 B.e03) (GR.mul A.e01 B.e13)) (GR.add (GR.mul A.e02 B.e23) (GR.mul A.e03 B.e33)),
    GR.add (GR.add (GR.mul A.e10 B.e00) (GR.mul A.e11 B.e10)) (GR.add (GR.mul A.e12 B.e20) (GR.mul A.e13 B.e30)),
    GR.add (GR.add (GR.mul A.e10 B.e01) (GR.mul A.e11 B.e11)) (GR.add (GR.mul A.e12 B.e21) (GR.mul A.e13 B.e31)),
    GR.add (GR.add (GR.mul A.e10 B.e02) (GR.mul A.e11 B.e12)) (GR.add (GR.mul A.e12 B.e22) (GR.mul A.e13 B.e32)),
    GR.add (GR.add (GR.mul A.e10 B.e03) (GR.mul A.e11 B.e13)) (GR.add (GR.mul A.e12 B.e23) (GR.mul A.e13 B.e33)),
    GR.add (GR.add (GR.mul A.e20 B.e00) (GR.mul A.e21 B.e10)) (GR.add (GR.mul A.e22 B.e20) (GR.mul A.e23 B.e30)),
    GR.add (GR.add (GR.mul A.e20 B.e01) (GR.mul A.e21 B.e11)) (GR.add (GR.mul A.e22 B.e21) (GR.mul A.e23 B.e31)),
    GR.add (GR.add (GR.mul A.e20 B.e02) (GR.mul A.e21 B.e12)) (GR.add (GR.mul A.e22 B.e22) (GR.mul A.e23 B.e32)),
    GR.add (GR.add (GR.mul A.e20 B.e03) (GR.mul A.e21 B.e13)) (GR.add (GR.mul A.e22 B.e23) (GR.mul A.e23 B.e33)),
    GR.add (GR.add (GR.mul A.e30 B.e00) (GR.mul A.e31 B.e10)) (GR.add (GR.mul A.e32 B.e20) (GR.mul A.e33 B.e30)),
    GR.add (GR.add (GR.mul A.e30 B.e01) (GR.mul A.e31 B.e11)) (GR.add (GR.mul A.e32 B.e21) (GR.mul A.e33 B.e31)),
    GR.add (GR.add (GR.mul A.e30 B.e02) (GR.mul A.e31 B.e12)) (GR.add (GR.mul A.e32 B.e22) (GR.mul A.e33 B.e32)),
    GR.add (GR.add (GR.mul A.e30 B.e03) (GR.mul A.e31 B.e13)) (GR.add (GR.mul A.e32 B.e23) (GR.mul A.e33 B.e33))⟩

/-- Conjugate transpose. -/
def rct (A : ZR) : ZR :=
  ⟨A.e00.conj, A.e10.conj, A.e20.conj, A.e30.conj, A.e01.conj, A.e11.conj, A.e21.conj, A.e31.conj, A.e02.conj, A.e12.conj, A.e22.conj, A.e32.conj, A.e03.conj, A.e13.conj, A.e23.conj, A.e33.conj⟩

/-- The reduction mod `MR`. -/
def zred (A : ZM) : ZR :=
  ⟨A.e00.red, A.e01.red, A.e02.red, A.e03.red, A.e10.red, A.e11.red, A.e12.red, A.e13.red, A.e20.red, A.e21.red, A.e22.red, A.e23.red, A.e30.red, A.e31.red, A.e32.red, A.e33.red⟩

/-- All entries are divisible by `2ᵉ`. -/
def rdiv (e : ℕ) (A : ZR) : Bool :=
  A.e00.dvd (2 ^ e) && A.e01.dvd (2 ^ e) && A.e02.dvd (2 ^ e) && A.e03.dvd (2 ^ e) && A.e10.dvd (2 ^ e) && A.e11.dvd (2 ^ e) && A.e12.dvd (2 ^ e) && A.e13.dvd (2 ^ e) && A.e20.dvd (2 ^ e) && A.e21.dvd (2 ^ e) && A.e22.dvd (2 ^ e) && A.e23.dvd (2 ^ e) && A.e30.dvd (2 ^ e) && A.e31.dvd (2 ^ e) && A.e32.dvd (2 ^ e) && A.e33.dvd (2 ^ e)

/-- `R` is `A` mod `MR`. -/
def RelM (A : ZM) (R : ZR) : Prop := ∀ i j, RelG (A.get i j) (R.get i j)

theorem rget_mul (A B : ZR) (i j : Fin 4) :
    (rmul A B).get i j = GR.add (GR.add (GR.mul (A.get i 0) (B.get 0 j)) (GR.mul (A.get i 1) (B.get 1 j)))
      (GR.add (GR.mul (A.get i 2) (B.get 2 j)) (GR.mul (A.get i 3) (B.get 3 j))) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem rget_ct (A : ZR) (i j : Fin 4) : (rct A).get i j = (A.get j i).conj := by
  fin_cases i <;> fin_cases j <;> rfl

theorem rget_red (A : ZM) (i j : Fin 4) : (zred A).get i j = (A.get i j).red := by
  fin_cases i <;> fin_cases j <;> rfl

theorem relM_red (A : ZM) : RelM A (zred A) := fun i j => by
  rw [rget_red]; exact relG_red _

theorem RelM.mul {A B : ZM} {R S : ZR} (hA : RelM A R) (hB : RelM B S) :
    RelM (zmul A B) (rmul R S) := fun i j => by
  rw [get_mul, rget_mul]
  exact (((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))).add
    (((hA i 2).mul (hB 2 j)).add ((hA i 3).mul (hB 3 j)))

theorem RelM.ct {A : ZM} {R : ZR} (hA : RelM A R) : RelM (zct A) (rct R) := fun i j => by
  rw [get_ct, rget_ct]; exact (hA j i).conj

theorem rdiv_spec {e : ℕ} {A : ZR} (h : rdiv e A = true) (i j : Fin 4) :
    (A.get i j).dvd (2 ^ e) = true := by
  simp only [rdiv, Bool.and_eq_true] at h
  fin_cases i <;> fin_cases j <;> simp only [ZR.get] <;> tauto

theorem isIntMat4_of_rdiv {e : ℕ} {A : ZM} {R : ZR} (he : e ≤ 16) (hR : RelM A R)
    (h : rdiv e R = true) : IsIntMat4 (toMatS e A) := by
  intro i j
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := (hR i j).dvd he (rdiv_spec h i j)
  have h2 : (2 : ℚ) ^ e ≠ 0 := pow_ne_zero _ two_ne_zero
  push_cast at hc hd
  refine ⟨?_, ?_⟩
  · show IsIntQ (((A.get i j).re : ℚ) / 2 ^ e)
    rw [hc]; push_cast; rw [mul_div_cancel_left₀ _ h2]; exact isIntQ_intCast c
  · show IsIntQ (((A.get i j).im : ℚ) / 2 ^ e)
    rw [hd]; push_cast; rw [mul_div_cancel_left₀ _ h2]; exact isIntQ_intCast d

end TwoLevel.Bounded
