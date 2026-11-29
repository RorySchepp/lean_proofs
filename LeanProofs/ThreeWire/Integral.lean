import LeanProofs.GaussRat.InnerProduct

/-!
# 2-integral Gaussian rationals and reduction mod `π = 1 + i`

`R = ℤ₍₂₎[i]` is modelled by the predicate `IsInt`: real and imaginary parts have
odd denominators.  Reduction mod `π` is the map `red : R → 𝔽₂`,
`a + b i ↦ a + b (mod 2)`.
-/

namespace TwoLevel.ThreeWire

open GaussRat

/-! ## Rationals with odd denominator -/

/-- A rational is 2-integral if its denominator is odd. -/
def IsIntQ (q : ℚ) : Prop := Odd q.den

/-- Reduction of a 2-integral rational mod 2 (meaningful when the denominator is odd). -/
def redQ (q : ℚ) : ZMod 2 := (q.num : ZMod 2)

theorem two_eq_zero : (2 : ZMod 2) = 0 := rfl

theorem den_cast_eq_one {q : ℚ} (h : IsIntQ q) : ((q.den : ℕ) : ZMod 2) = 1 :=
  (ZMod.natCast_eq_one_iff_odd).mpr h

theorem IsIntQ.add {q r : ℚ} (hq : IsIntQ q) (hr : IsIntQ r) : IsIntQ (q + r) :=
  Odd.of_dvd_nat (Odd.mul hq hr) (Rat.add_den_dvd q r)

theorem IsIntQ.mul {q r : ℚ} (hq : IsIntQ q) (hr : IsIntQ r) : IsIntQ (q * r) :=
  Odd.of_dvd_nat (Odd.mul hq hr) (Rat.mul_den_dvd q r)

theorem IsIntQ.neg {q : ℚ} (hq : IsIntQ q) : IsIntQ (-q) := by
  unfold IsIntQ; rwa [Rat.den_neg_eq_den]

theorem IsIntQ.sub {q r : ℚ} (hq : IsIntQ q) (hr : IsIntQ r) : IsIntQ (q - r) := by
  rw [sub_eq_add_neg]; exact hq.add hr.neg

theorem isIntQ_intCast (k : ℤ) : IsIntQ k := by
  unfold IsIntQ; rw [Rat.den_intCast]; exact odd_one

theorem isIntQ_zero : IsIntQ 0 := by simpa using isIntQ_intCast 0

theorem isIntQ_one : IsIntQ 1 := by simpa using isIntQ_intCast 1

theorem redQ_add {q r : ℚ} (hq : IsIntQ q) (hr : IsIntQ r) :
    redQ (q + r) = redQ q + redQ r := by
  have h := congrArg (Int.cast : ℤ → ZMod 2) (Rat.add_num_den' q r)
  push_cast at h
  rw [den_cast_eq_one hq, den_cast_eq_one hr, den_cast_eq_one (hq.add hr)] at h
  simpa [redQ] using h

theorem redQ_mul {q r : ℚ} (hq : IsIntQ q) (hr : IsIntQ r) :
    redQ (q * r) = redQ q * redQ r := by
  have h := congrArg (Int.cast : ℤ → ZMod 2) (Rat.mul_num_den' q r)
  push_cast at h
  rw [den_cast_eq_one hq, den_cast_eq_one hr, den_cast_eq_one (hq.mul hr)] at h
  simpa [redQ] using h

theorem redQ_neg (q : ℚ) : redQ (-q) = redQ q := by
  simp only [redQ, Rat.num_neg_eq_neg_num, Int.cast_neg]
  exact ZMod.neg_eq_self_mod_two _

theorem redQ_sub {q r : ℚ} (hq : IsIntQ q) (hr : IsIntQ r) :
    redQ (q - r) = redQ q + redQ r := by
  rw [sub_eq_add_neg, redQ_add hq hr.neg, redQ_neg]

@[simp] theorem redQ_zero : redQ 0 = 0 := by simp [redQ]

@[simp] theorem redQ_one : redQ 1 = 1 := by simp [redQ]

/-- A 2-integral rational is divisible by 2 (in `ℤ₍₂₎`) iff it reduces to `0`. -/
theorem isIntQ_half_iff {q : ℚ} (hq : IsIntQ q) : IsIntQ (q / 2) ↔ redQ q = 0 := by
  constructor
  · intro h
    have e := congrArg (Int.cast : ℤ → ZMod 2) (Rat.mul_num_den' 2 (q / 2))
    have h2 : (2 : ℚ) * (q / 2) = q := by ring
    rw [h2] at e
    push_cast at e
    rw [den_cast_eq_one h, den_cast_eq_one hq] at e
    simp only [Rat.num_ofNat, Rat.den_ofNat, Nat.cast_one, mul_one] at e
    simpa [redQ, two_eq_zero] using e
  · intro h
    obtain ⟨k, hk⟩ : (2 : ℤ) ∣ q.num := by
      have : ((q.num : ℤ) : ZMod 2) = 0 := h
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp this
    have hq2 : q / 2 = Rat.divInt k q.den := by
      rw [Rat.divInt_eq_div]
      conv_lhs => rw [← Rat.num_div_den q, hk]
      push_cast
      ring
    have hd : ((q / 2).den : ℤ) ∣ (q.den : ℤ) := by rw [hq2]; exact Rat.den_dvd k q.den
    exact Odd.of_dvd_nat hq (Int.natCast_dvd_natCast.mp hd)

/-! ## Gaussian rationals -/

/-- `z ∈ R = ℤ₍₂₎[i]`. -/
def IsInt (z : GaussRat) : Prop := IsIntQ z.re ∧ IsIntQ z.im

/-- Reduction mod `π = 1 + i`, `R → 𝔽₂`. -/
def red (z : GaussRat) : ZMod 2 := redQ z.re + redQ z.im

/-- `π = 1 + i`. -/
def piG : GaussRat := ⟨1, 1⟩

/-- `π⁻¹ = (1 - i) / 2`. -/
def piInv : GaussRat := ⟨1 / 2, -1 / 2⟩

theorem piG_mul_piInv : piG * piInv = 1 := by
  ext <;> simp [piG, piInv] <;> norm_num

theorem piInv_mul_piG : piInv * piG = 1 := by rw [mul_comm, piG_mul_piInv]

theorem IsInt.add {z w : GaussRat} (hz : IsInt z) (hw : IsInt w) : IsInt (z + w) :=
  ⟨hz.1.add hw.1, hz.2.add hw.2⟩

theorem IsInt.neg {z : GaussRat} (hz : IsInt z) : IsInt (-z) := ⟨hz.1.neg, hz.2.neg⟩

theorem IsInt.sub {z w : GaussRat} (hz : IsInt z) (hw : IsInt w) : IsInt (z - w) :=
  ⟨hz.1.sub hw.1, hz.2.sub hw.2⟩

theorem IsInt.mul {z w : GaussRat} (hz : IsInt z) (hw : IsInt w) : IsInt (z * w) :=
  ⟨(hz.1.mul hw.1).sub (hz.2.mul hw.2), (hz.1.mul hw.2).add (hz.2.mul hw.1)⟩

theorem IsInt.star {z : GaussRat} (hz : IsInt z) : IsInt (star z) := ⟨hz.1, hz.2.neg⟩

theorem isInt_star_iff {z : GaussRat} : IsInt (star z) ↔ IsInt z :=
  ⟨fun h => by simpa using h.star, IsInt.star⟩

theorem isInt_zero : IsInt 0 := ⟨isIntQ_zero, isIntQ_zero⟩

theorem isInt_one : IsInt 1 := ⟨isIntQ_one, isIntQ_zero⟩

theorem isInt_I : IsInt I := ⟨isIntQ_zero, isIntQ_one⟩

theorem isInt_piG : IsInt piG := ⟨isIntQ_one, isIntQ_one⟩

theorem red_add {z w : GaussRat} (hz : IsInt z) (hw : IsInt w) : red (z + w) = red z + red w := by
  simp only [red, re_add, im_add, redQ_add hz.1 hw.1, redQ_add hz.2 hw.2]; ring

theorem red_neg (z : GaussRat) : red (-z) = red z := by simp [red, redQ_neg]

theorem red_sub {z w : GaussRat} (hz : IsInt z) (hw : IsInt w) : red (z - w) = red z + red w := by
  rw [sub_eq_add_neg, red_add hz hw.neg, red_neg]

theorem red_mul {z w : GaussRat} (hz : IsInt z) (hw : IsInt w) : red (z * w) = red z * red w := by
  simp only [red, re_mul, im_mul]
  rw [redQ_sub (hz.1.mul hw.1) (hz.2.mul hw.2), redQ_add (hz.1.mul hw.2) (hz.2.mul hw.1),
    redQ_mul hz.1 hw.1, redQ_mul hz.2 hw.2, redQ_mul hz.1 hw.2, redQ_mul hz.2 hw.1]
  ring

theorem red_star (z : GaussRat) : red (star z) = red z := by simp [red, redQ_neg]

@[simp] theorem red_zero : red 0 = 0 := by simp [red]

@[simp] theorem red_one : red 1 = 1 := by simp [red]

@[simp] theorem red_I : red I = 1 := by simp [red]

@[simp] theorem red_piG : red piG = 0 := by simp [red, piG]; rfl

/-- `z / π ∈ R` iff `z` reduces to `0` (for `z ∈ R`). -/
theorem isInt_mul_piInv_iff {z : GaussRat} (hz : IsInt z) : IsInt (z * piInv) ↔ red z = 0 := by
  have hre : (z * piInv).re = (z.re + z.im) / 2 := by simp [piInv]; ring
  have him : (z * piInv).im = (z.im - z.re) / 2 := by simp [piInv]; ring
  unfold IsInt
  rw [hre, him, isIntQ_half_iff (hz.1.add hz.2), isIntQ_half_iff (hz.2.sub hz.1),
    redQ_add hz.1 hz.2, redQ_sub hz.2 hz.1, add_comm (redQ z.im)]
  simp [red]

end TwoLevel.ThreeWire
