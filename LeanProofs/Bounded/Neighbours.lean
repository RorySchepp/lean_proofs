import LeanProofs.Bounded.Step
import LeanProofs.Bounded.Codes

/-!
# Even self-dual neighbours of `E0`: from lattices to codes

For a lattice `Z` with `π E0 ≤ Z ≤ π⁻¹ E0` that is even and self-dual, the set `SZ Z` of codes
`c` with `π⁻¹ · lift c ∈ Z` satisfies the hypotheses of `Codes.classify`.
-/

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix Codes

/-- The lift of a code: the coordinate vector with entries in `{0, 1, i, 1 + i}`. -/
def cvec (c : ℕ) : V4 := fun j => ⟨(bit c (2 * (j : ℕ)) : ℚ), (bit c (2 * (j : ℕ) + 1) : ℚ)⟩

theorem bit_cases (c k : ℕ) : bit c k = 0 ∨ bit c k = 1 := by
  unfold bit; split <;> simp

theorem cvec_mem (c : ℕ) : cvec c ∈ Lstd := fun j =>
  ⟨by simpa [cvec] using isIntQ_intCast (bit c (2 * (j : ℕ))),
   by simpa [cvec] using isIntQ_intCast (bit c (2 * (j : ℕ) + 1))⟩

theorem gram_cvec (c d : ℕ) : star (cvec c) ⬝ᵥ eG *ᵥ cvec d = ⟨bfRe c d, bfIm c d⟩ := by
  ext <;>
  simp [cvec, eG, dotProduct, mulVec, Fin.sum_univ_four, bfRe, bfIm, sum4, termRe, termIm, Codes.gr, Codes.gi]
    <;> ring

/-- Congruence mod 2 of coordinate vectors. -/
def Cong2 (u v : V4) : Prop := ∃ w ∈ Lstd, u = v + (2 : GaussRat) • w

theorem bit_xor (c d k : ℕ) : bit (c ^^^ d) k = bit c k + bit d k - 2 * bit c k * bit d k := by
  unfold bit; rw [Nat.testBit_xor]
  cases c.testBit k <;> cases d.testBit k <;> simp

theorem cong_xor (c d : ℕ) : Cong2 (cvec c + cvec d) (cvec (c ^^^ d)) := by
  refine ⟨fun j => ⟨(bit c (2 * (j : ℕ)) * bit d (2 * (j : ℕ)) : ℤ),
    (bit c (2 * (j : ℕ) + 1) * bit d (2 * (j : ℕ) + 1) : ℤ)⟩, fun j => isInt_of_den _ _, ?_⟩
  funext j
  ext <;> simp [cvec, bit_xor] <;> ring

theorem check_ti : ((List.range 256).all fun c => (List.range 4).all fun j =>
    (ti c).testBit (2 * j) == c.testBit (2 * j + 1) &&
    (ti c).testBit (2 * j + 1) == c.testBit (2 * j)) = true := by decide +kernel

theorem bit_ti {c : ℕ} (hc : c < 256) (j : Fin 4) :
    bit (ti c) (2 * (j : ℕ)) = bit c (2 * (j : ℕ) + 1) ∧
    bit (ti c) (2 * (j : ℕ) + 1) = bit c (2 * (j : ℕ)) := by
  have := check_ti
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨h1, h2⟩ := this c hc j j.2
  exact ⟨by rw [bit, bit, h1], by rw [bit, bit, h2]⟩

theorem cong_ti {c : ℕ} (hc : c < 256) : Cong2 (I • cvec c) (cvec (ti c)) := by
  refine ⟨fun j => ⟨(-bit c (2 * (j : ℕ) + 1) : ℤ), 0⟩,
    fun j => by simpa using isInt_of_den (-bit c (2 * (j : ℕ) + 1)) 0, ?_⟩
  funext j
  obtain ⟨h1, h2⟩ := bit_ti hc j
  ext <;> simp [cvec, I, h1, h2]; ring

theorem redQ_bitQ (b : Bool) : redQ ((if b then 1 else 0 : ℤ) : ℚ) = if b then 1 else 0 := by
  cases b <;> rfl

theorem half_of_redQ {q : ℚ} (hq : IsIntQ q) :
    IsIntQ ((q - ((if redQ q = 1 then 1 else 0 : ℤ) : ℚ)) / 2) := by
  have hb : IsIntQ ((if redQ q = 1 then 1 else 0 : ℤ) : ℚ) := isIntQ_intCast _
  rw [isIntQ_half_iff (hq.sub hb), redQ_sub hq hb]
  have : redQ ((if redQ q = 1 then 1 else 0 : ℤ) : ℚ) = if redQ q = 1 then 1 else 0 := by
    split <;> rfl
  rw [this]
  generalize redQ q = a
  revert a; decide

/-- Eight bits, least significant first. -/
def ofBits8 (b : Fin 8 → Bool) : ℕ :=
  Nat.bit (b 0) (Nat.bit (b 1) (Nat.bit (b 2) (Nat.bit (b 3)
    (Nat.bit (b 4) (Nat.bit (b 5) (Nat.bit (b 6) (Nat.bit (b 7) 0)))))))

theorem ofBits8_lt (b : Fin 8 → Bool) : ofBits8 b < 256 := by
  simp only [ofBits8, Nat.bit_val]
  have := fun k => Bool.toNat_le (b k)
  have h0 := this 0; have h1 := this 1; have h2 := this 2; have h3 := this 3
  have h4 := this 4; have h5 := this 5; have h6 := this 6; have h7 := this 7
  omega

theorem testBit_ofBits8 (b : Fin 8 → Bool) (k : Fin 8) : (ofBits8 b).testBit k = b k := by
  fin_cases k <;> simp [ofBits8, Nat.testBit_bit_succ]

theorem exists_code {u : V4} (hu : u ∈ Lstd) : ∃ c < 256, Cong2 u (cvec c) := by
  let b : Fin 8 → Bool := fun k =>
    if k.val % 2 = 0 then decide (redQ (u ⟨k.val / 2, by omega⟩).re = 1)
    else decide (redQ (u ⟨k.val / 2, by omega⟩).im = 1)
  refine ⟨ofBits8 b, ofBits8_lt b, (1 / 2 : ℚ) • (u - cvec (ofBits8 b)), ?_, ?_⟩
  · intro j
    have hre : bit (ofBits8 b) (2 * (j : ℕ)) = if redQ (u j).re = 1 then 1 else 0 := by
      have := testBit_ofBits8 b ⟨2 * j, by omega⟩
      simp only at this
      rw [bit, this]
      simp only [b, Nat.mul_mod_right, ite_true]
      have : (⟨2 * (j : ℕ) / 2, by omega⟩ : Fin 4) = j := Fin.ext (by simp)
      rw [this]; split <;> simp_all
    have him : bit (ofBits8 b) (2 * (j : ℕ) + 1) = if redQ (u j).im = 1 then 1 else 0 := by
      have := testBit_ofBits8 b ⟨2 * j + 1, by omega⟩
      simp only at this
      rw [bit, this]
      have h1 : (2 * (j : ℕ) + 1) % 2 ≠ 0 := by omega
      simp only [b, h1, ite_false]
      have : (⟨(2 * (j : ℕ) + 1) / 2, by omega⟩ : Fin 4) = j := Fin.ext (by simp; omega)
      rw [this]; split <;> simp_all
    constructor
    · simp only [Pi.smul_apply, Pi.sub_apply, re_qsmul, re_sub, cvec, hre]
      convert half_of_redQ (hu j).1 using 1
      ring
    · simp only [Pi.smul_apply, Pi.sub_apply, im_qsmul, im_sub, cvec, him]
      convert half_of_redQ (hu j).2 using 1
      ring
  · funext j
    ext <;> simp

/-! ### Neighbour lattices and their code sets -/

/-- The hypotheses on a self-dual neighbour lattice `Z` of `E0`. -/
structure NbrHyp0 (Z : Submodule O2 V4) : Prop where
  lo : actM piM E0 ≤ Z
  hi : Z ≤ actM piIM E0
  sd : hdual Z = Z

/-- The hypotheses on an even self-dual neighbour lattice `Z` of `E0`. -/
structure NbrHyp (Z : Submodule O2 V4) : Prop extends NbrHyp0 Z where
  ev : IsEvenL Z

/-- The codes of `π Z` modulo `2 E0`. -/
def SZ (Z : Submodule O2 V4) (c : ℕ) : Prop := c < 256 ∧ piIM *ᵥ (eB *ᵥ cvec c) ∈ Z

theorem piInv_two : piInv * 2 = piG * -I := by ext <;> simp [piInv, piG, I]

theorem two_shift_mem {Z : Submodule O2 V4} (hZ : NbrHyp0 Z) {w : V4} (hw : w ∈ Lstd) :
    piIM *ᵥ (eB *ᵥ ((2 : GaussRat) • w)) ∈ Z := by
  apply hZ.lo
  refine ⟨eB *ᵥ ((-I) • w), mem_E0.2 ?_, ?_⟩
  · rw [mulVec_mulVec, eBinv_mul_eB, one_mulVec]
    intro j; exact isInt_I.neg.mul (hw j)
  · show piM *ᵥ (eB *ᵥ ((-I) • w)) = piIM *ᵥ (eB *ᵥ ((2 : GaussRat) • w))
    rw [piM, piIM, sM_mulVec, sM_mulVec, mulVec_smul, mulVec_smul, smul_smul, smul_smul,
      piInv_two]

theorem mem_iff_of_cong {Z : Submodule O2 V4} (hZ : NbrHyp0 Z) {u v : V4} (h : Cong2 u v) :
    piIM *ᵥ (eB *ᵥ u) ∈ Z ↔ piIM *ᵥ (eB *ᵥ v) ∈ Z := by
  obtain ⟨w, hw, rfl⟩ := h
  rw [mulVec_add, mulVec_add]
  exact Submodule.add_mem_iff_left _ (two_shift_mem hZ hw)

theorem SZ_xor {Z : Submodule O2 V4} (hZ : NbrHyp0 Z) {c d : ℕ} (hc : SZ Z c) (hd : SZ Z d) :
    SZ Z (c ^^^ d) := by
  refine ⟨Nat.xor_lt_two_pow (n := 8) hc.1 hd.1, ?_⟩
  rw [← mem_iff_of_cong hZ (cong_xor c d), mulVec_add, mulVec_add]
  exact Z.add_mem hc.2 hd.2

theorem SZ_ti {Z : Submodule O2 V4} (hZ : NbrHyp0 Z) {c : ℕ} (hc : SZ Z c) : SZ Z (ti c) := by
  have hlt : ti c < 256 := by
    have : ((List.range 256).all fun c => decide (ti c < 256)) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at this
    exact this c hc.1
  refine ⟨hlt, ?_⟩
  rw [← mem_iff_of_cong hZ (cong_ti hc.1), mulVec_smul, mulVec_smul]
  exact Z.smul_mem (⟨I, isInt_I⟩ : O2) hc.2

theorem star_piInv_mul : star piInv * piInv = ((1 / 2 : ℚ) : GaussRat) := by
  ext
  · show (star piInv * piInv).re = (1 / 2 : ℚ); simp [piInv]; norm_num
  · show (star piInv * piInv).im = 0; simp [piInv]; ring

theorem dot_piIM (x y : V4) :
    star (piIM *ᵥ x) ⬝ᵥ (piIM *ᵥ y) = ((1 / 2 : ℚ) : GaussRat) * (star x ⬝ᵥ y) := by
  rw [piIM, sM_mulVec, sM_mulVec, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, star_piInv_mul]

theorem dot_lift (c d : ℕ) :
    star (piIM *ᵥ (eB *ᵥ cvec c)) ⬝ᵥ (piIM *ᵥ (eB *ᵥ cvec d)) =
      ((1 / 2 : ℚ) : GaussRat) * ⟨bfRe c d, bfIm c d⟩ := by
  rw [dot_piIM, eB_dot, gram_cvec]

theorem int_even_of_half {n : ℤ} (h : IsIntQ ((n : ℚ) / 2)) : n % 2 = 0 := by
  rw [isIntQ_half_iff (isIntQ_intCast n)] at h
  have : ((n : ZMod 2)) = 0 := h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
  omega

theorem SZ_iso {Z : Submodule O2 V4} (hZ : NbrHyp0 Z) {c d : ℕ} (hc : SZ Z c) (hd : SZ Z d) :
    BZ c d = true := by
  have h := (hZ.sd.ge hc.2) _ hd.2
  rw [dot_lift] at h
  obtain ⟨h1, h2⟩ := h
  simp only [re_mul, re_ratCast, im_ratCast, zero_mul, sub_zero, im_mul, add_zero] at h1 h2
  rw [show (1 / 2 : ℚ) * (bfRe c d : ℚ) = (bfRe c d : ℚ) / 2 by ring] at h1
  rw [show (1 / 2 : ℚ) * (bfIm c d : ℚ) = (bfIm c d : ℚ) / 2 by ring] at h2
  simp only [BZ_spec, Bool.and_eq_true, beq_iff_eq]
  exact ⟨int_even_of_half h1, int_even_of_half h2⟩

theorem SZ_sing {Z : Submodule O2 V4} (hZ : NbrHyp Z) {c : ℕ} (hc : SZ Z c) : Q c = true := by
  have h := hZ.ev _ hc.2
  rw [dot_lift] at h
  simp only [re_mul, re_ratCast, im_ratCast, zero_mul, sub_zero] at h
  rw [show (1 / 2 : ℚ) * (bfRe c c : ℚ) / 2 = ((bfRe c c : ℚ) / 2) / 2 by ring] at h
  have h2 : IsIntQ ((bfRe c c : ℚ) / 2) := by
    have := (show IsIntQ 2 by exact_mod_cast isIntQ_intCast 2).mul h
    rwa [show (2 : ℚ) * ((bfRe c c : ℚ) / 2 / 2) = (bfRe c c : ℚ) / 2 by ring] at this
  have he := int_even_of_half h2
  obtain ⟨m, hm⟩ : ∃ m, bfRe c c = 2 * m := ⟨bfRe c c / 2, by omega⟩
  rw [hm] at h
  push_cast at h
  rw [show (2 * (m : ℚ)) / 2 / 2 = (m : ℚ) / 2 by ring] at h
  have := int_even_of_half h
  simp only [Q, beq_iff_eq]
  omega

theorem SZ_max {Z : Submodule O2 V4} (hZ : NbrHyp0 Z) {c : ℕ} (hc : c < 256)
    (h : ∀ s, SZ Z s → BZ c s = true) : SZ Z c := by
  refine ⟨hc, ?_⟩
  rw [← hZ.sd]
  intro z hz
  have hz' := (mem_actM_of_inv piM_mul_piIM piIM_mul_piM).1 (hZ.hi hz)
  have hu := mem_E0.1 hz'
  obtain ⟨s, hs, w, hw, hcong⟩ := exists_code hu
  have hzeq : piM *ᵥ z = eB *ᵥ (cvec s + (2 : GaussRat) • w) := by
    rw [← hcong, mulVec_mulVec, eB_mul_eBinv, one_mulVec]
  have hzs : z = piIM *ᵥ (eB *ᵥ cvec s) + piIM *ᵥ (eB *ᵥ ((2 : GaussRat) • w)) := by
    rw [← mulVec_add, ← mulVec_add, ← hzeq, mulVec_mulVec, piIM_mul_piM, one_mulVec]
  have hSs : SZ Z s := by
    refine ⟨hs, ?_⟩
    have := (Submodule.add_mem_iff_left _ (two_shift_mem hZ hw)).1 (hzs ▸ hz)
    exact this
  have hb := h s hSs
  rw [hzs, dotProduct_add]
  refine IsInt.add ?_ ?_
  · rw [dot_lift]
    simp only [BZ_spec, Bool.and_eq_true, beq_iff_eq] at hb
    obtain ⟨m, hm⟩ : ∃ m, bfRe c s = 2 * m := ⟨bfRe c s / 2, by omega⟩
    obtain ⟨m', hm'⟩ : ∃ m, bfIm c s = 2 * m := ⟨bfIm c s / 2, by omega⟩
    rw [hm, hm']
    constructor
    · simp only [re_mul, re_ratCast, im_ratCast, zero_mul, sub_zero]; push_cast
      rw [show (1 / 2 : ℚ) * (2 * (m : ℚ)) = (m : ℚ) by ring]; exact isIntQ_intCast m
    · simp only [im_mul, re_ratCast, im_ratCast, zero_mul, add_zero]; push_cast
      rw [show (1 / 2 : ℚ) * (2 * (m' : ℚ)) = (m' : ℚ) by ring]; exact isIntQ_intCast m'
  · rw [dot_piIM, mulVec_smul, dotProduct_smul, smul_eq_mul, ← mul_assoc,
      show ((1 / 2 : ℚ) : GaussRat) * 2 = 1 by
        ext
        · show (1 / 2 : ℚ) * 2 - 0 * 0 = 1; norm_num
        · show (1 / 2 : ℚ) * 0 + 0 * 2 = 0; norm_num, one_mul]
    have hc' : eB *ᵥ cvec c ∈ E0 := by
      rw [mem_E0, mulVec_mulVec, eBinv_mul_eB, one_mulVec]; exact cvec_mem c
    have hw' : eB *ᵥ w ∈ E0 := by
      rw [mem_E0, mulVec_mulVec, eBinv_mul_eB, one_mulVec]; exact hw
    exact hdual_E0.ge hc' _ hw'

/-- Every even self-dual neighbour of `E0` contains the generators of one of the 46 listed
code sets. -/
theorem exists_nbrData {Z : Submodule O2 V4} (hZ : NbrHyp Z) :
    ∃ p ∈ nbrData, ∀ g ∈ p.2, SZ Z g :=
  classify (SZ Z) (fun _ h => h.1) (fun _ _ => SZ_xor hZ.1) (fun _ => SZ_ti hZ.1)
    (fun _ _ => SZ_iso hZ.1) (fun _ => SZ_sing hZ) (fun _ hc h => SZ_max hZ.1 hc h)

end TwoLevel.Bounded
