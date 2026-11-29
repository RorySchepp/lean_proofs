import LeanProofs.ThreeWire.Cosets
import LeanProofs.GaussRat.Level

/-!
# Unitaries on wires `0, 1` preserve `V` (the paper's Lemma "generators on wires 1, 2 lie in B")

The key 2-adic input (`four_sq`): if `(p² + q² + r² + s²)/2` is 2-integral, then
`p, q, r, s` are 2-integral and `p + q + r + s` is even.  Applied to the entries of a
vector on wires `0, 1`, this says that the set of vectors whose norm lies in `2ℤ₍₂₎`
is exactly `{(y₀, y₁) ∈ R² : y₀ ≡ y₁ mod π}`, which a unitary on those wires preserves.
-/

namespace TwoLevel.ThreeWire

open GaussRat Matrix

/-! ## Reduction mod 8 -/

/-- Reduction mod 8 of a 2-integral rational (`num · den ≡ num · den⁻¹`, as odd squares
are `1` mod 8). -/
def red8 (q : ℚ) : ZMod 8 := (q.num : ZMod 8) * (q.den : ZMod 8)

theorem odd_sq_mod8 {d : ℕ} (h : Odd d) : ((d : ZMod 8)) ^ 2 = 1 := by
  obtain ⟨k, rfl⟩ := h
  have : ∀ x : ZMod 8, (2 * x + 1) ^ 2 = 1 := by decide
  push_cast
  exact this _

theorem red8_add {q r : ℚ} (hq : IsIntQ q) (hr : IsIntQ r) : red8 (q + r) = red8 q + red8 r := by
  have h := congrArg (Int.cast : ℤ → ZMod 8) (Rat.add_num_den' q r)
  push_cast at h
  have hq2 := odd_sq_mod8 hq
  have hr2 := odd_sq_mod8 hr
  have hs2 := odd_sq_mod8 (hq.add hr)
  unfold red8
  set a : ZMod 8 := (q.num : ZMod 8); set A : ZMod 8 := (q.den : ZMod 8)
  set b : ZMod 8 := (r.num : ZMod 8); set B : ZMod 8 := (r.den : ZMod 8)
  set c : ZMod 8 := ((q + r).num : ZMod 8); set C : ZMod 8 := ((q + r).den : ZMod 8)
  linear_combination (C * A * B) * h + (-c * C + b * B) * hq2 + (-c * C * A ^ 2 + a * A) * hr2 +
    (a * A * B ^ 2 + b * B * A ^ 2) * hs2

theorem red8_mul {q r : ℚ} (hq : IsIntQ q) (hr : IsIntQ r) : red8 (q * r) = red8 q * red8 r := by
  have h := congrArg (Int.cast : ℤ → ZMod 8) (Rat.mul_num_den' q r)
  push_cast at h
  have hq2 := odd_sq_mod8 hq
  have hr2 := odd_sq_mod8 hr
  have hs2 := odd_sq_mod8 (hq.mul hr)
  unfold red8
  set a : ZMod 8 := (q.num : ZMod 8); set A : ZMod 8 := (q.den : ZMod 8)
  set b : ZMod 8 := (r.num : ZMod 8); set B : ZMod 8 := (r.den : ZMod 8)
  set c : ZMod 8 := ((q * r).num : ZMod 8); set C : ZMod 8 := ((q * r).den : ZMod 8)
  linear_combination (C * A * B) * h + (-c * C) * hq2 + (-c * C * A ^ 2) * hr2 +
    (a * b * A * B) * hs2

theorem red8_eq_zero_of_div8 {y : ℚ} (hy : IsIntQ y) (h : IsIntQ (y / 8)) : red8 y = 0 := by
  have h8 : IsIntQ 8 := by simpa using isIntQ_intCast 8
  have e : y = 8 * (y / 8) := by ring
  rw [e, red8_mul h8 h]
  have : red8 8 = 0 := by simp [red8]; rfl
  rw [this, zero_mul]

/-- The reduction mod 2 of `red8 q` is `redQ q`. -/
theorem cast_red8 {q : ℚ} (hq : IsIntQ q) :
    ZMod.castHom (by norm_num : 2 ∣ 8) (ZMod 2) (red8 q) = redQ q := by
  simp only [red8, map_mul, map_intCast, map_natCast, redQ, den_cast_eq_one hq, mul_one]

theorem sq_class : ∀ x : ZMod 8,
    (ZMod.castHom (by norm_num : 2 ∣ 8) (ZMod 2) x = 1 → x ^ 2 = 1) ∧
    (ZMod.castHom (by norm_num : 2 ∣ 8) (ZMod 2) x = 0 → x ^ 2 = 0 ∨ x ^ 2 = 4) := by
  decide

theorem four_sq_mod8 {a b c d : ZMod 8}
    (ha : a = 0 ∨ a = 1 ∨ a = 4) (hb : b = 0 ∨ b = 1 ∨ b = 4) (hc : c = 0 ∨ c = 1 ∨ c = 4)
    (hd : d = 0 ∨ d = 1 ∨ d = 4) (h1 : a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1) (hs : a + b + c + d = 0) :
    False := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;> revert h1 hs <;> decide

/-! ## The four-squares lemma -/

theorem exists_scale (x : ℚ) : ∃ a : ℕ, IsIntQ (2 ^ a * x) := by
  obtain ⟨a, o, ho, hd⟩ := Nat.exists_eq_two_pow_mul_odd x.den_nz
  refine ⟨a, ?_⟩
  have e : (2 : ℚ) ^ a * x = Rat.divInt x.num o := by
    rw [Rat.divInt_eq_div]
    conv_lhs => rw [← Rat.num_div_den x, hd]
    have : (o : ℚ) ≠ 0 := by exact_mod_cast ho.pos.ne'
    push_cast
    field_simp
  have hdv : ((2 ^ a * x).den : ℤ) ∣ (o : ℤ) := by rw [e]; exact Rat.den_dvd _ _
  exact Odd.of_dvd_nat ho (Int.natCast_dvd_natCast.mp hdv)

theorem IsIntQ.two_pow_mul {x : ℚ} {a : ℕ} (h : IsIntQ (2 ^ a * x)) (b : ℕ) :
    IsIntQ (2 ^ (a + b) * x) := by
  have h2 : IsIntQ ((2 : ℚ) ^ b) := by
    have := isIntQ_intCast (2 ^ b); push_cast at this; exact this
  have := h2.mul h
  rwa [← mul_assoc, ← pow_add, add_comm] at this

theorem redQ_sq {x : ℚ} (hx : IsIntQ x) : redQ (x ^ 2) = redQ x := by
  rw [sq, redQ_mul hx hx]
  have : ∀ a : ZMod 2, a * a = a := by decide
  exact this _

theorem four_sq_core (e : ℕ) : ∀ p q r s : ℚ, IsIntQ ((p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) / 2) →
    IsIntQ (2 ^ e * p) → IsIntQ (2 ^ e * q) → IsIntQ (2 ^ e * r) → IsIntQ (2 ^ e * s) →
    IsIntQ p ∧ IsIntQ q ∧ IsIntQ r ∧ IsIntQ s := by
  induction e with
  | zero => intro p q r s _ hp hq hr hs; simp only [pow_zero, one_mul] at hp hq hr hs; exact ⟨hp, hq, hr, hs⟩
  | succ e ih =>
    intro p q r s hN hp hq hr hs
    by_cases hall : redQ (2 ^ (e + 1) * p) = 0 ∧ redQ (2 ^ (e + 1) * q) = 0 ∧
        redQ (2 ^ (e + 1) * r) = 0 ∧ redQ (2 ^ (e + 1) * s) = 0
    · have half : ∀ x : ℚ, IsIntQ (2 ^ (e + 1) * x) → redQ (2 ^ (e + 1) * x) = 0 →
          IsIntQ (2 ^ e * x) := fun x hx h0 => by
        have := (isIntQ_half_iff hx).mpr h0
        rwa [pow_succ, mul_comm _ (2 : ℚ), mul_assoc, mul_div_cancel_left₀ _ two_ne_zero] at this
      exact ih p q r s hN (half p hp hall.1) (half q hq hall.2.1) (half r hr hall.2.2.1)
        (half s hs hall.2.2.2)
    · exfalso
      set P := 2 ^ (e + 1) * p; set Q := 2 ^ (e + 1) * q
      set R := 2 ^ (e + 1) * r; set S := 2 ^ (e + 1) * s
      have hsumInt : IsIntQ (P ^ 2 + Q ^ 2 + R ^ 2 + S ^ 2) := by
        simp only [sq]
        exact (((hp.mul hp).add (hq.mul hq)).add (hr.mul hr)).add (hs.mul hs)
      have h4 : IsIntQ ((4 : ℚ) ^ e) := by
        have := isIntQ_intCast (4 ^ e); push_cast at this; exact this
      have hdiv8 : IsIntQ ((P ^ 2 + Q ^ 2 + R ^ 2 + S ^ 2) / 8) := by
        have e8 : (P ^ 2 + Q ^ 2 + R ^ 2 + S ^ 2) / 8 =
            (4 : ℚ) ^ e * ((p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) / 2) := by
          simp only [P, Q, R, S, mul_pow, ← pow_mul]
          rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]
          ring
        rw [e8]; exact h4.mul hN
      have h0 := red8_eq_zero_of_div8 hsumInt hdiv8
      simp only [sq] at h0
      rw [red8_add (((hp.mul hp).add (hq.mul hq)).add (hr.mul hr)) (hs.mul hs),
        red8_add ((hp.mul hp).add (hq.mul hq)) (hr.mul hr), red8_add (hp.mul hp) (hq.mul hq),
        red8_mul hp hp, red8_mul hq hq, red8_mul hr hr, red8_mul hs hs] at h0
      have cls : ∀ x : ℚ, IsIntQ x → (red8 x * red8 x = 0 ∨ red8 x * red8 x = 1 ∨
          red8 x * red8 x = 4) ∧ (redQ x = 1 → red8 x * red8 x = 1) := by
        intro x hx
        have hc := sq_class (red8 x)
        rw [cast_red8 hx] at hc
        simp only [← sq]
        rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (redQ x) with h | h
        · rcases hc.2 h with h' | h' <;> simp [h', h]
        · exact ⟨Or.inr (Or.inl (hc.1 h)), fun _ => hc.1 h⟩
      have one : redQ P = 1 ∨ redQ Q = 1 ∨ redQ R = 1 ∨ redQ S = 1 := by
        have h01 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
        by_contra hc
        push_neg at hc
        apply hall
        refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra h' <;> [exact hc.1 (h01 _ h');
          exact hc.2.1 (h01 _ h'); exact hc.2.2.1 (h01 _ h'); exact hc.2.2.2 (h01 _ h')]
      exact four_sq_mod8 (cls P hp).1 (cls Q hq).1 (cls R hr).1 (cls S hs).1
        (by rcases one with h | h | h | h
            · exact Or.inl ((cls P hp).2 h)
            · exact Or.inr (Or.inl ((cls Q hq).2 h))
            · exact Or.inr (Or.inr (Or.inl ((cls R hr).2 h)))
            · exact Or.inr (Or.inr (Or.inr ((cls S hs).2 h)))) h0

/-- **Four squares, 2-adically.**  If `(p² + q² + r² + s²)/2` is 2-integral then so are
`p, q, r, s`, and `p + q + r + s` is even. -/
theorem four_sq {p q r s : ℚ} (h : IsIntQ ((p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) / 2)) :
    IsIntQ p ∧ IsIntQ q ∧ IsIntQ r ∧ IsIntQ s ∧ redQ p + redQ q + redQ r + redQ s = 0 := by
  obtain ⟨a, ha⟩ := exists_scale p
  obtain ⟨b, hb⟩ := exists_scale q
  obtain ⟨c, hc⟩ := exists_scale r
  obtain ⟨d, hd⟩ := exists_scale s
  have e1 : a + (b + c + d) = a + b + c + d := by ring
  have e2 : b + (a + c + d) = a + b + c + d := by ring
  have e3 : c + (a + b + d) = a + b + c + d := by ring
  have e4 : d + (a + b + c) = a + b + c + d := by ring
  have hp := ha.two_pow_mul (b + c + d); rw [e1] at hp
  have hq := hb.two_pow_mul (a + c + d); rw [e2] at hq
  have hr := hc.two_pow_mul (a + b + d); rw [e3] at hr
  have hs := hd.two_pow_mul (a + b + c); rw [e4] at hs
  obtain ⟨ip, iq, ir, is⟩ := four_sq_core _ p q r s h hp hq hr hs
  refine ⟨ip, iq, ir, is, ?_⟩
  have hN : IsIntQ (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) := by
    simp only [sq]; exact (((ip.mul ip).add (iq.mul iq)).add (ir.mul ir)).add (is.mul is)
  have h0 := (isIntQ_half_iff hN).mp h
  have isq : ∀ x : ℚ, IsIntQ x → IsIntQ (x ^ 2) := fun x hx => by simp only [sq]; exact hx.mul hx
  rw [redQ_add (((isq p ip).add (isq q iq)).add (isq r ir)) (isq s is),
    redQ_add ((isq p ip).add (isq q iq)) (isq r ir), redQ_add (isq p ip) (isq q iq),
    redQ_sq ip, redQ_sq iq, redQ_sq ir, redQ_sq is] at h0
  exact h0

/-! ## Unitaries on wires `0, 1` -/

theorem norm_eq_sq (z : GaussRat) : z.norm = z.re ^ 2 + z.im ^ 2 := norm_apply z

theorem half_norm_of_V {x0 x1 : GaussRat} (h0 : IsInt x0) (h1 : IsInt x1)
    (hr : red (x0 + x1) = 0) : IsIntQ ((x0.norm + x1.norm) / 2) := by
  have isq : ∀ x : ℚ, IsIntQ x → IsIntQ (x ^ 2) := fun x hx => by simp only [sq]; exact hx.mul hx
  rw [norm_eq_sq, norm_eq_sq]
  have hN : IsIntQ (x0.re ^ 2 + x0.im ^ 2 + (x1.re ^ 2 + x1.im ^ 2)) :=
    ((isq _ h0.1).add (isq _ h0.2)).add ((isq _ h1.1).add (isq _ h1.2))
  rw [isIntQ_half_iff hN, redQ_add ((isq _ h0.1).add (isq _ h0.2)) ((isq _ h1.1).add (isq _ h1.2)),
    redQ_add (isq _ h0.1) (isq _ h0.2), redQ_add (isq _ h1.1) (isq _ h1.2), redQ_sq h0.1,
    redQ_sq h0.2, redQ_sq h1.1, redQ_sq h1.2]
  rw [red_add h0 h1] at hr
  simpa [red, add_assoc] using hr

theorem mulVec_two_of_supported {g : Mat 3} (hS : SupportedOn g {0, 1}) (x : Fin 3 → GaussRat) :
    (g *ᵥ x) 2 = x 2 := by
  have h2 : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide
  simp only [mulVec, dotProduct, Fin.sum_univ_three, hS.apply_of_left h2]
  simp

theorem mapsV_of_supported {g : Mat 3} (hU : g ∈ unitaryGroup (Fin 3) GaussRat)
    (hS : SupportedOn g {0, 1}) {x : Fin 3 → GaussRat} (hx : InV x) : InV (g *ᵥ x) := by
  have hn := nrmSq_eq_of_inner (inner_unitary hU x x)
  simp only [nrmSq, Fin.sum_univ_three, mulVec_two_of_supported hS x] at hn
  have hsum : ((g *ᵥ x) 0).norm + ((g *ᵥ x) 1).norm = (x 0).norm + (x 1).norm := by linarith
  have hhalf := half_norm_of_V hx.1 hx.2.1 hx.2.2.2
  rw [← hsum, norm_eq_sq, norm_eq_sq, ← add_assoc] at hhalf
  obtain ⟨a, b, c, d, hsum4⟩ := four_sq hhalf
  have i0 : IsInt ((g *ᵥ x) 0) := ⟨a, b⟩
  have i1 : IsInt ((g *ᵥ x) 1) := ⟨c, d⟩
  refine ⟨i0, i1, by rw [mulVec_two_of_supported hS]; exact hx.2.2.1, ?_⟩
  rw [red_add i0 i1]
  simpa [red, add_assoc] using hsum4

/-- **Lemma (generators on wires 1, 2 lie in `B`).**  Every unitary acting only on wires
`0, 1` preserves `V`. -/
theorem inB_of_supported {g : Mat 3} (hU : g ∈ unitaryGroup (Fin 3) GaussRat)
    (hS : SupportedOn g {0, 1}) : InB g := fun _ hx =>
  ⟨mapsV_of_supported hU hS hx, mapsV_of_supported (unitary_ct_mem hU) hS.conjTranspose hx⟩

/-! ## `H` and `DH` lie in `B` -/

theorem Hd_mem : Hd ∈ unitaryGroup (Fin 3) GaussRat := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Hd, Matrix.mul_apply, Fin.sum_univ_three] <;> ext <;> simp [piInv] <;> norm_num

theorem Dd_mem : Dd ∈ unitaryGroup (Fin 3) GaussRat := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Dd, Matrix.mul_apply, Fin.sum_univ_three] <;> ext <;> simp

theorem Hd_supported : SupportedOn Hd {0, 1} := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [Hd]

theorem Dd_supported : SupportedOn Dd {0, 1} := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [Dd]

theorem inB_Hd : InB Hd := inB_of_supported Hd_mem Hd_supported

theorem inB_DdHd : InB (Dd * Hd) :=
  inB_of_supported (Submonoid.mul_mem _ Dd_mem Hd_mem) (Dd_supported.mul Hd_supported)

end TwoLevel.ThreeWire
