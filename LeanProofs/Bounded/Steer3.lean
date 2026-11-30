import LeanProofs.Bounded.Short

/-!
# Three-wire steering for vectors of level at most `3`

The three-wire steering (`ThreeWire.steer`: at most `3` moves to `e₂`) needs only that the
vector has level at most `3`, not that it is integral.  The Hadamard branch is impossible as soon
as `π³ x` is integral (`no_halve3`): after scaling, the three norms `m₁, m₂, m₃` are sums of two
squares, one of them odd, and their sum is not divisible by `16`; then some Mix is unobstructed
(`not_all_obstructed`).  (At level `4` this fails.)

* `steer_three_wires3`: a unit vector on wires `0, 1, 2` with `π^(ℓ+3) x` integral reaches `e₂`
  in at most `ℓ + 3` moves (instead of `ℓ + 6` via full integralization).
-/

namespace GaussRat

/-- Two odd norms and one even norm whose sum is not divisible by `16`: not both of these Mixes
are obstructed. -/
theorem not_obstructed_eight {m₁ m₂ m₃ : ℕ} (h₁ : IsSumTwoSq m₁) (h₂ : IsSumTwoSq m₂)
    (h₃ : IsSumTwoSq m₃) (e₁ : Odd m₁) (e₂ : Odd m₂) (e₃ : Even m₃)
    (h16 : ¬ 16 ∣ m₁ + m₂ + m₃) (o₁ : Obstructed (m₁ * (m₂ + m₃)))
    (o₃ : Obstructed (m₃ * (m₁ + m₂))) : False := by
  have a1 := isSumTwoSq_mod_four h₁ e₁
  have a2 := isSumTwoSq_mod_four h₂ e₂
  obtain ⟨r₃, hr₃⟩ := e₃
  have hodd1 : Odd (m₁ * (m₂ + m₃)) := e₁.mul (e₂.add_even ⟨r₃, hr₃⟩)
  obtain ⟨-, o₁⟩ := (obstructed_iff_two_pow hodd1 (by ring : _ = 2 ^ 0 * _)).mp o₁
  have hS8 : (m₁ + m₂ + m₃) % 8 = 0 := by
    have h := o₁
    rw [Nat.mul_mod] at h
    have hm1 : m₁ % 8 = 1 ∨ m₁ % 8 = 5 := by omega
    generalize hb : (m₂ + m₃) % 8 = b at h
    have hb8 : b < 8 := by omega
    rcases hm1 with h' | h' <;> rw [h'] at h <;> interval_cases b <;> omega
  -- `m₃ = 2 u`, `m₁ + m₂ = 2 w` with `u, w` odd
  have hu : Odd (m₃ / 2) := by rw [Nat.odd_iff]; omega
  have hw : Odd ((m₁ + m₂) / 2) := by rw [Nat.odd_iff]; omega
  have hu4 := isSumTwoSq_odd_part h₃ hu (by rw [pow_one]; omega)
  have heq : m₃ * (m₁ + m₂) = 2 ^ 2 * (m₃ / 2 * ((m₁ + m₂) / 2)) := by
    have e1 : m₃ = 2 * (m₃ / 2) := by omega
    have e2 : m₁ + m₂ = 2 * ((m₁ + m₂) / 2) := by omega
    conv_lhs => rw [e1, e2]
    ring
  obtain ⟨-, o₃⟩ := (obstructed_iff_two_pow (hu.mul hw) heq).mp o₃
  rw [Nat.mul_mod] at o₃
  have hu8 : m₃ / 2 % 8 = 1 ∨ m₃ / 2 % 8 = 5 := by omega
  generalize hb : (m₁ + m₂) / 2 % 8 = b at o₃
  have hb8 : b < 8 := by omega
  rcases hu8 with h' | h' <;> rw [h'] at o₃ <;> interval_cases b <;> omega

/-- **Not all Mixes are obstructed** when the scaled norms sum to a number not divisible by
`16`. -/
theorem not_all_obstructed {m₁ m₂ m₃ : ℕ} (h₁ : IsSumTwoSq m₁) (h₂ : IsSumTwoSq m₂)
    (h₃ : IsSumTwoSq m₃) (p₁ : m₁ ≠ 0) (p₂ : m₂ ≠ 0) (p₃ : m₃ ≠ 0)
    (hodd : Odd m₁ ∨ Odd m₂ ∨ Odd m₃) (h16 : ¬ 16 ∣ m₁ + m₂ + m₃)
    (o₁ : Obstructed (m₁ * (m₂ + m₃))) (o₂ : Obstructed (m₂ * (m₁ + m₃)))
    (o₃ : Obstructed (m₃ * (m₁ + m₂))) : False := by
  rcases parity_two_odd h₁ h₂ h₃ p₁ p₂ p₃ hodd o₁ o₂ o₃ with
    ⟨q₁, q₂, q₃⟩ | ⟨q₁, q₂, q₃⟩ | ⟨q₁, q₂, q₃⟩
  · exact not_obstructed_eight h₁ h₂ h₃ q₁ q₂ q₃ h16 o₁ o₃
  · exact not_obstructed_eight h₁ h₃ h₂ q₁ q₃ q₂ (by rwa [add_right_comm]) (by rwa [add_comm m₃])
      o₂
  · exact not_obstructed_eight h₂ h₃ h₁ q₂ q₃ q₁ (by rwa [add_comm, ← add_assoc])
      (by rwa [add_comm m₃]) o₁

end GaussRat

namespace TwoLevel.ThreeWire

open GaussRat Matrix Function

theorem isIntQ_eight_norm {z : GaussRat} (hz : IsInt (piG ^ 3 * z)) : IsIntQ (8 * z.norm) := by
  have h := isIntQ_norm hz
  have e : (piG ^ 3 * z).norm = 8 * z.norm := by
    simp only [pow_succ, pow_zero, one_mul, norm_mul, TwoLevel.Bounded.norm_piG]; norm_num
  rwa [e] at h

/-- For a unit vector with three nonzero entries and `π³ x` integral, some Mix is
unobstructed. -/
theorem no_halve3 {x : Fin 3 → GaussRat} (hx : IsUnitVec x) (hint : ∀ i, IsInt (piG ^ 3 * x i))
    (h0 : ∀ i, x i ≠ 0) (o₁ : Obstructed (key (mixValue x 0 1 2)))
    (o₂ : Obstructed (key (mixValue x 1 0 2))) (o₃ : Obstructed (key (mixValue x 2 0 1))) :
    False := by
  obtain ⟨c, hc, A₁, B₁, A₂, B₂, A₃, B₃, e₁, e₂, e₃, hodd⟩ :=
    GaussRat.exists_scale (h0 0) (h0 1) (h0 2)
  have hlam : 0 < c.norm := norm_pos.mpr hc
  have k₁ := scaled_norm_cast e₁
  have k₂ := scaled_norm_cast e₂
  have k₃ := scaled_norm_cast e₃
  set m₁ := A₁.natAbs ^ 2 + B₁.natAbs ^ 2
  set m₂ := A₂.natAbs ^ 2 + B₂.natAbs ^ 2
  set m₃ := A₃.natAbs ^ 2 + B₃.natAbs ^ 2
  have pos : ∀ {k : Fin 3} {m : ℕ}, (m : ℚ) = c.norm * (x k).norm → m ≠ 0 :=
    fun e h => (mul_pos hlam (norm_pos.mpr (h0 _))).ne' (by rw [← e, h]; simp)
  have obs : ∀ {a b c' : Fin 3} {ma mb mc : ℕ},
      Obstructed (key (mixValue x a b c')) → (ma : ℚ) = c.norm * (x a).norm →
      (mb : ℚ) = c.norm * (x b).norm → (mc : ℚ) = c.norm * (x c').norm →
      Obstructed (ma * (mb + mc)) := by
    intro a b c' ma mb mc ho ea eb ec
    have hpos : 0 < mixValue x a b c' := mul_pos (norm_pos.mpr (h0 a))
      (add_pos (norm_pos.mpr (h0 b)) (norm_pos.mpr (h0 c')))
    have h1 := (obstructed_key_mul_sq (c := c.norm) hpos hlam.ne').mpr ho
    have h2 : c.norm ^ 2 * mixValue x a b c' = ((ma * (mb + mc) : ℕ) : ℚ) := by
      push_cast; rw [ea, eb, ec, mixValue]; ring
    rwa [h2, key_natCast] at h1
  have hodd' : Odd m₁ ∨ Odd m₂ ∨ Odd m₃ := by simpa only [← scaled_odd] using hodd
  have hsum : (x 0).norm + (x 1).norm + (x 2).norm = 1 := by
    have := hx; simp only [IsUnitVec, nrmSq, Fin.sum_univ_three] at this; exact this
  have hS : ((m₁ + m₂ + m₃ : ℕ) : ℚ) = c.norm := by
    push_cast; rw [k₁, k₂, k₃]; linear_combination c.norm * hsum
  have h16 : ¬ 16 ∣ m₁ + m₂ + m₃ := by
    rintro ⟨t, ht⟩
    have key' : ∀ {k : Fin 3} {m : ℕ}, Odd m → (m : ℚ) = c.norm * (x k).norm → False := by
      intro k m hm e
      refine odd_contra hm (even_two_mul t) (isIntQ_eight_norm (hint k)) ?_
      rw [e, ← hS, ht]; push_cast; ring
    rcases hodd' with h | h | h
    · exact key' h k₁
    · exact key' h k₂
    · exact key' h k₃
  exact not_all_obstructed ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (pos k₁) (pos k₂) (pos k₃)
    hodd' h16 (obs o₁ k₁ k₂ k₃) (obs o₂ k₂ k₁ k₃) (obs o₃ k₃ k₁ k₂)

/-- **Steering at level `3`.**  A unit vector with `π³ x` integral reaches `e₂` in at most three
moves. -/
theorem steer3 (hL : Legendre) {x : Fin 3 → GaussRat} (hx : IsUnitVec x)
    (hint : ∀ i, IsInt (piG ^ 3 * x i)) : ReachLe 3 x (e 2) := by
  by_cases hz : ∃ q, q ≠ 2 ∧ x q = 0
  · obtain ⟨q, hq, hxq⟩ := hz
    exact (ReachLe.step (final_move hx hq hxq) (.refl 0 _)).mono (by omega)
  push Not at hz
  have h0 := hz 0 (by decide)
  have h1 := hz 1 (by decide)
  by_cases h2 : x 2 = 0
  · have s : Step Finset.univ x (e 1) := by
      refine Step.of_agree hx (isUnitVec_single 1) (p := 0) (q := 1) (fun k hk0 hk1 => ?_)
        (Finset.mem_univ _) (Finset.mem_univ _)
      have : k = 2 := by fin_cases k <;> simp_all
      subst this; simp [h2]
    exact (ReachLe.step s (.step (final_move (isUnitVec_single 1) (q := 0) (by decide)
      (by simp)) (.refl 0 _))).mono (by omega)
  have hall : ∀ i, x i ≠ 0 := by
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  by_cases hf : ∃ p q, p ≠ q ∧ q ≠ 2 ∧ IsRatSumTwoSq ((x p).norm + (x q).norm)
  · obtain ⟨p, q, hpq, hq2, a, b, hab⟩ := hf
    have s : Step Finset.univ x (update (update x p ⟨a, b⟩) q 0) :=
      step_update hx hpq (Finset.mem_univ _) (Finset.mem_univ _)
        (by rw [norm_zero, norm_apply, hab]; simp)
    exact (ReachLe.step s (.step (final_move s.2.1 hq2 update_update_right)
      (.refl 0 _))).mono (by omega)
  have hmix : ∀ {a b c : Fin 3}, a ≠ b → a ≠ c → b ≠ c → b ≠ 2 →
      ¬ Obstructed (key (mixValue x a b c)) → ReachLe 3 x (e 2) := by
    intro a b c hab hac hbc hb2 ho
    have hpos : 0 < mixValue x a b c := mul_pos (norm_pos.mpr (hall a))
      (add_pos (norm_pos.mpr (hall b)) (norm_pos.mpr (hall c)))
    obtain ⟨X, Y, Z, h⟩ := exists_rat_three_sq hL hpos ho
    obtain ⟨w₁, w₂, s₁, s₂, hw⟩ := mix_steps hx hab hac hbc (hall a) h
    exact .step s₁ (.step s₂ (.step (final_move s₂.2.1 hb2 hw) (.refl 0 _)))
  by_cases o₁ : Obstructed (key (mixValue x 0 1 2))
  swap; · exact hmix (by decide) (by decide) (by decide) (by decide) o₁
  by_cases o₂ : Obstructed (key (mixValue x 1 0 2))
  swap; · exact hmix (by decide) (by decide) (by decide) (by decide) o₂
  by_cases o₃ : Obstructed (key (mixValue x 2 0 1))
  swap; · exact hmix (by decide) (by decide) (by decide) (by decide) o₃
  exact (no_halve3 hx hint hall o₁ o₂ o₃).elim

end TwoLevel.ThreeWire

namespace TwoLevel.Bounded

open GaussRat Matrix TwoLevel.ThreeWire

variable {n : ℕ} {S : Finset (Fin n)}

/-- `ℓ` integralizing rounds take a vector of level `ℓ + k` to level `k`. -/
theorem rounds_to (k : ℕ) : ∀ (ℓ : ℕ) {x : Fin n → GaussRat}, IsUnitVec x → supp x ⊆ S →
    (∀ i, IsInt (piG ^ (ℓ + k) * x i)) →
    ∃ x', RN S (ℓ * (S.card / 2)) x x' ∧ supp x' ⊆ S ∧ ∀ i, IsInt (piG ^ k * x' i)
  | 0, x, _, hS, hint => ⟨x, .refl _ _, hS, fun i => by simpa using hint i⟩
  | ℓ + 1, x, hx, hS, hint => by
    obtain ⟨x₁, h₁, hS₁, hint₁⟩ := round (ℓ := ℓ + k) hx hS
      (fun i => by rw [show ℓ + k + 1 = ℓ + 1 + k by omega]; exact hint i)
    obtain ⟨x', h', hS', hint'⟩ := rounds_to k ℓ (h₁.unit hx) hS₁ hint₁
    exact ⟨x', (h₁.trans h').mono (by rw [Nat.succ_mul]; omega), hS', hint'⟩

/-- A unit vector with `x b = 0` and `π³ x` integral reaches `e (b.succAbove 2)` in at most three
moves avoiding wire `b`. -/
theorem steer_three3 {b : Fin 4} {x : Fin 4 → GaussRat} (hx : IsUnitVec x)
    (hint : ∀ i, IsInt (piG ^ 3 * x i)) (hb : x b = 0) :
    RN (Finset.univ.erase b) 3 x (GaussRat.e (b.succAbove 2)) := by
  have hy : IsUnitVec (x ∘ b.succAbove) := by
    unfold IsUnitVec; rw [← nrmSq_ins b, ins_restrict hb]; exact hx
  have := reach_ins b (steer3 legendre hy fun i => hint _)
  rwa [ins_restrict hb, ins_e] at this

/-- A unit vector vanishing at `3` with `π^(ℓ+3) x` integral reaches `e₂` in at most `ℓ + 3`
moves on wires `0, 1, 2`. -/
theorem steer_three_wires3 (ℓ : ℕ) {x : Fin 4 → GaussRat} (hx : IsUnitVec x) (h3 : x 3 = 0)
    (hint : ∀ i, IsInt (piG ^ (ℓ + 3) * x i)) :
    RN (Finset.univ.erase 3) (ℓ + 3) x (GaussRat.e 2) := by
  have hS : supp x ⊆ Finset.univ.erase 3 := by
    intro i hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rintro rfl; exact mem_supp.mp hi h3
  obtain ⟨x', h₁, hS', hint'⟩ := rounds_to 3 ℓ hx hS hint
  have h₁' : RN (Finset.univ.erase 3) ℓ x x' := h₁.mono (by simp)
  have h3' : x' 3 = 0 := by
    by_contra h; simpa using hS' (mem_supp.mpr h)
  exact h₁'.trans (steer_three3 (h₁.unit hx) hint' h3')

end TwoLevel.Bounded
