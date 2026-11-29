import LeanProofs.Generation.Potential
import LeanProofs.Generation.Parity
import LeanProofs.Generation.Reach

/-!
# The halving step

Let `u` be a unit vector with nonzero coordinates `α, β, γ`, such that no two coordinates
can be folded into one (the sum of their norms is never a rational sum of two squares) and
all three "mix values" are Legendre-obstructed.  Then a two-level move on the support raises
`halveT u α β γ`, the least 2-adic valuation of the three norms, by at least one, keeping
their total norm and keeping the coordinates dyadic (`halve_spec`).
-/

namespace GaussRat

open Function

variable {n : ℕ}

def mixValue (u : Fin n → GaussRat) (a b c : Fin n) : ℚ := (u a).norm * ((u b).norm + (u c).norm)

theorem gi_ne_zero_iff {A B : ℤ} : gi A B ≠ 0 ↔ A ^ 2 + B ^ 2 ≠ 0 := by
  rw [Ne, ← norm_eq_zero, norm_gi, Int.cast_eq_zero]

theorem exists_scale {z₁ z₂ z₃ : GaussRat} (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0) (h₃ : z₃ ≠ 0) :
    ∃ c : GaussRat, c ≠ 0 ∧ ∃ A₁ B₁ A₂ B₂ A₃ B₃ : ℤ,
      c * z₁ = gi A₁ B₁ ∧ c * z₂ = gi A₂ B₂ ∧ c * z₃ = gi A₃ B₃ ∧
      (Odd (A₁ ^ 2 + B₁ ^ 2) ∨ Odd (A₂ ^ 2 + B₂ ^ 2) ∨ Odd (A₃ ^ 2 + B₃ ^ 2)) := by
  set M : ℕ := z₁.re.den * z₁.im.den * z₂.re.den * z₂.im.den * z₃.re.den * z₃.im.den
  have hM : (M : GaussRat) ≠ 0 := by
    have : M ≠ 0 := by simp only [M]; positivity
    exact_mod_cast this
  obtain ⟨A₁', B₁', e₁⟩ := natCast_mul_eq_gi (z := z₁) (M := M)
    ⟨z₁.im.den * z₂.re.den * z₂.im.den * z₃.re.den * z₃.im.den, by simp only [M]; ring⟩
    ⟨z₁.re.den * z₂.re.den * z₂.im.den * z₃.re.den * z₃.im.den, by simp only [M]; ring⟩
  obtain ⟨A₂', B₂', e₂⟩ := natCast_mul_eq_gi (z := z₂) (M := M)
    ⟨z₁.re.den * z₁.im.den * z₂.im.den * z₃.re.den * z₃.im.den, by simp only [M]; ring⟩
    ⟨z₁.re.den * z₁.im.den * z₂.re.den * z₃.re.den * z₃.im.den, by simp only [M]; ring⟩
  obtain ⟨A₃', B₃', e₃⟩ := natCast_mul_eq_gi (z := z₃) (M := M)
    ⟨z₁.re.den * z₁.im.den * z₂.re.den * z₂.im.den * z₃.im.den, by simp only [M]; ring⟩
    ⟨z₁.re.den * z₁.im.den * z₂.re.den * z₂.im.den * z₃.re.den, by simp only [M]; ring⟩
  have n₁ : A₁' ^ 2 + B₁' ^ 2 ≠ 0 := gi_ne_zero_iff.mp (e₁ ▸ mul_ne_zero hM h₁)
  have n₂ : A₂' ^ 2 + B₂' ^ 2 ≠ 0 := gi_ne_zero_iff.mp (e₂ ▸ mul_ne_zero hM h₂)
  have n₃ : A₃' ^ 2 + B₃' ^ 2 ≠ 0 := gi_ne_zero_iff.mp (e₃ ▸ mul_ne_zero hM h₃)
  set w₁ := padicValInt 2 (A₁' ^ 2 + B₁' ^ 2)
  set w₂ := padicValInt 2 (A₂' ^ 2 + B₂' ^ 2)
  set w₃ := padicValInt 2 (A₃' ^ 2 + B₃' ^ 2)
  set T := min w₁ (min w₂ w₃)
  have dv : ∀ {A B : ℤ} (k : ℕ), A ^ 2 + B ^ 2 ≠ 0 →
      (k ≤ padicValInt 2 (A ^ 2 + B ^ 2) ↔ (2 : ℤ) ^ k ∣ A ^ 2 + B ^ 2) := by
    intro A B k h0
    rw [← le_padicValRat_iff h0, padicValRat.of_int]
    exact Nat.cast_le.symm
  obtain ⟨A₁, B₁, f₁⟩ := (two_pow_dvd_iff_exists A₁' B₁' T).mp ((dv T n₁).mp (by omega))
  obtain ⟨A₂, B₂, f₂⟩ := (two_pow_dvd_iff_exists A₂' B₂' T).mp ((dv T n₂).mp (by omega))
  obtain ⟨A₃, B₃, f₃⟩ := (two_pow_dvd_iff_exists A₃' B₃' T).mp ((dv T n₃).mp (by omega))
  have hP : (1 - I) ^ T ≠ 0 := pow_ne_zero _ one_sub_I_ne_zero
  refine ⟨(M : GaussRat) / (1 - I) ^ T, div_ne_zero hM hP, A₁, B₁, A₂, B₂, A₃, B₃, ?_, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, e₁, f₁, mul_div_cancel_left₀ _ hP]
  · rw [div_mul_eq_mul_div, e₂, f₂, mul_div_cancel_left₀ _ hP]
  · rw [div_mul_eq_mul_div, e₃, f₃, mul_div_cancel_left₀ _ hP]
  · by_contra hc
    simp only [not_or, Int.not_odd_iff_even] at hc
    obtain ⟨c₁, c₂, c₃⟩ := hc
    have up : ∀ {A' B' A B : ℤ}, gi A' B' = (1 - I) ^ T * gi A B → A' ^ 2 + B' ^ 2 ≠ 0 →
        Even (A ^ 2 + B ^ 2) → T + 1 ≤ padicValInt 2 (A' ^ 2 + B' ^ 2) := by
      intro A' B' A B hf h0 he
      apply (dv (T + 1) h0).mpr
      have hn := congrArg norm hf
      rw [norm_mul, norm_gi, norm_gi, norm_pow, norm_one_sub_I] at hn
      have hn' : A' ^ 2 + B' ^ 2 = 2 ^ T * (A ^ 2 + B ^ 2) := by exact_mod_cast hn
      obtain ⟨k, hk⟩ := he
      exact ⟨k, by rw [hn', hk, pow_succ]; ring⟩
    have := up f₁ n₁ c₁
    have := up f₂ n₂ c₂
    have := up f₃ n₃ c₃
    omega

theorem val2_norm_of_scale {c z : GaussRat} (hc : c ≠ 0) (hz : z ≠ 0) {X Y : ℤ}
    (h : c * z = gi X Y) : padicValRat 2 z.norm = padicValRat 2 (((X ^ 2 + Y ^ 2 : ℤ)) : ℚ) - padicValRat 2 c.norm := by
  have hn := congrArg norm h
  rw [norm_mul, norm_gi] at hn
  rw [← hn, padicValRat.mul (norm_ne_zero.mpr hc) (norm_ne_zero.mpr hz)]
  ring

theorem le_val2_norm_iff {c z : GaussRat} (hc : c ≠ 0) (hz : z ≠ 0) {X Y : ℤ}
    (h : c * z = gi X Y) {t : ℤ} (hL : padicValRat 2 c.norm = -t) :
    t + 2 ≤ padicValRat 2 z.norm ↔ (4 : ℤ) ∣ X ^ 2 + Y ^ 2 := by
  have h0 : X ^ 2 + Y ^ 2 ≠ 0 := gi_ne_zero_iff.mp (h ▸ mul_ne_zero hc hz)
  rw [val2_norm_of_scale hc hz h, hL, show (4 : ℤ) = 2 ^ 2 by norm_num,
    ← le_padicValRat_iff h0 2]
  push_cast
  constructor <;> intro h' <;> linarith

theorem norm_s {s : GaussRat} (hs : s = 1 ∨ s = I) : s.norm = 1 := by
  rcases hs with rfl | rfl
  · exact norm_one
  · exact norm_I

theorem halve_terms_ne_zero {x y s : GaussRat} (hs : s = 1 ∨ s = I)
    (hf : ¬ IsRatSumTwoSq (x.norm + y.norm)) : x + s * y ≠ 0 ∧ s * y - x ≠ 0 := by
  have hne : x.norm ≠ y.norm := by
    intro he
    apply hf
    rw [he, ← two_mul]
    exact isRatSumTwoSq_two_mul.mpr (isRatSumTwoSq_norm y)
  constructor
  · intro h
    apply hne
    rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_mul, norm_s hs, one_mul]
  · intro h
    apply hne
    rw [← sub_eq_zero.mp h, norm_mul, norm_s hs, one_mul]

theorem val2_norm_div_one_add_I {z : GaussRat} (hz : z ≠ 0) :
    padicValRat 2 (z / (1 + I)).norm = padicValRat 2 z.norm - 1 := by
  rw [norm_div, norm_one_add_I, padicValRat.div (norm_ne_zero.mpr hz) two_ne_zero, padicValRat_two]

theorem halve_core {x y c : GaussRat} {t : ℤ} {a b a' b' : ℤ} (hc : c ≠ 0)
    (hL : padicValRat 2 c.norm = -t) (hcp : c * x = gi a b) (hcq : c * y = gi a' b')
    (hop : Odd (a ^ 2 + b ^ 2)) (hoq : Odd (a' ^ 2 + b' ^ 2))
    (hf : ¬ IsRatSumTwoSq (x.norm + y.norm)) :
    ∃ s : GaussRat, (s = 1 ∨ s = I) ∧ (x + s * y) / (1 + I) ≠ 0 ∧ (s * y - x) / (1 + I) ≠ 0 ∧
      t + 1 ≤ padicValRat 2 ((x + s * y) / (1 + I)).norm ∧ t + 1 ≤ padicValRat 2 ((s * y - x) / (1 + I)).norm ∧
      ((x + s * y) / (1 + I)).norm + ((s * y - x) / (1 + I)).norm = x.norm + y.norm := by
  obtain ⟨s, X, Y, hs, hXY, h4⟩ : ∃ s : GaussRat, ∃ X Y : ℤ, (s = 1 ∨ s = I) ∧
      c * (x + s * y) = gi X Y ∧ (4 : ℤ) ∣ X ^ 2 + Y ^ 2 := by
    rcases four_dvd_halve_choice hop hoq with h4 | h4
    · refine ⟨1, _, _, Or.inl rfl, ?_, h4⟩
      rw [mul_add, mul_left_comm, hcp, hcq]
      ext <;> simp [gi]
    · refine ⟨I, _, _, Or.inr rfl, ?_, h4⟩
      rw [mul_add, mul_left_comm, hcp, hcq]
      ext <;> simp [gi, I]; ring
  obtain ⟨hw, hv⟩ := halve_terms_ne_zero hs hf
  have hw2 := (le_val2_norm_iff hc hw hXY hL).mpr h4
  obtain ⟨⟨X', rfl⟩, ⟨Y', rfl⟩⟩ := even_of_four_dvd h4
  have hcv : c * (s * y - x) = gi (X' + X' - 2 * a) (Y' + Y' - 2 * b) := by
    have : c * (s * y - x) = c * (x + s * y) - 2 * (c * x) := by ring
    rw [this, hXY, hcp]
    ext <;> simp [gi]
  have hv2 : t + 2 ≤ padicValRat 2 (s * y - x).norm :=
    (le_val2_norm_iff hc hv hcv hL).mpr ⟨(X' - a) ^ 2 + (Y' - b) ^ 2, by ring⟩
  refine ⟨s, hs, div_ne_zero hw one_add_I_ne_zero, div_ne_zero hv one_add_I_ne_zero, ?_, ?_, ?_⟩
  · rw [val2_norm_div_one_add_I hw]; omega
  · rw [val2_norm_div_one_add_I hv]; omega
  · rw [norm_div, norm_div, norm_one_add_I, add_comm x]
    have := norm_add_add_norm_sub (s * y) x
    rw [norm_mul, norm_s hs, one_mul] at this
    linarith

theorem scaled_norm_cast {c z : GaussRat} {A B : ℤ} (h : c * z = gi A B) :
    ((A.natAbs ^ 2 + B.natAbs ^ 2 : ℕ) : ℚ) = c.norm * z.norm := by
  have hn := congrArg norm h
  rw [norm_mul, norm_gi] at hn
  rw [hn]
  push_cast
  simp only [Nat.cast_natAbs, Int.cast_abs, sq_abs]

theorem natAbs_sq_add_sq (A B : ℤ) : ((A.natAbs ^ 2 + B.natAbs ^ 2 : ℕ) : ℤ) = A ^ 2 + B ^ 2 := by
  push_cast; simp [sq_abs]

theorem scaled_odd {A B : ℤ} : Odd (A.natAbs ^ 2 + B.natAbs ^ 2) ↔ Odd (A ^ 2 + B ^ 2) := by
  rw [← natAbs_sq_add_sq, Int.odd_natCast]

theorem val2_natCast_eq_zero_of_odd {m : ℕ} (h : Odd m) : padicValRat 2 (m : ℚ) = 0 := by
  rw [padicValRat.of_nat]
  have : ¬ 2 ∣ m := by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr h
  simp [multiplicity_eq_zero_of_not_dvd this]

theorem one_le_val2_natCast_of_even {m : ℕ} (h0 : m ≠ 0) (h : Even m) : 1 ≤ padicValRat 2 (m : ℚ) := by
  rw [padicValRat.of_nat]
  have := (Nat.pow_dvd_iff_le_multiplicity (p := 2) (k := 1) (by norm_num) h0).mp
    (by rw [pow_one]; exact even_iff_two_dvd.mp h)
  exact_mod_cast this

theorem halve_finish {u : Fin n → GaussRat} (hu : IsUnitVec u) {α β γ p q r : Fin n}
    (hperm : (p = α ∧ q = β ∧ r = γ) ∨ (p = α ∧ q = γ ∧ r = β) ∨ (p = β ∧ q = γ ∧ r = α))
    (hp : p ∈ supp u) (hq : q ∈ supp u) (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q)
    {c : GaussRat} {a b a' b' : ℤ} (hc : c ≠ 0) (hLt : padicValRat 2 c.norm = -halveT u α β γ)
    (hcp : c * u p = gi a b) (hcq : c * u q = gi a' b') (hop : Odd (a ^ 2 + b ^ 2))
    (hoq : Odd (a' ^ 2 + b' ^ 2)) (hr : halveT u α β γ + 1 ≤ padicValRat 2 (u r).norm)
    (hf : ¬ IsRatSumTwoSq ((u p).norm + (u q).norm)) :
    ∃ u', Step (supp u) u u' ∧ supp u' = supp u ∧ halveT u α β γ + 1 ≤ halveT u' α β γ ∧
      (u' α).norm + (u' β).norm + (u' γ).norm = (u α).norm + (u β).norm + (u γ).norm ∧
      ∀ D : ℚ, DyadicVec D u → DyadicVec D u' := by
  obtain ⟨s, hs, hp', hq', n_p, n_q, hsum⟩ := halve_core hc hLt hcp hcq hop hoq hf
  have e_p : halveMove u p q s p = (u p + s * u q) / (1 + I) := update_update_left hpq
  have e_q : halveMove u p q s q = (s * u q - u p) / (1 + I) := update_update_right
  have e_k : ∀ k, k ≠ p → k ≠ q → halveMove u p q s k = u k :=
    fun k hkp hkq => update_update_ne hkp hkq
  have hstep : Step (supp u) u (halveMove u p q s) := step_update hu hpq hp hq hsum
  rw [← e_p] at hp' n_p
  rw [← e_q] at hq' n_q
  rw [← e_p, ← e_q] at hsum
  have n_r := e_k r hrp hrq
  refine ⟨halveMove u p q s, hstep, ?_, ?_, ?_,
    fun D hD => dyadicVec_halveMove hs hD⟩
  · ext k
    rw [mem_supp, mem_supp]
    by_cases hkp : k = p
    · subst hkp; exact ⟨fun _ => mem_supp.mp hp, fun _ => hp'⟩
    by_cases hkq : k = q
    · subst hkq; exact ⟨fun _ => mem_supp.mp hq, fun _ => hq'⟩
    rw [e_k k hkp hkq]
  · show halveT u α β γ + 1 ≤ min (padicValRat 2 (halveMove u p q s α).norm)
      (min (padicValRat 2 (halveMove u p q s β).norm) (padicValRat 2 (halveMove u p q s γ).norm))
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rw [n_r] <;> omega
  · rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rw [n_r] <;> linarith

theorem halve_spec {u : Fin n → GaussRat} (hu : IsUnitVec u) {α β γ : Fin n}
    (hα : α ∈ supp u) (hβ : β ∈ supp u) (hγ : γ ∈ supp u) (hαβ : α ≠ β) (hαγ : α ≠ γ)
    (hβγ : β ≠ γ) (hfold : ∀ x y, x ∈ supp u → y ∈ supp u → x ≠ y →
      ¬ IsRatSumTwoSq ((u x).norm + (u y).norm))
    (o₁ : Obstructed (key (mixValue u α β γ))) (o₂ : Obstructed (key (mixValue u β α γ)))
    (o₃ : Obstructed (key (mixValue u γ α β))) :
    ∃ u', Step (supp u) u u' ∧ supp u' = supp u ∧ halveT u α β γ + 1 ≤ halveT u' α β γ ∧
      (u' α).norm + (u' β).norm + (u' γ).norm = (u α).norm + (u β).norm + (u γ).norm ∧
      ∀ D : ℚ, DyadicVec D u → DyadicVec D u' := by
  obtain ⟨c, hc, A₁, B₁, A₂, B₂, A₃, B₃, e₁, e₂, e₃, hodd⟩ :=
    exists_scale (mem_supp.mp hα) (mem_supp.mp hβ) (mem_supp.mp hγ)
  have hlam : 0 < c.norm := norm_pos.mpr hc
  have k₁ := scaled_norm_cast e₁
  have k₂ := scaled_norm_cast e₂
  have k₃ := scaled_norm_cast e₃
  set m₁ := A₁.natAbs ^ 2 + B₁.natAbs ^ 2
  set m₂ := A₂.natAbs ^ 2 + B₂.natAbs ^ 2
  set m₃ := A₃.natAbs ^ 2 + B₃.natAbs ^ 2
  have pos : ∀ {k : Fin n} {m : ℕ}, k ∈ supp u → (m : ℚ) = c.norm * (u k).norm → m ≠ 0 :=
    fun hk e h => (mul_pos hlam (norm_pos.mpr (mem_supp.mp hk))).ne' (by rw [← e, h]; simp)
  have obs : ∀ {a b c' : Fin n} {ma mb mc : ℕ}, a ∈ supp u → b ∈ supp u → c' ∈ supp u →
      Obstructed (key (mixValue u a b c')) → (ma : ℚ) = c.norm * (u a).norm →
      (mb : ℚ) = c.norm * (u b).norm → (mc : ℚ) = c.norm * (u c').norm →
      Obstructed (ma * (mb + mc)) := by
    intro a b c' ma mb mc ha hb hc' ho ea eb ec
    have hpos : 0 < mixValue u a b c' := mul_pos (norm_pos.mpr (mem_supp.mp ha))
      (add_pos (norm_pos.mpr (mem_supp.mp hb)) (norm_pos.mpr (mem_supp.mp hc')))
    have h1 := (obstructed_key_mul_sq (c := c.norm) hpos hlam.ne').mpr ho
    have h2 : c.norm ^ 2 * mixValue u a b c' = ((ma * (mb + mc) : ℕ) : ℚ) := by
      push_cast; rw [ea, eb, ec, mixValue]; ring
    rwa [h2, key_natCast] at h1
  have par := parity_two_odd ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (pos hα k₁) (pos hβ k₂)
    (pos hγ k₃) (by simpa only [← scaled_odd] using hodd) (obs hα hβ hγ o₁ k₁ k₂ k₃)
    (obs hβ hα hγ o₂ k₂ k₁ k₃) (obs hγ hα hβ o₃ k₃ k₁ k₂)
  have nv : ∀ {k : Fin n} {m : ℕ}, k ∈ supp u → (m : ℚ) = c.norm * (u k).norm →
      padicValRat 2 (u k).norm = padicValRat 2 (m : ℚ) - padicValRat 2 c.norm := by
    intro k m hk e
    rw [e, padicValRat.mul hlam.ne' (norm_pos.mpr (mem_supp.mp hk)).ne']
    ring
  have v₁ := nv hα k₁
  have v₂ := nv hβ k₂
  have v₃ := nv hγ k₃
  have nn : ∀ m : ℕ, 0 ≤ padicValRat 2 (m : ℚ) := fun m => by rw [padicValRat.of_nat]; positivity
  have nn₁ := nn m₁
  have nn₂ := nn m₂
  have nn₃ := nn m₃
  have htdef : halveT u α β γ = min (padicValRat 2 (u α).norm) (min (padicValRat 2 (u β).norm) (padicValRat 2 (u γ).norm)) :=
    rfl
  rcases par with ⟨q₁, q₂, q₃⟩ | ⟨q₁, q₂, q₃⟩ | ⟨q₁, q₂, q₃⟩
  · have z₁ := val2_natCast_eq_zero_of_odd q₁
    have z₂ := val2_natCast_eq_zero_of_odd q₂
    have z₃ := one_le_val2_natCast_of_even (pos hγ k₃) q₃
    have a₁ : padicValRat 2 (u α).norm = -padicValRat 2 c.norm := by linarith
    have a₂ : padicValRat 2 (u β).norm = -padicValRat 2 c.norm := by linarith
    have a₃ : -padicValRat 2 c.norm + 1 ≤ padicValRat 2 (u γ).norm := by linarith
    have ht : halveT u α β γ = -padicValRat 2 c.norm := by rw [htdef]; omega
    exact halve_finish hu (Or.inl ⟨rfl, rfl, rfl⟩) hα hβ hαβ hαγ.symm hβγ.symm hc
      (by rw [ht]; ring) e₁ e₂ (scaled_odd.mp q₁) (scaled_odd.mp q₂) (by rw [ht]; linarith)
      (hfold _ _ hα hβ hαβ)
  · have z₁ := val2_natCast_eq_zero_of_odd q₁
    have z₂ := one_le_val2_natCast_of_even (pos hβ k₂) q₂
    have z₃ := val2_natCast_eq_zero_of_odd q₃
    have a₁ : padicValRat 2 (u α).norm = -padicValRat 2 c.norm := by linarith
    have a₂ : -padicValRat 2 c.norm + 1 ≤ padicValRat 2 (u β).norm := by linarith
    have a₃ : padicValRat 2 (u γ).norm = -padicValRat 2 c.norm := by linarith
    have ht : halveT u α β γ = -padicValRat 2 c.norm := by rw [htdef]; omega
    exact halve_finish hu (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hα hγ hαγ hαβ.symm hβγ hc
      (by rw [ht]; ring) e₁ e₃ (scaled_odd.mp q₁) (scaled_odd.mp q₃) (by rw [ht]; linarith)
      (hfold _ _ hα hγ hαγ)
  · have z₁ := one_le_val2_natCast_of_even (pos hα k₁) q₁
    have z₂ := val2_natCast_eq_zero_of_odd q₂
    have z₃ := val2_natCast_eq_zero_of_odd q₃
    have a₁ : -padicValRat 2 c.norm + 1 ≤ padicValRat 2 (u α).norm := by linarith
    have a₂ : padicValRat 2 (u β).norm = -padicValRat 2 c.norm := by linarith
    have a₃ : padicValRat 2 (u γ).norm = -padicValRat 2 c.norm := by linarith
    have ht : halveT u α β γ = -padicValRat 2 c.norm := by rw [htdef]; omega
    exact halve_finish hu (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hβ hγ hβγ hαβ hαγ hc
      (by rw [ht]; ring) e₂ e₃ (scaled_odd.mp q₂) (scaled_odd.mp q₃) (by rw [ht]; linarith)
      (hfold _ _ hβ hγ hβγ)

end GaussRat
