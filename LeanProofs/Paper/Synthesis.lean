import LeanProofs.Paper.NumberTheory

/-!
# §4 Synthesis

A *step* `x → y` (Definition 4.2) is `GaussRat.Step S x y`: unit vectors differing on at most two
wires, all in `S`; it is one gate (`step_circuit`).  A *chain* (Definition 4.3) is
`GaussRat.Reach S`, a sequence of steps, and it is a circuit on `S` (`chain_circuit`).

* Definition 4.1 (exceptional numbers): `Paper.Exceptional` (in `NumberTheory`).
* Lemma 4.4 (**fold**) `fold`; Lemma 4.5 (**mix**) `mix`.
* Lemma 4.6 (**halve**) `halve`, in the integral form of Lemma 4.9.
* Lemma 4.7 (small support) `small`; Lemma 4.8 (rescaling) `rescale`.
* Lemma 4.9 (integral form) `integral`, `div_while_even`; Lemma 4.10 (halving ends) `halving`.
* Lemma 4.11 (clearing a wire) `clear`; Lemma 4.12 (**reduce**) `reduce`, `reduce_circuit`.
* Theorem 1.7 (Theorem A, synthesis) `synthesis`; Lemma 4.13 (**strip**) `strip`.
-/

namespace Paper

open GaussRat Matrix Function

variable {n : ℕ}

/-! ## Steps and chains (Definitions 4.2, 4.3) -/

section Steps

variable {S : Finset (Fin n)} {x y z : Fin n → K}

/-- **Definition 4.2.**  A step `x → y` is one gate on the wires where `x, y` differ (a phase
gate if they differ on one wire, the map `h_{x→y}` if on two), or the empty circuit if
`x = y`. -/
theorem step_circuit (h : Step S x y) :
    ∃ C : Circuit n, C.On (diffSet x y) ∧ C.length ≤ 1 ∧ ⟦C⟧ *ᵥ x = y := by
  obtain ⟨hx, hy, hc, -⟩ := h
  have hn : nrmSq x = nrmSq y := by unfold IsUnitVec at hx hy; rw [hx, hy]
  by_cases hxy : x = y
  · exact ⟨[], Circuit.On.nil, by simp, by simp [hxy]⟩
  have hne : (diffSet x y).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    apply hxy; funext k
    by_contra hk
    have : k ∈ diffSet x y := by simp [diffSet, hk]
    simp [h0] at this
  interval_cases hcard : (diffSet x y).card
  · exact absurd (Finset.card_pos.mpr hne) (by omega)
  · -- one wire: a phase `c = y_j / x_j`
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
    have hag : ∀ k, k ≠ j → x k = y k := fun k hk =>
      agree_of_diffSet (T := {j}) hj.le k (by simpa using hk)
    have hsplit : ∀ w : Fin n → K, nrmSq w = (w j).norm + ∑ k ∈ Finset.univ.erase j, (w k).norm :=
      fun w => (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
    have hrest : ∑ k ∈ Finset.univ.erase j, (x k).norm = ∑ k ∈ Finset.univ.erase j, (y k).norm :=
      Finset.sum_congr rfl fun k hk => by rw [hag k (Finset.ne_of_mem_erase hk)]
    have hnj : (x j).norm = (y j).norm := by
      have := hsplit x; have := hsplit y; linarith
    have hxj : x j ≠ 0 := by
      intro h0
      have hyj : y j = 0 := by rw [← norm_eq_zero, ← hnj, h0, norm_zero]
      have : j ∈ diffSet x y := by rw [hj]; simp
      simp [diffSet, h0, hyj] at this
    have hc1 : (y j / x j).norm = 1 := by
      rw [norm_div, hnj, div_self (by rw [← hnj]; exact norm_ne_zero.mpr hxj)]
    refine ⟨[.phase j (y j / x j) hc1], ?_, by simp, ?_⟩
    · rw [Circuit.on_singleton, hj]; exact subset_rfl
    · rw [Circuit.mat_singleton]
      show phaseMat j _ *ᵥ x = y
      rw [phaseMat_mulVec, div_mul_cancel₀ _ hxj]
      funext k
      by_cases hk : k = j
      · subst hk; simp
      · rw [update_of_ne hk, hag k hk]
  · -- two wires: one map gate
    obtain ⟨j, k, hjk, hjk'⟩ := Finset.card_eq_two.mp hcard
    obtain ⟨g, hgw, hgm⟩ := exists_map_gate hjk hxy hn hjk'.le
    refine ⟨[g], ?_, by simp, ?_⟩
    · rw [Circuit.on_singleton, hgw, hjk']
    · rw [Circuit.mat_singleton, hgm]; exact reflect_mulVec hn

/-- **Definition 4.3.**  A chain `x₀ → ⋯ → x_k` on `S` is the circuit `h_{x₀→x₁} ⋯ h_{x_{k-1}→x_k}`
on `S`, and it sends `x₀` to `x_k`. -/
theorem chain_circuit (h : Reach S x y) : ∃ C : Circuit n, C.On S ∧ ⟦C⟧ *ᵥ x = y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], Circuit.On.nil, by simp⟩
  | @head x z hxz _ ih =>
    obtain ⟨C₂, hC₂, h₂⟩ := ih
    obtain ⟨C₁, hC₁, -, h₁⟩ := step_circuit hxz
    refine ⟨C₁ ++ C₂, (hC₁.mono hxz.2.2.2).append hC₂, ?_⟩
    rw [Circuit.mat_append, ← mulVec_mulVec, h₁, h₂]

/-- A chain on `S` changes no wire outside `S`. -/
theorem Reach.agree (h : Reach S x y) : ∀ i ∉ S, x i = y i := by
  induction h with
  | refl => intro i _; rfl
  | tail _ hst ih =>
    intro i hi
    rw [ih i hi]
    by_contra hne
    exact hi (hst.2.2.2 (by simp [diffSet, hne]))

end Steps

/-! ## Three kinds of step -/

section Rules

variable {S : Finset (Fin n)} {u : Fin n → K}

theorem nn_iff_isRatSumTwoSq (r : ℚ) : r ∈ NN ↔ IsRatSumTwoSq r := by
  constructor
  · rintro ⟨z, hz⟩; exact ⟨z.re, z.im, by rw [← hz, norm_apply]⟩
  · rintro ⟨a, b, h⟩; exact ⟨⟨a, b⟩, by rw [norm_apply, h]⟩

/-- **Lemma 4.4 (fold).**  If `‖u_k‖² + ‖u_l‖² = ‖λ‖²`, then `h_{u → λ e_k}` on `k, l` is a step
that clears wire `l` and puts `λ` on wire `k`. -/
theorem fold (hu : IsUnitVec u) {k l : Fin n} (hkl : k ≠ l) {lam : K}
    (h : (u k).norm + (u l).norm = lam.norm) :
    Step {k, l} u (update (update u k lam) l 0) :=
  step_update hu hkl (by simp) (by simp) (by rw [norm_zero, add_zero, h])

/-- **Lemma 4.5 (mix).**  If `u_j ≠ 0` and `‖u_j‖²(‖u_k‖² + ‖u_l‖²) = X² + Y² + Z²`, then with
`ρ = X/‖u_j‖²` and `σ = (Y + iZ)/‖u_j‖²` there are two steps
`u → u' = (u_j, σ u_j, ρ u_j)` (on `l, k`) and `u' → u'' = ((ρ + i) u_j, σ u_j, 0)` (on `j, k`),
rows `j, l, k`. -/
theorem mix (hu : IsUnitVec u) {j k l : Fin n} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hj : u j ≠ 0) {X Y Z : ℚ} (h : (u j).norm * ((u k).norm + (u l).norm) = X ^ 2 + Y ^ 2 + Z ^ 2) :
    let ρ : ℚ := X / (u j).norm
    let σ : K := (⟨Y, Z⟩ : K) / ((u j).norm : K)
    let u' := update (update u l (σ * u j)) k ((ρ : K) * u j)
    Step {l, k} u u' ∧
      Step {j, k} u' (update (update u' j (((ρ : K) + I) * u j)) k 0) := by
  intro ρ σ u'
  have hN : (u j).norm ≠ 0 := norm_ne_zero.mpr hj
  have s₁ : Step {l, k} u u' := by
    refine step_update hu hkl.symm (by simp) (by simp) ?_
    have hYZ : (⟨Y, Z⟩ : K).norm = Y ^ 2 + Z ^ 2 := norm_apply _
    rw [GaussRat.norm_mul, GaussRat.norm_mul, norm_ratCast, norm_div, norm_ratCast, hYZ]
    have : (u k).norm + (u l).norm = (X ^ 2 + Y ^ 2 + Z ^ 2) / (u j).norm := by
      rw [← h]; field_simp
    rw [add_comm ((u l).norm), this]
    simp only [ρ]
    field_simp
    ring
  have e_j : u' j = u j := update_update_ne hjl hjk
  have e_k : u' k = (ρ : K) * u j := update_update_right
  refine ⟨s₁, step_update s₁.2.1 hjk (by simp) (by simp) ?_⟩
  rw [e_j, e_k, norm_zero, GaussRat.norm_mul, GaussRat.norm_mul, norm_ratCast]
  simp only [norm_apply, re_add, im_add, re_ratCast, im_ratCast, re_I, im_I]
  ring

end Rules

/-! ## Gaussian integers and integral form -/

section Integral

/-- `z ∈ ℤ[i]`. -/
def GInt (z : K) : Prop := ∃ a b : ℤ, z = gi a b

/-- `z ∈ ℤ[i]` and `‖z‖²` is odd. -/
def OddN (z : K) : Prop := ∃ a b : ℤ, z = gi a b ∧ Odd (a ^ 2 + b ^ 2)

/-- `z ∈ ℤ[i]` and `‖z‖²` is even. -/
def EvenN (z : K) : Prop := ∃ a b : ℤ, z = gi a b ∧ Even (a ^ 2 + b ^ 2)

theorem gi_inj {a b a' b' : ℤ} (h : gi a b = gi a' b') : a = a' ∧ b = b' := by
  have h1 := congrArg GaussRat.re h
  have h2 := congrArg GaussRat.im h
  simp only [gi] at h1 h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem GInt.odd_or_even {z : K} (h : GInt z) : OddN z ∨ EvenN z := by
  obtain ⟨a, b, rfl⟩ := h
  rcases Int.even_or_odd (a ^ 2 + b ^ 2) with he | ho
  · exact Or.inr ⟨a, b, rfl, he⟩
  · exact Or.inl ⟨a, b, rfl, ho⟩

theorem GInt.one_le_norm {z : K} (h : GInt z) (hz : z ≠ 0) : 1 ≤ z.norm := by
  obtain ⟨a, b, rfl⟩ := h
  rw [norm_gi]
  have h0 : a ^ 2 + b ^ 2 ≠ 0 := gi_ne_zero_iff.mp hz
  have : 1 ≤ a ^ 2 + b ^ 2 := by
    have := lt_of_le_of_ne (by positivity : (0:ℤ) ≤ a ^ 2 + b ^ 2) (Ne.symm h0); omega
  exact_mod_cast this

theorem EvenN.gInt {z : K} (h : EvenN z) : GInt z := by
  obtain ⟨a, b, rfl, -⟩ := h; exact ⟨a, b, rfl⟩

/-- Dividing an even-norm Gaussian integer by `1 - i` (Lemma A.4 (ii)). -/
theorem EvenN.div {z : K} (h : EvenN z) : GInt (z / (1 - I)) := by
  obtain ⟨a, b, rfl, he⟩ := h
  obtain ⟨c, d, -, -, hcd, -⟩ := twosq_even (even_iff_two_dvd.mp he)
  refine ⟨c, d, ?_⟩
  rw [div_eq_iff one_sub_I_ne_zero, mul_comm]
  exact hcd

theorem norm_div_one_sub_I_mul (c z : K) (k : ℕ) :
    (c / (1 - I) ^ k * z).norm = (c * z).norm / 2 ^ k := by
  rw [GaussRat.norm_mul, norm_div, norm_pow, norm_one_sub_I, GaussRat.norm_mul]; ring

/-- The scaled entries `c u_α, c u_β, c u_γ` lie in `ℤ[i]` and their norms are not all even
(integral form, Lemma 4.9). -/
structure IntForm (u : Fin n → K) (α β γ : Fin n) (c : K) : Prop where
  ne : c ≠ 0
  gα : GInt (c * u α)
  gβ : GInt (c * u β)
  gγ : GInt (c * u γ)
  odd : OddN (c * u α) ∨ OddN (c * u β) ∨ OddN (c * u γ)

/-- `Σ = ‖c u_α‖² + ‖c u_β‖² + ‖c u_γ‖²`, a positive integer in integral form. -/
def Sig (u : Fin n → K) (α β γ : Fin n) (c : K) : ℚ :=
  (c * u α).norm + (c * u β).norm + (c * u γ).norm

theorem sig_eq (u : Fin n → K) (α β γ : Fin n) (c : K) :
    Sig u α β γ c = c.norm * ((u α).norm + (u β).norm + (u γ).norm) := by
  simp only [Sig, GaussRat.norm_mul]; ring

theorem three_le_sig {u : Fin n → K} {α β γ : Fin n} {c : K} (hc : c ≠ 0) (hα : u α ≠ 0)
    (hβ : u β ≠ 0) (hγ : u γ ≠ 0) (gα : GInt (c * u α)) (gβ : GInt (c * u β))
    (gγ : GInt (c * u γ)) : 3 ≤ Sig u α β γ c := by
  have := gα.one_le_norm (mul_ne_zero hc hα)
  have := gβ.one_le_norm (mul_ne_zero hc hβ)
  have := gγ.one_le_norm (mul_ne_zero hc hγ)
  unfold Sig; linarith

/-- **Lemma 4.9 (integral form)**, first half: after rescaling, `u_α, u_β, u_γ ∈ ℤ[i]` with norms
not all even. -/
theorem integral {u : Fin n → K} {α β γ : Fin n} (hα : u α ≠ 0) (hβ : u β ≠ 0) (hγ : u γ ≠ 0) :
    ∃ c, IntForm u α β γ c := by
  obtain ⟨c, hc, A₁, B₁, A₂, B₂, A₃, B₃, e₁, e₂, e₃, hodd⟩ := exists_scale hα hβ hγ
  refine ⟨c, hc, ⟨_, _, e₁⟩, ⟨_, _, e₂⟩, ⟨_, _, e₃⟩, ?_⟩
  rcases hodd with h | h | h
  · exact Or.inl ⟨_, _, e₁, h⟩
  · exact Or.inr (Or.inl ⟨_, _, e₂, h⟩)
  · exact Or.inr (Or.inr ⟨_, _, e₃, h⟩)

/-- **Lemma 4.9 (integral form)**, second half: divide by `1 - i` while all three norms are
even.  This stops, as it halves the positive integer `Σ`. -/
theorem div_while_even {u : Fin n → K} {α β γ : Fin n} (hα : u α ≠ 0) (hβ : u β ≠ 0)
    (hγ : u γ ≠ 0) {c : K} (hc : c ≠ 0) (gα : GInt (c * u α)) (gβ : GInt (c * u β))
    (gγ : GInt (c * u γ)) : ∃ k : ℕ, IntForm u α β γ (c / (1 - I) ^ k) := by
  suffices H : ∀ N : ℕ, ∀ c : K, c ≠ 0 → GInt (c * u α) → GInt (c * u β) → GInt (c * u γ) →
      Sig u α β γ c ≤ N → ∃ k : ℕ, IntForm u α β γ (c / (1 - I) ^ k) by
    obtain ⟨N, hN⟩ := exists_nat_ge (Sig u α β γ c)
    exact H N c hc gα gβ gγ hN
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro c hc gα gβ gγ hN
  by_cases hodd : OddN (c * u α) ∨ OddN (c * u β) ∨ OddN (c * u γ)
  · exact ⟨0, by simpa using (⟨hc, gα, gβ, gγ, hodd⟩ : IntForm u α β γ c)⟩
  simp only [not_or] at hodd
  have eα := gα.odd_or_even.resolve_left hodd.1
  have eβ := gβ.odd_or_even.resolve_left hodd.2.1
  have eγ := gγ.odd_or_even.resolve_left hodd.2.2
  set c' := c / (1 - I) with hc'
  have hc'0 : c' ≠ 0 := div_ne_zero hc one_sub_I_ne_zero
  have mul' : ∀ z : K, c' * z = c * z / (1 - I) := fun z => by rw [hc']; ring
  have g'α : GInt (c' * u α) := mul' _ ▸ eα.div
  have g'β : GInt (c' * u β) := mul' _ ▸ eβ.div
  have g'γ : GInt (c' * u γ) := mul' _ ▸ eγ.div
  have hsig : Sig u α β γ c' = Sig u α β γ c / 2 := by
    have := fun z => norm_div_one_sub_I_mul c z 1
    simp only [pow_one] at this
    simp only [Sig, hc', this]; ring
  have h3 := three_le_sig hc'0 hα hβ hγ g'α g'β g'γ
  have hlt : Sig u α β γ c' ≤ ((N - 1 : ℕ) : ℚ) := by
    have hN1 : 1 ≤ N := by
      have : (1 : ℚ) ≤ N := by linarith
      exact_mod_cast this
    rw [Nat.cast_sub hN1]; push_cast; linarith
  obtain ⟨k, hk⟩ := IH (N - 1) (by
    have : (1 : ℚ) ≤ N := by linarith
    have : 1 ≤ N := by exact_mod_cast this
    omega) c' hc'0 g'α g'β g'γ hlt
  refine ⟨k + 1, ?_⟩
  rwa [hc', div_div, ← pow_succ'] at hk

theorem IntForm.three_le_sig {u : Fin n → K} {α β γ : Fin n} {c : K} (h : IntForm u α β γ c)
    (hα : u α ≠ 0) (hβ : u β ≠ 0) (hγ : u γ ≠ 0) : 3 ≤ Sig u α β γ c :=
  Paper.three_le_sig h.ne hα hβ hγ h.gα h.gβ h.gγ

end Integral

/-! ## Lemma 4.8 (rescaling) -/

/-- **Lemma 4.8 (rescaling).**  Multiplying the entries by a common `c ≠ 0` changes neither the
maps (`h_{cu→cu'} = h_{u→u'}`) nor the hypotheses of **fold** (`‖u_k‖² + ‖u_l‖² ∈ NN`) and
**mix** (the mix value being exceptional). -/
theorem rescale {c : K} (hc : c ≠ 0) (u u' : Fin n → K) (j k l : Fin n) (hk : u k ≠ 0) :
    h (c • u) (c • u') = h u u' ∧
      ((c * u k).norm + (c * u l).norm ∈ NN ↔ (u k).norm + (u l).norm ∈ NN) ∧
      (Exceptional (mixValue (c • u) j k l) ↔ Exceptional (mixValue u j k l) ∨
        (u j = 0 ∧ Exceptional 0)) := by
  have hcn : c.norm ≠ 0 := norm_ne_zero.mpr hc
  refine ⟨reflect_smul hc u u', ?_, ?_⟩
  · rw [GaussRat.norm_mul, GaussRat.norm_mul, ← mul_add]
    constructor
    · intro h
      have := NN.div h (norm_mem_NN c)
      rwa [mul_div_cancel_left₀ _ hcn] at this
    · intro h; exact NN.mul (norm_mem_NN c) h
  · have hm : mixValue (c • u) j k l = c.norm ^ 2 * mixValue u j k l := by
      simp only [mixValue, Pi.smul_apply, smul_eq_mul, GaussRat.norm_mul]; ring
    rw [hm]
    by_cases hj : u j = 0
    · have : mixValue u j k l = 0 := by simp [mixValue, hj]
      simp [this, hj]
    have hpos : 0 < mixValue u j k l := mul_pos (norm_pos.mpr hj)
      (add_pos_of_pos_of_nonneg (norm_pos.mpr hk) (norm_nonneg _))
    rw [exceptional_mul_sq hpos hcn]
    simp [hj]

/-! ## Lemma 4.6 (halve) -/

section Halve

variable {S : Finset (Fin n)} {u : Fin n → K}

/-- `2 = (1 + i)(1 - i)`. -/
theorem gi_two_mul (X Y : ℤ) : gi (X + X) (Y + Y) = (1 + I) * ((1 - I) * gi X Y) := by
  ext <;> simp [gi, I] <;> ring

/-- The core of **halve**, after naming the wires by parity: `m_j, m_k` odd, `m_l` even. -/
theorem halve_named (hu : IsUnitVec u) {j k l : Fin n} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hjS : j ∈ S) (hkS : k ∈ S) {c : K} (oj : OddN (c * u j)) (ok : OddN (c * u k))
    (el : EvenN (c * u l)) (hf : (u j).norm + (u k).norm ∉ NN) :
    ∃ s : K, (s = 1 ∨ s = I) ∧ Step S u (halveMove u j k s) ∧ halveMove u j k s j ≠ 0 ∧
      halveMove u j k s k ≠ 0 ∧ EvenN (c * halveMove u j k s j) ∧
      EvenN (c * halveMove u j k s k) ∧ EvenN (c * halveMove u j k s l) ∧
      (halveMove u j k s j).norm + (halveMove u j k s k).norm = (u j).norm + (u k).norm ∧
      (∀ i, i ≠ j → i ≠ k → halveMove u j k s i = u i) := by
  obtain ⟨a, b, hcp, hop⟩ := oj
  obtain ⟨a', b', hcq, hoq⟩ := ok
  -- a phase `s ∈ {1, i}` on `k` lines up the odd coordinates
  obtain ⟨s, X, Y, hs, hXY, h4⟩ : ∃ s : K, ∃ X Y : ℤ, (s = 1 ∨ s = I) ∧
      c * (u j + s * u k) = gi X Y ∧ (4 : ℤ) ∣ X ^ 2 + Y ^ 2 := by
    rcases four_dvd_halve_choice hop hoq with h4 | h4
    · refine ⟨1, _, _, Or.inl rfl, ?_, h4⟩
      rw [mul_add, mul_left_comm, hcp, hcq]
      ext <;> simp [gi]
    · refine ⟨I, _, _, Or.inr rfl, ?_, h4⟩
      rw [mul_add, mul_left_comm, hcp, hcq]
      ext <;> simp [gi, I]; ring
  have hf' : ¬ IsRatSumTwoSq ((u j).norm + (u k).norm) := by rwa [← nn_iff_isRatSumTwoSq]
  obtain ⟨hw, hv⟩ := halve_terms_ne_zero hs hf'
  obtain ⟨⟨X', rfl⟩, ⟨Y', rfl⟩⟩ := even_of_four_dvd h4
  have e_j : halveMove u j k s j = (u j + s * u k) / (1 + I) := update_update_left hjk
  have e_k : halveMove u j k s k = (s * u k - u j) / (1 + I) := update_update_right
  have e_i : ∀ i, i ≠ j → i ≠ k → halveMove u j k s i = u i :=
    fun i hij hik => update_update_ne hij hik
  have hsum : ((u j + s * u k) / (1 + I)).norm + ((s * u k - u j) / (1 + I)).norm =
      (u j).norm + (u k).norm := by
    rw [norm_div, norm_div, norm_one_add_I, add_comm (u j)]
    have := norm_add_add_norm_sub (s * u k) (u j)
    rw [GaussRat.norm_mul, norm_s hs, one_mul] at this
    linarith
  have hI : (1 + I) ≠ 0 := one_add_I_ne_zero
  refine ⟨s, hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, e_i⟩
  · exact step_update hu hjk hjS hkS (by rw [← hsum])
  · rw [e_j]; exact div_ne_zero hw hI
  · rw [e_k]; exact div_ne_zero hv hI
  · -- `u'_j = (1 - i)(u_j + s u_k)/2`
    refine ⟨X' + Y', Y' - X', ?_, ⟨X' ^ 2 + Y' ^ 2, by ring⟩⟩
    rw [e_j, mul_div_assoc', hXY, gi_two_mul, mul_div_cancel_left₀ _ hI, one_sub_I_mul_gi]
  · have hcv : c * (s * u k - u j) = gi ((X' - a) + (X' - a)) ((Y' - b) + (Y' - b)) := by
      have : c * (s * u k - u j) = c * (u j + s * u k) - 2 * (c * u j) := by ring
      rw [this, hXY, hcp]
      ext <;> simp [gi] <;> ring
    refine ⟨(X' - a) + (Y' - b), (Y' - b) - (X' - a), ?_,
      ⟨(X' - a) ^ 2 + (Y' - b) ^ 2, by ring⟩⟩
    rw [e_k, mul_div_assoc', hcv, gi_two_mul, mul_div_cancel_left₀ _ hI, one_sub_I_mul_gi]
  · rw [e_i l hjl.symm hkl.symm]; exact el
  · rw [e_j, e_k, hsum]

/-- The integer norms `m_i = ‖c u_i‖²` of an integral form. -/
theorem exists_nat_norm {c z : K} (h : GInt (c * z)) :
    ∃ m : ℕ, IsSumTwoSq m ∧ (m : ℚ) = c.norm * z.norm ∧ (OddN (c * z) → Odd m) ∧
      (EvenN (c * z) → Even m) := by
  obtain ⟨A, B, e⟩ := h
  refine ⟨A.natAbs ^ 2 + B.natAbs ^ 2, ⟨_, _, rfl⟩, scaled_norm_cast e, ?_, ?_⟩
  · rintro ⟨a, b, e', ho⟩
    obtain ⟨rfl, rfl⟩ := gi_inj (e.symm.trans e')
    exact scaled_odd.mpr ho
  · rintro ⟨a, b, e', he⟩
    obtain ⟨rfl, rfl⟩ := gi_inj (e.symm.trans e')
    rw [← Nat.not_odd_iff_even, scaled_odd, Int.not_odd_iff_even]; exact he

/-- An exceptional mix value gives an exceptional integer `m_j(m_k + m_l)`. -/
theorem exceptionalNat_of_mix {c : K} (hc : c ≠ 0) {j k l : Fin n} (hj : u j ≠ 0)
    (hk : u k ≠ 0) {mj mk ml : ℕ} (ej : (mj : ℚ) = c.norm * (u j).norm)
    (ek : (mk : ℚ) = c.norm * (u k).norm) (el : (ml : ℚ) = c.norm * (u l).norm)
    (h : Exceptional (mixValue u j k l)) : ExceptionalNat (mj * (mk + ml)) := by
  have hcn : c.norm ≠ 0 := norm_ne_zero.mpr hc
  have hpos : 0 < mixValue u j k l := mul_pos (norm_pos.mpr hj)
    (add_pos_of_pos_of_nonneg (norm_pos.mpr hk) (norm_nonneg _))
  have h1 := (exceptional_mul_sq hpos hcn).mpr h
  have he : c.norm ^ 2 * mixValue u j k l = ((mj * (mk + ml) : ℕ) : ℚ) := by
    push_cast; rw [ej, ek, el]; simp only [mixValue]; ring
  rw [he, exceptional_iff_key (by rw [← he]; positivity), key_natCast] at h1
  exact h1

/-- **Lemma 4.6 (halve).**  Let `α, β, γ` be distinct wires on which `u` is in integral form
(scale `c`) and nonzero, and suppose neither **fold** nor **mix** can be used on them: each
`‖u_k‖² + ‖u_l‖² ∉ NN` and each mix value `‖u_j‖²(‖u_k‖² + ‖u_l‖²)` is exceptional.  Then for
some naming `{j, k, l} = {α, β, γ}` and `s ∈ {1, i}` there is a step
`u → u' = ((u_j + s u_k)/(1+i), (s u_k - u_j)/(1+i), u_l)` (rows `j, k, l`) with `u'_j, u'_k`
nonzero and all three scaled norms even. -/
theorem halve (hu : IsUnitVec u) {α β γ : Fin n} (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (hαS : α ∈ S) (hβS : β ∈ S) (hγS : γ ∈ S) (hα : u α ≠ 0) (hβ : u β ≠ 0) (hγ : u γ ≠ 0)
    {c : K} (hI : IntForm u α β γ c)
    (f₁ : (u α).norm + (u β).norm ∉ NN) (f₂ : (u α).norm + (u γ).norm ∉ NN)
    (f₃ : (u β).norm + (u γ).norm ∉ NN)
    (o₁ : Exceptional (mixValue u α β γ)) (o₂ : Exceptional (mixValue u β α γ))
    (o₃ : Exceptional (mixValue u γ α β)) :
    ∃ j k l s, ((j = α ∧ k = β ∧ l = γ) ∨ (j = α ∧ k = γ ∧ l = β) ∨ (j = β ∧ k = γ ∧ l = α)) ∧
      (s = 1 ∨ s = I) ∧ Step S u (halveMove u j k s) ∧ halveMove u j k s j ≠ 0 ∧
      halveMove u j k s k ≠ 0 ∧ EvenN (c * halveMove u j k s j) ∧
      EvenN (c * halveMove u j k s k) ∧ EvenN (c * halveMove u j k s l) ∧
      (halveMove u j k s j).norm + (halveMove u j k s k).norm = (u j).norm + (u k).norm ∧
      (∀ i, i ≠ j → i ≠ k → halveMove u j k s i = u i) := by
  -- 1. name the wires by parity (Lemma A.5)
  obtain ⟨m₁, s₁, e₁, od₁, ev₁⟩ := exists_nat_norm hI.gα
  obtain ⟨m₂, s₂, e₂, od₂, ev₂⟩ := exists_nat_norm hI.gβ
  obtain ⟨m₃, s₃, e₃, od₃, ev₃⟩ := exists_nat_norm hI.gγ
  have hcn := norm_pos.mpr hI.ne
  have pos : ∀ {m : ℕ} {z : K}, z ≠ 0 → (m : ℚ) = c.norm * z.norm → m ≠ 0 :=
    fun hz e h0 => (mul_pos hcn (norm_pos.mpr hz)).ne' (by rw [← e, h0]; simp)
  have hpar := parity s₁ s₂ s₃ (pos hα e₁) (pos hβ e₂) (pos hγ e₃)
    (by rcases hI.odd with h | h | h
        · exact Or.inl (od₁ h)
        · exact Or.inr (Or.inl (od₂ h))
        · exact Or.inr (Or.inr (od₃ h)))
    (exceptionalNat_of_mix hI.ne hα hβ e₁ e₂ e₃ o₁)
    (exceptionalNat_of_mix hI.ne hβ hα e₂ e₁ e₃ o₂)
    (exceptionalNat_of_mix hI.ne hγ hα e₃ e₁ e₂ o₃)
  have toOdd : ∀ {z : K} {m : ℕ}, GInt (c * z) → (m : ℚ) = c.norm * z.norm → Odd m →
      OddN (c * z) := by
    intro z m g e ho
    rcases g.odd_or_even with h | h
    · exact h
    · obtain ⟨m', -, e', -, ev⟩ := exists_nat_norm g
      have : m = m' := by exact_mod_cast e.trans e'.symm
      exact absurd (this ▸ ev h) (Nat.not_even_iff_odd.mpr ho)
  have toEven : ∀ {z : K} {m : ℕ}, GInt (c * z) → (m : ℚ) = c.norm * z.norm → Even m →
      EvenN (c * z) := by
    intro z m g e he
    rcases g.odd_or_even with h | h
    · obtain ⟨m', -, e', od, -⟩ := exists_nat_norm g
      have : m = m' := by exact_mod_cast e.trans e'.symm
      exact absurd (this ▸ od h) (Nat.not_odd_iff_even.mpr he)
    · exact h
  -- 2.–3. the step, in each naming
  rcases hpar with ⟨p₁, p₂, p₃⟩ | ⟨p₁, p₂, p₃⟩ | ⟨p₁, p₂, p₃⟩
  · obtain ⟨s, h⟩ := halve_named hu hαβ hαγ hβγ hαS hβS (toOdd hI.gα e₁ p₁)
      (toOdd hI.gβ e₂ p₂) (toEven hI.gγ e₃ p₃) f₁
    exact ⟨α, β, γ, s, Or.inl ⟨rfl, rfl, rfl⟩, h⟩
  · obtain ⟨s, h⟩ := halve_named hu hαγ hαβ hβγ.symm hαS hγS (toOdd hI.gα e₁ p₁)
      (toOdd hI.gγ e₃ p₃) (toEven hI.gβ e₂ p₂) f₂
    exact ⟨α, γ, β, s, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), h⟩
  · obtain ⟨s, h⟩ := halve_named hu hβγ hαβ.symm hαγ.symm hβS hγS (toOdd hI.gβ e₂ p₂)
      (toOdd hI.gγ e₃ p₃) (toEven hI.gα e₁ p₁) f₃
    exact ⟨β, γ, α, s, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), h⟩

end Halve

/-! ## Reduction and synthesis -/

section Reduce

variable {u v : Fin n → K}

/-- A **fold** applies on two of the wires `α, β, γ`. -/
def FoldOn (u : Fin n → K) (α β γ : Fin n) : Prop :=
  (u α).norm + (u β).norm ∈ NN ∨ (u α).norm + (u γ).norm ∈ NN ∨ (u β).norm + (u γ).norm ∈ NN

/-- Some mix value on `α, β, γ` is not exceptional. -/
def MixOn (u : Fin n → K) (α β γ : Fin n) : Prop :=
  ¬ Exceptional (mixValue u α β γ) ∨ ¬ Exceptional (mixValue u β α γ) ∨
    ¬ Exceptional (mixValue u γ α β)

/-- **Lemma 4.10 (halving ends).**  From integral form, a chain on `{α, β, γ}` reaches a `u` in
integral form, with the same support, for which a **fold** applies or some mix value is not
exceptional.  (Each **halve** keeps the support and `‖u_α‖² + ‖u_β‖² + ‖u_γ‖²`; dividing by
`1 - i` while all norms are even then halves the positive integer `Σ` at least once.) -/
theorem halving (hu : IsUnitVec u) {α β γ : Fin n} (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (hα : u α ≠ 0) (hβ : u β ≠ 0) (hγ : u γ ≠ 0) {c : K} (hI : IntForm u α β γ c) :
    ∃ u', Reach {α, β, γ} u u' ∧ supp u' = supp u ∧
      (FoldOn u' α β γ ∨ MixOn u' α β γ) := by
  suffices H : ∀ N : ℕ, ∀ u : Fin n → K, ∀ c : K, IsUnitVec u → u α ≠ 0 → u β ≠ 0 →
      u γ ≠ 0 → IntForm u α β γ c → Sig u α β γ c ≤ N →
      ∃ u', Reach {α, β, γ} u u' ∧ supp u' = supp u ∧ (FoldOn u' α β γ ∨ MixOn u' α β γ) by
    obtain ⟨N, hN⟩ := exists_nat_ge (Sig u α β γ c)
    exact H N u c hu hα hβ hγ hI hN
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro u c hu hα hβ hγ hI hN
  by_cases hstop : FoldOn u α β γ ∨ MixOn u α β γ
  · exact ⟨u, .refl, rfl, hstop⟩
  simp only [FoldOn, MixOn, not_or, not_not] at hstop
  obtain ⟨⟨f₁, f₂, f₃⟩, o₁, o₂, o₃⟩ := hstop
  obtain ⟨j, k, l, s, hname, -, hstep, hj', hk', ej, ek, el, hsum, hrest⟩ :=
    halve (S := {α, β, γ}) hu hαβ hαγ hβγ (by simp) (by simp) (by simp) hα hβ hγ hI
      f₁ f₂ f₃ o₁ o₂ o₃
  set u₁ := halveMove u j k s
  -- the new vector, on `α, β, γ`
  have key : u₁ α ≠ 0 ∧ u₁ β ≠ 0 ∧ u₁ γ ≠ 0 ∧ EvenN (c * u₁ α) ∧ EvenN (c * u₁ β) ∧
      EvenN (c * u₁ γ) ∧ (u₁ α).norm + (u₁ β).norm + (u₁ γ).norm =
        (u α).norm + (u β).norm + (u γ).norm := by
    rcases hname with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hl := hrest l hαγ.symm hβγ.symm
      exact ⟨hj', hk', by rw [hl]; exact hγ, ej, ek, el, by rw [hl]; linarith⟩
    · have hl := hrest l hαβ.symm hβγ
      exact ⟨hj', by rw [hl]; exact hβ, hk', ej, el, ek, by rw [hl]; linarith⟩
    · have hl := hrest l hαβ hαγ
      exact ⟨by rw [hl]; exact hα, hj', hk', el, ej, ek, by rw [hl]; linarith⟩
  obtain ⟨h₁α, h₁β, h₁γ, eα, eβ, eγ, hsum₁⟩ := key
  have hsupp : supp u₁ = supp u := by
    ext i
    rw [mem_supp, mem_supp]
    by_cases hij : i = j
    · subst hij
      rcases hname with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
      · exact ⟨fun _ => hα, fun _ => h₁α⟩
      · exact ⟨fun _ => hα, fun _ => h₁α⟩
      · exact ⟨fun _ => hβ, fun _ => h₁β⟩
    by_cases hik : i = k
    · subst hik
      rcases hname with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
      · exact ⟨fun _ => hβ, fun _ => h₁β⟩
      · exact ⟨fun _ => hγ, fun _ => h₁γ⟩
      · exact ⟨fun _ => hγ, fun _ => h₁γ⟩
    rw [hrest i hij hik]
  -- divide by `1 - i` (at least once) while all norms are even
  set c₁ := c / (1 - I)
  have hc₁ : c₁ ≠ 0 := div_ne_zero hI.ne one_sub_I_ne_zero
  have mul₁ : ∀ z : K, c₁ * z = c * z / (1 - I) := fun z => by simp only [c₁]; ring
  obtain ⟨m, hm⟩ := div_while_even h₁α h₁β h₁γ hc₁ (mul₁ _ ▸ eα.div) (mul₁ _ ▸ eβ.div)
    (mul₁ _ ▸ eγ.div)
  set c₂ := c₁ / (1 - I) ^ m
  have hsig : Sig u₁ α β γ c₂ ≤ Sig u α β γ c / 2 := by
    have e : Sig u₁ α β γ c₂ = Sig u α β γ c / 2 / 2 ^ m := by
      rw [sig_eq, sig_eq, hsum₁]
      simp only [c₂, c₁, norm_div, norm_pow, norm_one_sub_I]; ring
    rw [e]
    have h0 : 0 ≤ Sig u α β γ c / 2 := by have := hI.three_le_sig hα hβ hγ; linarith
    exact div_le_self h0 (one_le_pow₀ (by norm_num))
  have h3 := hI.three_le_sig hα hβ hγ
  have hN1 : 1 ≤ N := by
    have : (1 : ℚ) ≤ N := by linarith
    exact_mod_cast this
  obtain ⟨u', hr, hs', hfin⟩ := IH (N - 1) (by omega) u₁ c₂ hstep.2.1 h₁α h₁β h₁γ hm (by
    rw [Nat.cast_sub hN1]; push_cast; linarith)
  exact ⟨u', .head hstep hr, hs'.trans hsupp, hfin⟩

/-- **Lemma 4.11 (clearing a wire).**  For a unit `v` and distinct `α, β, γ ∈ supp v` a chain on
`{α, β, γ}` sends one of these wires to `0`. -/
theorem clear (hv : IsUnitVec v) {α β γ : Fin n} (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (hα : α ∈ supp v) (hβ : β ∈ supp v) (hγ : γ ∈ supp v) :
    ∃ w, IsUnitVec w ∧ Reach {α, β, γ} v w ∧ supp w ⊆ supp v ∧ (supp w).card < (supp v).card := by
  obtain ⟨c, hI⟩ := integral (mem_supp.mp hα) (mem_supp.mp hβ) (mem_supp.mp hγ)
  obtain ⟨u, hr, hs, hfin⟩ :=
    halving hv hαβ hαγ hβγ (mem_supp.mp hα) (mem_supp.mp hβ) (mem_supp.mp hγ) hI
  have hu : IsUnitVec u := by
    rcases Relation.ReflTransGen.cases_tail hr with h | ⟨_, _, h⟩
    · rw [h]; exact hv
    · exact h.2.1
  rw [← hs] at hα hβ hγ
  -- one more step (fold) or two (mix) clear a wire
  have finish : ∀ w, Reach {α, β, γ} u w → supp w ⊆ supp u → (∃ q ∈ supp u, w q = 0) →
      IsUnitVec w → ∃ w, IsUnitVec w ∧ Reach {α, β, γ} v w ∧ supp w ⊆ supp v ∧
        (supp w).card < (supp v).card := by
    rintro w hw hsw ⟨q, hq, hq0⟩ hwu
    refine ⟨w, hwu, hr.trans hw, hs ▸ hsw, ?_⟩
    rw [← hs]; exact card_supp_lt_of_zero hsw hq hq0
  have hfold : ∀ {k l : Fin n}, k ≠ l → k ∈ ({α, β, γ} : Finset _) → l ∈ ({α, β, γ} : Finset _) →
      k ∈ supp u → l ∈ supp u → (u k).norm + (u l).norm ∈ NN →
      ∃ w, IsUnitVec w ∧ Reach {α, β, γ} v w ∧ supp w ⊆ supp v ∧
        (supp w).card < (supp v).card := by
    intro k l hkl hkS hlS hk hl ⟨lam, hlam⟩
    have st := fold hu hkl hlam.symm
    refine finish _ (.single (st.mono (by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption))) (supp_update_subset subset_rfl hk hl)
      ⟨l, hl, update_update_right⟩ st.2.1
  have hmix : ∀ {j k l : Fin n}, j ≠ k → j ≠ l → k ≠ l → j ∈ ({α, β, γ} : Finset _) →
      k ∈ ({α, β, γ} : Finset _) → l ∈ ({α, β, γ} : Finset _) → j ∈ supp u → k ∈ supp u →
      l ∈ supp u → ¬ Exceptional (mixValue u j k l) →
      ∃ w, IsUnitVec w ∧ Reach {α, β, γ} v w ∧ supp w ⊆ supp v ∧
        (supp w).card < (supp v).card := by
    intro j k l hjk hjl hkl hjS hkS hlS hj hk hl hne
    have hpos : 0 < mixValue u j k l := mul_pos (norm_pos.mpr (mem_supp.mp hj))
      (add_pos (norm_pos.mpr (mem_supp.mp hk)) (norm_pos.mpr (mem_supp.mp hl)))
    obtain ⟨X, Y, Z, hXYZ⟩ := threesq hpos hne
    obtain ⟨st₁, st₂⟩ := mix hu hjk hjl hkl (mem_supp.mp hj) hXYZ
    have sub : ∀ {a b : Fin n}, a ∈ ({α, β, γ} : Finset _) → b ∈ ({α, β, γ} : Finset _) →
        ({a, b} : Finset (Fin n)) ⊆ {α, β, γ} := by
      intro a b ha hb i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
    refine finish _ (.tail (.single (st₁.mono (sub hlS hkS))) (st₂.mono (sub hjS hkS)))
      (supp_update_subset (supp_update_subset subset_rfl hl hk) hj hk) ⟨k, hk, update_update_right⟩ st₂.2.1
  rcases hfin with (h | h | h) | (h | h | h)
  · exact hfold hαβ (by simp) (by simp) hα hβ h
  · exact hfold hαγ (by simp) (by simp) hα hγ h
  · exact hfold hβγ (by simp) (by simp) hβ hγ h
  · exact hmix hαβ hαγ hβγ (by simp) (by simp) (by simp) hα hβ hγ h
  · exact hmix hαβ.symm hβγ hαγ (by simp) (by simp) (by simp) hβ hα hγ h
  · exact hmix hαγ.symm hβγ.symm hαβ (by simp) (by simp) (by simp) hγ hα hβ h

/-- **Lemma 4.7 (small support).**  If the unit `v` has support of size `1` or `2`, a chain of
at most two steps (a **fold**, then a step) sends it to `e_j`. -/
theorem small (hv : IsUnitVec v) (j : Fin n) (h2 : (supp v).card ≤ 2) :
    Reach (supp v ∪ {j}) v (e j) := by
  have hjS : j ∈ supp v ∪ {j} := Finset.mem_union_right _ (Finset.mem_singleton_self j)
  have one : ∀ w : Fin n → K, IsUnitVec w → ∀ i, supp w ⊆ {i} → i ∈ supp v ∪ {j} →
      Reach (supp v ∪ {j}) w (e j) := by
    intro w hw i hi hiS
    refine .single (.of_agree (p := i) hw (isUnitVec_single j) (fun l hli hlj => ?_) hiS hjS)
    have : l ∉ supp w := fun h => hli (by simpa using hi h)
    rw [not_mem_supp.mp this]; simp [Pi.single_apply, hlj]
  rcases Nat.lt_or_ge (supp v).card 2 with h1 | h2'
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (le_antisymm (by omega)
      (Finset.card_pos.mpr (supp_nonempty_of_isUnitVec hv)))
    exact one v hv i hi.le (Finset.mem_union_left _ (by rw [hi]; simp))
  · obtain ⟨k, l, hkl, hs⟩ := Finset.card_eq_two.mp (le_antisymm h2 h2')
    have hsum : (v k).norm + (v l).norm = (1 : K).norm := by
      rw [GaussRat.norm_one, ← hv, nrmSq_eq_sum_supp, hs, Finset.sum_pair hkl]
    have st := fold hv hkl hsum
    have hk : k ∈ supp v := by rw [hs]; simp
    have hl : l ∈ supp v := by rw [hs]; simp
    refine .head (st.mono ?_) (one _ st.2.1 k ?_ (Finset.mem_union_left _ hk))
    · rw [← hs]; exact Finset.subset_union_left
    · intro i hi
      have hi' := supp_update_subset (a := 1) (b := 0) subset_rfl hk hl (u := v)
      rw [hs] at hi'
      rcases Finset.mem_insert.mp (hi' hi) with rfl | hi''
      · simp
      · rw [Finset.mem_singleton.mp hi'', mem_supp, update_update_right] at hi
        exact absurd rfl hi

/-- **Lemma 4.12 (reduce).**  For a unit `v` and a wire `j` there is a chain `R` on
`supp v ∪ {j}` with `⟦R⟧ v = e_j`.  Induction on `|supp v|`: support of size `≤ 2` is
Lemma 4.7; otherwise Lemma 4.11 clears a wire and **reduce** on the smaller support finishes. -/
theorem reduce (j : Fin n) : ∀ v : Fin n → K, IsUnitVec v → Reach (supp v ∪ {j}) v (e j) := by
  suffices H : ∀ k, ∀ v : Fin n → K, (supp v).card = k → IsUnitVec v →
      Reach (supp v ∪ {j}) v (e j) from fun v => H _ v rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro v hk hv
  rcases Nat.lt_or_ge (supp v).card 3 with h3 | h3
  · exact small hv j (by omega)
  obtain ⟨α, β, γ, hα, hβ, hγ, hαβ, hαγ, hβγ⟩ := Finset.two_lt_card_iff.mp h3
  obtain ⟨w, hw, hr, hs, hc⟩ := clear hv hαβ hαγ hβγ hα hβ hγ
  have hsub : ({α, β, γ} : Finset (Fin n)) ⊆ supp v ∪ {j} := by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> exact Finset.mem_union_left _ ‹_›
  exact (hr.mono hsub).trans ((IH _ (hk ▸ hc) w rfl hw).mono
    (Finset.union_subset_union hs subset_rfl))

/-- **reduce**, as a circuit. -/
theorem reduce_circuit (j : Fin n) {v : Fin n → K} (hv : IsUnitVec v) :
    ∃ R : Circuit n, R.On (supp v ∪ {j}) ∧ ⟦R⟧ *ᵥ v = e j :=
  chain_circuit (reduce j v hv)

end Reduce

/-! ## Theorem 1.7 (Theorem A) and strip -/

/-- A product of circuit matrices is a circuit matrix. -/
theorem exists_circuit_of_list {T : Finset (Fin n)} (l : List (Mat n))
    (hl : ∀ G ∈ l, ∃ X : Circuit n, X.On T ∧ ⟦X⟧ = G) :
    ∃ X : Circuit n, X.On T ∧ ⟦X⟧ = l.prod := by
  induction l with
  | nil => exact ⟨[], Circuit.On.nil, rfl⟩
  | cons G l ih =>
    obtain ⟨X, hX, rfl⟩ := hl G (List.mem_cons_self ..)
    obtain ⟨Y, hY, hYm⟩ := ih fun G hG => hl G (List.mem_cons_of_mem _ hG)
    exact ⟨Y ++ X, hY.append hX, by rw [Circuit.mat_append, hYm, List.prod_cons]⟩

/-- **Theorem 1.7 (Theorem A, synthesis).**  A unitary `g ∈ Uₙ(K)` supported on `T` is the matrix
`⟦X⟧` of a circuit `X` on `T`.

Proof (the paper's rounds): let `P = {i : g e_i = e_i}`.  For `j ∉ P`, `v = g e_j` vanishes on `P`
(mirror), so **reduce** gives a chain `R` on `T ∖ P` with `⟦R⟧ v = e_j`; `g` followed by `R`
fixes `e_j` and `P`.  `P` grows each round, and the inverses of the `R`s give `g`. -/
theorem synthesis {T : Finset (Fin n)} {g : Mat n} (hg : g ∈ unitaryGroup (Fin n) K)
    (hT : SupportedOn g T) : ∃ X : Circuit n, X.On T ∧ ⟦X⟧ = g := by
  have step : ∀ P : Finset (Fin n), Tᶜ ⊆ P → ∀ C ∈ unitaryGroup (Fin n) K,
      (∀ i ∈ P, C *ᵥ e i = e i) → ∀ j ∉ P, ∃ l : List (Mat n),
        (∀ G ∈ l, ∃ X : Circuit n, X.On T ∧ ⟦X⟧ = G) ∧
        ∀ i ∈ insert j P, (l.prod * C) *ᵥ e i = e i := by
    intro P hP C hC hfix j hj
    set v := C *ᵥ e j
    have hvP : ∀ i ∈ P, v i = 0 := fun i hi =>
      unitary_mulVec_single_apply hC (fun h => hj (h ▸ hi)) (hfix i hi)
    have hsub : supp v ∪ {j} ⊆ T := by
      intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · by_contra hiT
        exact mem_supp.mp hi (hvP i (hP (Finset.mem_compl.mpr hiT)))
      · rw [Finset.mem_singleton.mp hi]
        by_contra hjT
        exact hj (hP (Finset.mem_compl.mpr hjT))
    obtain ⟨R, hR, hRv⟩ := reduce_circuit j (isUnitVec_unitary hC (isUnitVec_single j))
    have hS := hR.supportedOn
    refine ⟨[⟦R⟧], fun G hG => ⟨R, hR.mono hsub, (List.mem_singleton.mp hG).symm⟩, fun i hi => ?_⟩
    rw [List.prod_singleton, ← mulVec_mulVec]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hRv
    · rw [hfix i hi]
      refine hS.mulVec_single ?_ 1
      rw [Finset.mem_union, not_or, not_mem_supp, Finset.mem_singleton]
      exact ⟨hvP i hi, fun h => hj (h ▸ hi)⟩
  obtain ⟨l, hl, rfl⟩ := exists_word_of_step
    (Q := fun G => ∃ X : Circuit n, X.On T ∧ ⟦X⟧ = G)
    (fun G ⟨X, _, hX⟩ => hX ▸ Circuit.mat_mem X)
    (fun G ⟨X, hXT, hX⟩ => ⟨X.inv, hXT.inv, by rw [Circuit.mat_inv, hX]⟩)
    (P₀ := Tᶜ) step hg fun i hi => hT.mulVec_single (Finset.mem_compl.mp hi) 1
  exact exists_circuit_of_list l hl

/-- **Lemma 4.13 (strip).**  If a circuit `w` on `T` fixes `e_t`, then `⟦w⟧ = ⟦w'⟧` for a circuit
`w'` on `T ∖ t`.  (Column `t` is `e_t`; mirror for row `t`; then Theorem A.) -/
theorem strip {T : Finset (Fin n)} {w : Circuit n} (hw : w.On T) {t : Fin n}
    (ht : ⟦w⟧ *ᵥ e t = e t) : ∃ w' : Circuit n, w'.On (T.erase t) ∧ ⟦w'⟧ = ⟦w⟧ :=
  synthesis (Circuit.mat_mem w) (hw.supportedOn.erase_of_fixes (Circuit.mat_mem w) ht)

end Paper
