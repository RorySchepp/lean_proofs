import LeanProofs.Bounded.ShortW
import LeanProofs.Bounded.StepWords
import LeanProofs.Bounded.Steer3

/-!
# Integralizing rounds have level one

The moves of one integralizing round (`round`) act on disjoint pairs of coordinates, so their
product has level `1`, not one per move (`round_w`).  So `ℓ` rounds have level `ℓ`
(`rounds_w`).  The integral part of the steering is at most five gates of level `5`: the integral Mix
can put its zero off wire `3`, and otherwise the fourth gate, when needed, is the integral swap
of wires `2, 3` (`steer4_w`).  So a column of level `ℓ` is steered
to `e₃` by a word of level `ℓ + 5` (`steer_level_w`), and the second column of the result has
level `2 ℓ + 5` instead of `3 ℓ + 6`:

* `short_level_w4`: a unitary on four wires with `πˡ g` integral has a word of weight at most
  `4 ℓ + 12`: the second column, of level `2 ℓ + 5`, needs only `2 ℓ + 2` rounds before the
  three-wire steering, which works at level `3` (`Steer3.lean`).
-/

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix

variable {n : ℕ}

theorem mul_apply_of_disjoint {A B : Mat n} {U V : Finset (Fin n)} (hA : SupportedOn A U)
    (hB : SupportedOn B V) (hUV : Disjoint U V) (i j : Fin n) :
    (A * B) i j = if i ∈ U then A i j else B i j := by
  classical
  rw [Matrix.mul_apply]
  split_ifs with hi
  · have h : ∀ k, A i k * B k j = A i k * (1 : Mat n) k j := by
      intro k
      by_cases hk : k ∈ U
      · rw [hB k j (Or.inl (Finset.disjoint_left.mp hUV hk))]
      · rw [hA i k (Or.inr hk), Matrix.one_apply_ne (by rintro rfl; exact hk hi)]; simp
    simp_rw [h]
    rw [← Matrix.mul_apply, Matrix.mul_one]
  · have h : ∀ k, A i k = (1 : Mat n) i k := fun k => hA i k (Or.inl hi)
    simp_rw [h]
    rw [← Matrix.mul_apply, Matrix.one_mul]

theorem levLe_mul_of_disjoint {m : ℕ} {A B : Mat n} {U V : Finset (Fin n)} (hA : SupportedOn A U)
    (hB : SupportedOn B V) (hUV : Disjoint U V) (la : LevLe m A) (lb : LevLe m B) :
    LevLe m (A * B) := fun i j => by
  rw [mul_apply_of_disjoint hA hB hUV]
  split_ifs
  · exact la i j
  · exact lb i j

theorem supportedOn_one' (U : Finset (Fin n)) : SupportedOn (1 : Mat n) U := fun _ _ _ => rfl

/-- **One integralizing round, as a word of level `1`.** -/
theorem round_w {S : Finset (Fin n)} {ℓ : ℕ} {x : Fin n → GaussRat} (hx : IsUnitVec x)
    (hS : supp x ⊆ S) (hint : ∀ i, IsInt (piG ^ (ℓ + 1) * x i)) :
    ∃ x' : Fin n → GaussRat, ∃ l : List (Mat n), l.length ≤ S.card / 2 ∧
      (∀ G ∈ l, TwoLevelUnitary G ∧ SupportedOn G S ∧ IsGt G) ∧ LevLe 1 l.prod ∧
      l.prod *ᵥ x = x' ∧ supp x' ⊆ S ∧ ∀ i, IsInt (piG ^ ℓ * x' i) := by
  classical
  have key : ∀ m (x : Fin n → GaussRat), IsUnitVec x → supp x ⊆ S →
      (∀ i, IsInt (piG ^ (ℓ + 1) * x i)) → (unitsOf ℓ x).card = m →
      ∃ x' : Fin n → GaussRat, ∃ l : List (Mat n), l.length ≤ m / 2 ∧
        (∀ G ∈ l, TwoLevelUnitary G ∧ SupportedOn G S ∧ IsGt G) ∧
        SupportedOn l.prod (unitsOf ℓ x) ∧ LevLe 1 l.prod ∧
        l.prod *ᵥ x = x' ∧ supp x' ⊆ S ∧ ∀ i, IsInt (piG ^ ℓ * x' i) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hx hS hint hm
      by_cases h0 : (unitsOf ℓ x).card = 0
      · refine ⟨x, [], by simp, by simp, by simpa using supportedOn_one' _,
          by simpa using levLe_one.mono (Nat.zero_le 1), by simp, hS, fun i => ?_⟩
        have hi : i ∉ unitsOf ℓ x := by rw [Finset.card_eq_zero] at h0; simp [h0]
        simp only [unitsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hr : red (piG ^ (ℓ + 1) * x i) = 0 := by
          generalize red (piG ^ (ℓ + 1) * x i) = r at hi
          revert r; decide
        have := (isInt_mul_piInv_iff (hint i)).mpr hr
        have e : piG ^ (ℓ + 1) * x i * piInv = piG ^ ℓ * x i := by
          rw [pow_succ]
          calc piG ^ ℓ * piG * x i * piInv = piG ^ ℓ * x i * (piG * piInv) := by ring
            _ = piG ^ ℓ * x i := by rw [piG_mul_piInv, mul_one]
        rwa [e] at this
      have hev := even_card_unitsOf hx hint
      have h2 : 2 ≤ (unitsOf ℓ x).card := by
        obtain ⟨r, hr⟩ := hev; omega
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (unitsOf ℓ x).card)
      have hpS : p ∈ S := by
        by_contra h
        have : x p = 0 := by
          by_contra h'; exact h (hS (mem_supp.mpr h'))
        simp [unitsOf, this] at hp
      have hqS : q ∈ S := by
        by_contra h
        have : x q = 0 := by
          by_contra h'; exact h (hS (mem_supp.mpr h'))
        simp [unitsOf, this] at hq
      obtain ⟨x₁, hs, hagree, hint₁, hu₁⟩ := hadamard_move hx hint hpq hp hq hpS hqS
      have hc₁ : (unitsOf ℓ x₁).card = m - 2 := by
        rw [hu₁, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩),
          Finset.card_erase_of_mem hp]
        omega
      have hS₁ : supp x₁ ⊆ S := by
        intro k hk
        by_cases hkp : k = p
        · exact hkp ▸ hpS
        by_cases hkq : k = q
        · exact hkq ▸ hqS
        rw [mem_supp, hagree k hkp hkq] at hk
        exact hS (mem_supp.mpr hk)
      have hsub : unitsOf ℓ x₁ ⊆ unitsOf ℓ x := by
        rw [hu₁]; exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      obtain ⟨x', l₁, hl, hG, hsupp, hlev, hw, hS', hi'⟩ :=
        ih (m - 2) (by omega) x₁ hs.2.1 hS₁ hint₁ hc₁
      by_cases he : x = x₁
      · subst he
        exact ⟨x', l₁, by omega, hG, hsupp.mono hsub, hlev, hw, hS', hi'⟩
      obtain ⟨-, hy, hc, hSd⟩ := hs
      have hi := inner_self_eq_of_unit hx hy
      have hdiff : diffSet x x₁ ⊆ unitsOf ℓ x := by
        intro k hk
        simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        by_cases hkp : k = p
        · exact hkp ▸ hp
        by_cases hkq : k = q
        · exact hkq ▸ hq
        exact absurd (hagree k hkp hkq).symm hk
      have hdisj : Disjoint (unitsOf ℓ x₁) (diffSet x x₁) := by
        rw [Finset.disjoint_left]
        intro k hk hk'
        simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk'
        rw [hu₁] at hk
        simp only [Finset.mem_erase] at hk
        exact hk' (hagree k hk.2.1 hk.1).symm
      have hgT : TwoLevelUnitary (gate x x₁) :=
        ⟨gate_mem_unitaryGroup he hi, (gate_isLevel x x₁).mono hc⟩
      refine ⟨x', l₁ ++ [gate x x₁], by simp; omega, fun G hG' => ?_, ?_, ?_, ?_, hS', hi'⟩
      · rcases List.mem_append.mp hG' with hG' | hG'
        · exact hG G hG'
        · rw [List.mem_singleton.mp hG']
          exact ⟨hgT, (gate_supportedOn x x₁).mono hSd, isGt_gate he hi hc⟩
      · rw [List.prod_append, List.prod_singleton]
        exact (hsupp.mono hsub).mul ((gate_supportedOn x x₁).mono hdiff)
      · rw [List.prod_append, List.prod_singleton]
        exact levLe_mul_of_disjoint hsupp (gate_supportedOn x x₁) hdisj hlev (twoLevel_levLe hgT)
      · rw [List.prod_append, List.prod_singleton, ← mulVec_mulVec, gate_mulVec he hi, hw]
  obtain ⟨x', l, hl, hG, -, hlev, hw, hS', hi'⟩ := key _ x hx hS hint rfl
  have hle : (unitsOf ℓ x).card ≤ S.card := by
    refine Finset.card_le_card fun i hi => ?_
    by_contra h
    have : x i = 0 := by
      by_contra h'; exact h (hS (mem_supp.mpr h'))
    simp [unitsOf, this] at hi
  exact ⟨x', l, hl.trans (Nat.div_le_div_right hle), hG, hlev, hw, hS', hi'⟩

/-- **Integralizing, as a word of level `ℓ`.** -/
theorem rounds_w {S : Finset (Fin n)} : ∀ (ℓ : ℕ) {x : Fin n → GaussRat}, IsUnitVec x →
    supp x ⊆ S → (∀ i, IsInt (piG ^ ℓ * x i)) →
    ∃ x' : Fin n → GaussRat, ∃ l : List (Mat n), l.length ≤ ℓ * (S.card / 2) ∧
      (∀ G ∈ l, TwoLevelUnitary G ∧ SupportedOn G S ∧ IsGt G) ∧ LevLe ℓ l.prod ∧
      l.prod *ᵥ x = x' ∧ supp x' ⊆ S ∧ ∀ i, IsInt (x' i)
  | 0, x, _, hS, hint => ⟨x, [], by simp, by simp, by simpa using levLe_one, by simp, hS,
      fun i => by simpa using hint i⟩
  | ℓ + 1, x, hx, hS, hint => by
    obtain ⟨x₁, l₁, h1, h2, h3, h4, hS₁, hint₁⟩ := round_w hx hS hint
    have hu : IsUnitVec x₁ := by
      rw [← h4]
      exact isUnitVec_unitary (OnW.prod_mem fun G hG => ⟨(h2 G hG).1, (h2 G hG).2.1⟩) hx
    obtain ⟨x', l', h1', h2', h3', h4', hS', hint'⟩ := rounds_w ℓ hu hS₁ hint₁
    refine ⟨x', l' ++ l₁, ?_, fun G hG => ?_, ?_, ?_, hS', hint'⟩
    · simp only [List.length_append, Nat.succ_mul]; omega
    · rcases List.mem_append.mp hG with hG | hG
      · exact h2' G hG
      · exact h2 G hG
    · rw [List.prod_append]; exact h3'.mul h3
    · rw [List.prod_append, ← mulVec_mulVec, h4, h4']

/-- The swap of wires `2, 3`: a reflection, so a single gate, and integral. -/
def swap23 : Mat 4 :=
  !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩]

theorem isGt_swap23 : IsGt swap23 := by
  refine ⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩], ⟨-1, 0⟩, by ext <;> simp,
    card_supp_le_two 2 3 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩] : Fin 4 → GaussRat)
      ![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩] = ⟨2, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four]; norm_num
  have hc : (⟨-1, 0⟩ - 1 : GaussRat) / ⟨2, 0⟩ = ⟨-1, 0⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp; norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [swap23]

theorem levLe_swap23 : LevLe 0 swap23 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [swap23, IsInt, IsIntQ]

theorem swap23_mulVec : swap23 *ᵥ GaussRat.e 2 = GaussRat.e 3 := by
  ext i <;> fin_cases i <;> simp [swap23, GaussRat.e, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- An integral unit vector with a zero coordinate is steered to `e₃` by at most four gates whose
product has level at most `3` (the fourth gate, if any, is the integral swap of wires `2, 3`). -/
theorem steer_zero_w {x : Fin 4 → GaussRat} (hx : IsUnitVec x) (hint : ∀ i, IsInt (x i))
    {b : Fin 4} (hb : x b = 0) :
    ∃ l : List (Mat 4), l.length ≤ 4 ∧
      (∀ G ∈ l, TwoLevelUnitary G ∧ SupportedOn G Finset.univ ∧ IsGt G) ∧
      LevLe 3 l.prod ∧ l.prod *ᵥ x = GaussRat.e 3 ∧ (b ≠ 3 → l.length ≤ 3) := by
  obtain ⟨l, hl, hG, hw⟩ := ((steer_three hx hint hb).mono_set (Finset.subset_univ _)).wordG
  have hlev : LevLe 3 l.prod :=
    (levLe_list_prod fun G hG' => twoLevel_levLe (hG G hG').1).mono hl
  by_cases hb3 : b = 3
  · subst hb3
    refine ⟨swap23 :: l, by simp; omega, fun G hG' => ?_, ?_, ?_, fun h => absurd rfl h⟩
    · rcases List.mem_cons.mp hG' with rfl | hG'
      · exact ⟨isGt_twoLevel isGt_swap23, supportedOn_univ _, isGt_swap23⟩
      · exact hG G hG'
    · rw [List.prod_cons]; simpa using levLe_swap23.mul hlev
    · rw [List.prod_cons, ← mulVec_mulVec, hw]
      exact swap23_mulVec
  · rw [succAbove_two hb3] at hw
    exact ⟨l, by omega, hG, hlev, hw, fun _ => hl⟩

/-- **Steering on four wires, with levels.**  An integral unit vector is steered to `e₃` by at
most five gates whose product has level at most `5`: the integral Mix puts its zero off wire `3`,
so no swap is needed after it. -/
theorem steer4_w {x : Fin 4 → GaussRat} (hx : IsUnitVec x) (hint : ∀ i, IsInt (x i)) :
    ∃ l : List (Mat 4), l.length ≤ 5 ∧
      (∀ G ∈ l, TwoLevelUnitary G ∧ SupportedOn G Finset.univ ∧ IsGt G) ∧
      LevLe 5 l.prod ∧ l.prod *ᵥ x = GaussRat.e 3 := by
  by_cases hz : ∃ b, x b = 0
  · obtain ⟨b, hb⟩ := hz
    obtain ⟨l, hl, hG, hlev, hw, -⟩ := steer_zero_w hx hint hb
    exact ⟨l, by omega, hG, hlev.mono (by omega), hw⟩
  push Not at hz
  obtain ⟨b, x', h₁, hb, hb3, hint'⟩ := integral_mix hx hint hz
  obtain ⟨l₁, hl₁, hG₁, hw₁⟩ := h₁.wordG
  obtain ⟨l₂, -, hG₂, hlev₂, hw₂, hl₂⟩ := steer_zero_w (h₁.unit hx) hint' hb
  have hl₂' := hl₂ hb3
  refine ⟨l₂ ++ l₁, by simp; omega, fun G hG => ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hG with hG | hG
    · exact hG₂ G hG
    · exact hG₁ G hG
  · rw [List.prod_append]
    exact (hlev₂.mul ((levLe_list_prod fun G hG => twoLevel_levLe (hG₁ G hG).1).mono hl₁)).mono
      (by omega)
  · rw [List.prod_append, ← mulVec_mulVec, hw₁, hw₂]

/-- A column of level `ℓ` is steered to `e₃` by at most `2 ℓ + 5` gates whose product has level
at most `ℓ + 5`. -/
theorem steer_level_w (ℓ : ℕ) {x : Fin 4 → GaussRat} (hx : IsUnitVec x)
    (hint : ∀ i, IsInt (piG ^ ℓ * x i)) :
    ∃ l : List (Mat 4), l.length ≤ 2 * ℓ + 5 ∧
      (∀ G ∈ l, TwoLevelUnitary G ∧ SupportedOn G Finset.univ ∧ IsGt G) ∧
      LevLe (ℓ + 5) l.prod ∧ l.prod *ᵥ x = GaussRat.e 3 := by
  obtain ⟨x', l₁, h1, h2, h3, h4, -, hint'⟩ :=
    rounds_w (S := Finset.univ) ℓ hx (Finset.subset_univ _) hint
  have hu : IsUnitVec x' := by
    rw [← h4]
    exact isUnitVec_unitary (OnW.prod_mem fun G hG => ⟨(h2 G hG).1, (h2 G hG).2.1⟩) hx
  obtain ⟨l₂, hl₂, hG₂, hlev₂, hw₂⟩ := steer4_w hu hint'
  refine ⟨l₂ ++ l₁, ?_, fun G hG => ?_, ?_, ?_⟩
  · simp only [Finset.card_univ, Fintype.card_fin] at h1
    simp only [List.length_append]; omega
  · rcases List.mem_append.mp hG with hG | hG
    · exact hG₂ G hG
    · exact h2 G hG
  · rw [List.prod_append]
    exact (hlev₂.mul h3).mono (by omega)
  · rw [List.prod_append, ← mulVec_mulVec, h4, hw₂]

/-- **Short words, in gates, with level-one rounds.**  A unitary on four wires with `πˡ g`
integral is a product of two-level unitaries of total weight at most `4 ℓ + 12`. -/
theorem short_level_w4 (ℓ : ℕ) {g : Mat 4} (hU : g ∈ unitaryGroup (Fin 4) GaussRat)
    (hg : LevLe ℓ g) :
    ∃ l : List (Mat 4), wlen l ≤ 4 * ℓ + 12 ∧ (∀ G ∈ l, TwoLevelUnitary G) ∧ l.prod = g := by
  -- column `3`
  have hx : IsUnitVec (g *ᵥ GaussRat.e 3) := isUnitVec_unitary hU (isUnitVec_single 3)
  obtain ⟨W₁, hl₁, hW₁, hlevW₁, hW₁x⟩ := steer_level_w ℓ hx fun i => by
    rw [TwoLevel.Bridge.mulVec_e_apply]; simpa using hg i 3
  have hW₁' : OnW Finset.univ W₁ := fun G hG => ⟨(hW₁ G hG).1, (hW₁ G hG).2.1⟩
  have hW₁U : W₁.prod ∈ unitaryGroup (Fin 4) GaussRat := OnW.prod_mem hW₁'
  set g₁ := W₁.prod * g
  have hg₁U : g₁ ∈ unitaryGroup (Fin 4) GaussRat := Submonoid.mul_mem _ hW₁U hU
  have hfix₁ : g₁ *ᵥ GaussRat.e 3 = GaussRat.e 3 := by rw [← mulVec_mulVec, hW₁x]
  have hlev₁ : LevLe (ℓ + 5 + ℓ) g₁ := hlevW₁.mul hg
  have hS₁ := TwoLevel.Bridge.supportedOn_erase hg₁U (supportedOn_univ g₁) hfix₁
  -- column `2`, on wires `0, 1, 2`
  have hx₂ : IsUnitVec (g₁ *ᵥ GaussRat.e 2) := isUnitVec_unitary hg₁U (isUnitVec_single 2)
  have h3 : (g₁ *ᵥ GaussRat.e 2) 3 = 0 := by
    rw [TwoLevel.Bridge.mulVec_e_apply, hS₁ 3 2 (Or.inl (by simp))]; rfl
  obtain ⟨W₂, hl₂, hW₂, hW₂x⟩ := (steer_three_wires3 (2 * ℓ + 2) hx₂ h3 fun i => by
    rw [TwoLevel.Bridge.mulVec_e_apply, show 2 * ℓ + 2 + 3 = ℓ + 5 + ℓ by omega]
    exact hlev₁ i 2).wordG
  have hW₂' : OnW (Finset.univ.erase 3) W₂ := fun G hG => ⟨(hW₂ G hG).1, (hW₂ G hG).2.1⟩
  have hW₂U : W₂.prod ∈ unitaryGroup (Fin 4) GaussRat := OnW.prod_mem hW₂'
  set g₂ := W₂.prod * g₁
  have hg₂U : g₂ ∈ unitaryGroup (Fin 4) GaussRat := Submonoid.mul_mem _ hW₂U hg₁U
  have hfix₂ : g₂ *ᵥ GaussRat.e 2 = GaussRat.e 2 := by rw [← mulVec_mulVec, hW₂x]
  have hS₂ := TwoLevel.Bridge.supportedOn_erase hg₂U ((OnW.prod_supportedOn hW₂').mul hS₁) hfix₂
  have hg₂ : TwoLevelUnitary g₂ := ⟨hg₂U, _, by decide, hS₂⟩
  -- assemble
  refine ⟨(W₁.map (·ᴴ)).reverse ++ (W₂.map (·ᴴ)).reverse ++ [g₂], ?_, ?_, ?_⟩
  · rw [wlen_append, wlen_append, wlen_ct_rev, wlen_ct_rev,
      wlen_of_isGt (fun G hG => (hW₁ G hG).2.2), wlen_of_isGt (fun G hG => (hW₂ G hG).2.2),
      wlen_singleton]
    have := wt_le_two g₂
    omega
  · intro G hG
    simp only [List.mem_append, List.mem_reverse, List.mem_map, List.mem_singleton] at hG
    rcases hG with (⟨G', hG', rfl⟩ | ⟨G', hG', rfl⟩) | rfl
    · exact twoLevel_conjTranspose (hW₁ G' hG').1
    · exact twoLevel_conjTranspose (hW₂ G' hG').1
    · exact hg₂
  · rw [List.prod_append, List.prod_append, List.prod_singleton, prod_ct, prod_ct]
    simp only [g₂, g₁]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ W₂.prod, unitary_ct_mul hW₂U, Matrix.mul_one,
      ← Matrix.mul_assoc, unitary_ct_mul hW₁U, Matrix.one_mul]

end TwoLevel.Bounded
