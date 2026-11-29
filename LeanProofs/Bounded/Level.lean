import LeanProofs.ThreeWire.ShortWords

/-!
# 2-adic levels of matrices

`LevLe ℓ A`: `π^ℓ A` is 2-integral, where `π = 1 + i`.  Levels add under products, and every
two-level unitary has level at most `1` (`twoLevel_levLe`): a unitary `2 × 2` block over
`ℚ₂(i)` is bounded, since `⟨1, 1⟩` is anisotropic.
-/

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix

variable {n : ℕ}

/-- `π^ℓ A` is 2-integral. -/
def LevLe (ℓ : ℕ) (A : Mat n) : Prop := ∀ i j, IsInt (piG ^ ℓ * A i j)

theorem isInt_pow_piG (k : ℕ) : IsInt (piG ^ k) := by
  induction k with
  | zero => simpa using isInt_one
  | succ k ih => rw [pow_succ]; exact ih.mul isInt_piG

theorem isInt_sum {ι : Type*} (s : Finset ι) (f : ι → GaussRat) (h : ∀ i ∈ s, IsInt (f i)) :
    IsInt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isInt_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem LevLe.mono {a b : ℕ} {A : Mat n} (h : LevLe a A) (hab : a ≤ b) : LevLe b A := by
  intro i j
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add, mul_comm (piG ^ a), mul_assoc]
  exact (isInt_pow_piG c).mul (h i j)

theorem levLe_one : LevLe 0 (1 : Mat n) := by
  intro i j
  rw [pow_zero, one_mul, Matrix.one_apply]
  split_ifs
  · exact isInt_one
  · exact isInt_zero

theorem LevLe.mul {a b : ℕ} {A B : Mat n} (hA : LevLe a A) (hB : LevLe b B) :
    LevLe (a + b) (A * B) := by
  intro i j
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine isInt_sum _ _ fun k _ => ?_
  have : piG ^ (a + b) * (A i k * B k j) = (piG ^ a * A i k) * (piG ^ b * B k j) := by
    rw [pow_add]; ring
  rw [this]
  exact (hA i k).mul (hB k j)

theorem levLe_list_prod {l : List (Mat n)} (h : ∀ G ∈ l, LevLe 1 G) : LevLe l.length l.prod := by
  induction l with
  | nil => simpa using (levLe_one (n := n))
  | cons G l ih =>
    rw [List.prod_cons, List.length_cons, add_comm]
    exact (h G (by simp)).mul (ih fun G' hG' => h G' (by simp [hG']))

theorem norm_piG : piG.norm = 2 := by simp [piG, GaussRat.norm]; norm_num

/-- Two Gaussian rationals with `N z + N w = 1` have `π z, π w` integral. -/
theorem isInt_piG_mul_of_norm {z w : GaussRat} (h : z.norm + w.norm = 1) : IsInt (piG * z) := by
  have key : ((piG * z).re ^ 2 + (piG * z).im ^ 2 + (piG * w).re ^ 2 + (piG * w).im ^ 2) / 2 =
      1 := by
    rw [← norm_apply, add_assoc, ← norm_apply, norm_mul, norm_mul, norm_piG]
    linarith
  have := four_sq (p := (piG * z).re) (q := (piG * z).im) (r := (piG * w).re) (s := (piG * w).im)
    (by rw [key]; exact isIntQ_one)
  exact ⟨this.1, this.2.1⟩

theorem column_norm_sum {G : Mat n} (hU : G ∈ unitaryGroup (Fin n) GaussRat) (j : Fin n) :
    ∑ k, (G k j).norm = 1 := by
  have := isUnitVec_unitary hU (isUnitVec_single j)
  unfold IsUnitVec nrmSq at this
  simpa [TwoLevel.Bridge.mulVec_e_apply] using this

/-- **Two-level unitaries have level at most `1`.** -/
theorem twoLevel_levLe {G : Mat n} (hG : TwoLevelUnitary G) : LevLe 1 G := by
  classical
  obtain ⟨hU, S, hS, hsupp⟩ := hG
  intro i j
  rw [pow_one]
  by_cases hij : i ∈ S ∧ j ∈ S
  swap
  · rw [hsupp i j (by tauto), Matrix.one_apply]
    split_ifs
    · rw [mul_one]; exact isInt_piG
    · rw [mul_zero]; exact isInt_zero
  obtain ⟨hi, hj⟩ := hij
  have hcol := column_norm_sum hU j
  have hout : ∀ k ∉ S, G k j = 0 := by
    intro k hk
    rw [hsupp k j (Or.inl hk), Matrix.one_apply, ite_eq_right_iff.mpr]
    rintro rfl; exact absurd hj hk
  have hS' : ∑ k ∈ S, (G k j).norm = 1 := by
    rw [← hcol, ← Finset.sum_subset (Finset.subset_univ S)]
    intro k _ hk
    rw [hout k hk, GaussRat.norm_zero]
  have hcard : (S.erase i).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hi]; omega
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨i₂, hi₂⟩ : ∃ i₂, S.erase i ⊆ {i₂} := by
    rcases Finset.card_le_one_iff_subset_singleton.mp hcard with ⟨a, ha⟩
    exact ⟨a, ha⟩
  rw [← Finset.add_sum_erase S _ hi] at hS'
  rcases Finset.subset_singleton_iff.mp hi₂ with h0 | h1
  · rw [h0, Finset.sum_empty] at hS'
    exact isInt_piG_mul_of_norm (w := 0) (by rw [GaussRat.norm_zero]; linarith)
  · rw [h1, Finset.sum_singleton] at hS'
    exact isInt_piG_mul_of_norm hS'

/-! ## Counted reachability -/

open Function

/-- `RN S k x y`: `y` is reached from `x` by at most `k` two-wire moves of unit vectors inside
`S`. -/
inductive RN (S : Finset (Fin n)) : ℕ → (Fin n → GaussRat) → (Fin n → GaussRat) → Prop
  | refl (k : ℕ) (x : Fin n → GaussRat) : RN S k x x
  | step {k : ℕ} {x y z : Fin n → GaussRat} : Step S x y → RN S k y z → RN S (k + 1) x z

variable {S : Finset (Fin n)}

theorem RN.mono {k l : ℕ} {x y : Fin n → GaussRat} (h : RN S k x y) (hkl : k ≤ l) :
    RN S l x y := by
  induction h generalizing l with
  | refl => exact .refl _ _
  | step hs _ ih =>
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    exact .step hs (ih (by omega))

theorem RN.trans {a b : ℕ} {x y z : Fin n → GaussRat} (h₁ : RN S a x y) (h₂ : RN S b y z) :
    RN S (a + b) x z := by
  induction h₁ with
  | refl k x => exact h₂.mono (Nat.le_add_left _ _)
  | @step k x y' z' hs _ ih =>
    rw [show k + 1 + b = (k + b) + 1 by omega]
    exact .step hs (ih h₂)

theorem RN.single {x y : Fin n → GaussRat} (h : Step S x y) : RN S 1 x y :=
  .step h (.refl 0 _)

theorem RN.mono_set {T : Finset (Fin n)} (hST : S ⊆ T) {k : ℕ} {x y : Fin n → GaussRat}
    (h : RN S k x y) : RN T k x y := by
  induction h with
  | refl k x => exact .refl _ _
  | step hs _ ih => exact .step (hs.mono hST) ih

/-- `k` moves are a word of at most `k` two-level unitaries supported on `S`. -/
theorem RN.word {k : ℕ} {x y : Fin n → GaussRat} (h : RN S k x y) :
    ∃ l : List (Mat n), l.length ≤ k ∧ (∀ G ∈ l, TwoLevelUnitary G ∧ SupportedOn G S) ∧
      l.prod *ᵥ x = y := by
  induction h with
  | refl k x => exact ⟨[], by simp, by simp, by simp⟩
  | @step k x y z hxy _ ih =>
    obtain ⟨l, hl, hG, hw⟩ := ih
    by_cases he : x = y
    · exact ⟨l, by omega, hG, he ▸ hw⟩
    obtain ⟨hx, hy, hc, hS⟩ := hxy
    have hi := inner_self_eq_of_unit hx hy
    refine ⟨l ++ [gate x y], by simp; omega, fun G hG' => ?_, ?_⟩
    · rcases List.mem_append.mp hG' with hG' | hG'
      · exact hG G hG'
      · rw [List.mem_singleton.mp hG']
        exact ⟨⟨gate_mem_unitaryGroup he hi, (gate_isLevel x y).mono hc⟩,
          (gate_supportedOn x y).mono hS⟩
    · rw [List.prod_append, List.prod_singleton, ← mulVec_mulVec, gate_mulVec he hi, hw]

/-! ## Integralizing a vector, one level at a time -/

theorem norm_qsmul (q : ℚ) (z : GaussRat) : (q • z).norm = q ^ 2 * z.norm := by
  simp only [norm_apply, re_qsmul, im_qsmul]; ring

theorem zmod2_cases (a b e f : ZMod 2) (h₁ : a + b = 1) (h₂ : e + f = 1) :
    (a + e = 0 ∧ b + f = 0) ∨ (a + f = 0 ∧ b + e = 0) := by
  revert a b e f; decide

theorem isInt_half_iff {z : GaussRat} (hz : IsInt z) :
    IsInt ((1 / 2 : ℚ) • z) ↔ redQ z.re = 0 ∧ redQ z.im = 0 := by
  unfold IsInt
  simp only [re_qsmul, im_qsmul]
  rw [show (1 / 2 : ℚ) * z.re = z.re / 2 by ring, show (1 / 2 : ℚ) * z.im = z.im / 2 by ring,
    isIntQ_half_iff hz.1, isIntQ_half_iff hz.2]

/-- Two units are congruent mod `2` up to the factor `1` or `i`. -/
theorem exists_unit_ratio {u v : GaussRat} (hu : IsInt u) (hv : IsInt v) (ru : red u = 1)
    (rv : red v = 1) : ∃ c : GaussRat, c.norm = 1 ∧ IsInt c ∧ IsInt ((1 / 2 : ℚ) • (u - c * v)) := by
  rcases zmod2_cases _ _ _ _ ru rv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨1, norm_one, isInt_one, ?_⟩
    rw [one_mul, isInt_half_iff (hu.sub hv)]
    simp only [re_sub, im_sub]
    exact ⟨by rw [redQ_sub hu.1 hv.1]; exact h1, by rw [redQ_sub hu.2 hv.2]; exact h2⟩
  · refine ⟨I, norm_I, isInt_I, ?_⟩
    rw [isInt_half_iff (hu.sub (isInt_I.mul hv))]
    simp only [re_sub, im_sub, re_mul, im_mul, re_I, im_I, zero_mul, one_mul, zero_sub, sub_neg_eq_add,
      zero_add]
    exact ⟨by rw [redQ_add hu.1 hv.2]; exact h1, by rw [redQ_sub hu.2 hv.1]; exact h2⟩

/-- The set of coordinates where `π^(ℓ+1) x` is a unit. -/
noncomputable def unitsOf (ℓ : ℕ) (x : Fin n → GaussRat) : Finset (Fin n) :=
  Finset.univ.filter (fun i => red (piG ^ (ℓ + 1) * x i) = 1)

theorem redQ_norm {z : GaussRat} (hz : IsInt z) : redQ z.norm = red z := by
  rw [norm_apply, redQ_add (by simp only [sq]; exact hz.1.mul hz.1)
    (by simp only [sq]; exact hz.2.mul hz.2), redQ_sq hz.1, redQ_sq hz.2]; rfl

theorem redQ_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, IsIntQ (f i)) :
    IsIntQ (∑ i ∈ s, f i) ∧ redQ (∑ i ∈ s, f i) = ∑ i ∈ s, redQ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isIntQ_zero]
  | insert a s ha ih =>
    obtain ⟨i1, i2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hfa := h a (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, redQ_add hfa i1, i2]
    exact ⟨hfa.add i1, rfl⟩

theorem redQ_two_pow_succ (k : ℕ) : redQ ((2 : ℚ) ^ (k + 1)) = 0 := by
  have : ((2 : ℚ) ^ (k + 1)) = ((2 ^ (k + 1) : ℤ) : ℚ) := by push_cast; rfl
  rw [this, redQ, Rat.num_intCast]
  push_cast
  rw [pow_succ, mul_comm]
  simp [show (2 : ZMod 2) = 0 from rfl]

/-- The number of unit coordinates of `π^(ℓ+1) x` is even. -/
theorem even_card_unitsOf {ℓ : ℕ} {x : Fin n → GaussRat} (hx : IsUnitVec x)
    (hint : ∀ i, IsInt (piG ^ (ℓ + 1) * x i)) : Even (unitsOf ℓ x).card := by
  classical
  have hsum : ∑ i, (piG ^ (ℓ + 1) * x i).norm = 2 ^ (ℓ + 1) := by
    simp only [norm_mul, norm_pow, norm_piG, ← Finset.mul_sum]
    unfold IsUnitVec nrmSq at hx; rw [hx, mul_one]
  have hr := (redQ_sum Finset.univ _ fun i _ => isIntQ_norm (hint i)).2
  rw [hsum, redQ_two_pow_succ] at hr
  simp only [redQ_norm (hint _)] at hr
  have : ∑ i, red (piG ^ (ℓ + 1) * x i) = ((unitsOf ℓ x).card : ZMod 2) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, unitsOf, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    generalize red (piG ^ (ℓ + 1) * x i) = r
    revert r; decide
  rw [this, eq_comm, ZMod.natCast_eq_zero_iff_even] at hr
  exact hr

/-- One Hadamard-type move on two unit coordinates `p, q` of `π^(ℓ+1) x`. -/
theorem hadamard_move {ℓ : ℕ} {x : Fin n → GaussRat} (hx : IsUnitVec x)
    (hint : ∀ i, IsInt (piG ^ (ℓ + 1) * x i)) {p q : Fin n} (hpq : p ≠ q)
    (hp : p ∈ unitsOf ℓ x) (hq : q ∈ unitsOf ℓ x) (hpS : p ∈ S) (hqS : q ∈ S) :
    ∃ x', Step S x x' ∧ (∀ k, k ≠ p → k ≠ q → x' k = x k) ∧
      (∀ i, IsInt (piG ^ (ℓ + 1) * x' i)) ∧ unitsOf ℓ x' = ((unitsOf ℓ x).erase p).erase q := by
  classical
  simp only [unitsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  obtain ⟨c, hc1, hcI, hw⟩ := exists_unit_ratio (hint p) (hint q) hp hq
  set u := piG ^ (ℓ + 1) * x p
  set v := piG ^ (ℓ + 1) * x q
  set a : GaussRat := (1 / 2 : ℚ) • (piG * (x p - c * x q))
  set b : GaussRat := (1 / 2 : ℚ) • (piG * (x p + c * x q))
  have hw' : IsInt ((1 / 2 : ℚ) • (u + c * v)) := by
    have : (1 / 2 : ℚ) • (u + c * v) = (1 / 2 : ℚ) • (u - c * v) + c * v := by
      ext <;> simp <;> ring
    rw [this]; exact hw.add (hcI.mul (hint q))
  have ea : piG ^ (ℓ + 1) * a = piG * ((1 / 2 : ℚ) • (u - c * v)) := by
    ext <;> simp [a, u, v] <;> ring
  have eb : piG ^ (ℓ + 1) * b = piG * ((1 / 2 : ℚ) • (u + c * v)) := by
    ext <;> simp [b, u, v] <;> ring
  have hnorm : a.norm + b.norm = (x p).norm + (x q).norm := by
    simp only [a, b, norm_qsmul, norm_mul, norm_piG]
    have := norm_add_add_norm_sub (x p) (c * x q)
    rw [norm_mul, hc1, one_mul] at this
    linarith
  refine ⟨update (update x p a) q b, step_update hx hpq hpS hqS
    hnorm, fun k hkp hkq => update_update_ne hkp hkq, fun i => ?_, ?_⟩
  · by_cases hip : i = p
    · subst hip; rw [update_update_left hpq, ea]; exact isInt_piG.mul hw
    by_cases hiq : i = q
    · subst hiq; rw [update_update_right, eb]; exact isInt_piG.mul hw'
    rw [update_update_ne hip hiq]; exact hint i
  · ext i
    simp only [unitsOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hiq : i = q
    · subst hiq
      rw [update_update_right, eb, red_mul isInt_piG hw', red_piG, zero_mul]
      simp
    by_cases hip : i = p
    · subst hip
      rw [update_update_left hpq, ea, red_mul isInt_piG hw, red_piG, zero_mul]
      simp
    rw [update_update_ne hip hiq]
    tauto

/-- **One integralizing round**: from level `ℓ + 1` to level `ℓ` with at most `|S| / 2` moves,
keeping the support in `S`. -/
theorem round {ℓ : ℕ} {x : Fin n → GaussRat} (hx : IsUnitVec x)
    (hS : supp x ⊆ S) (hint : ∀ i, IsInt (piG ^ (ℓ + 1) * x i)) :
    ∃ x', RN S (S.card / 2) x x' ∧ supp x' ⊆ S ∧ ∀ i, IsInt (piG ^ ℓ * x' i) := by
  classical
  have key : ∀ m (x : Fin n → GaussRat), IsUnitVec x → supp x ⊆ S →
      (∀ i, IsInt (piG ^ (ℓ + 1) * x i)) → (unitsOf ℓ x).card = m →
      ∃ x', RN S (m / 2) x x' ∧ supp x' ⊆ S ∧ ∀ i, IsInt (piG ^ ℓ * x' i) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hx hS hint hm
      by_cases h0 : (unitsOf ℓ x).card = 0
      · refine ⟨x, .refl _ _, hS, fun i => ?_⟩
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
      obtain ⟨x', hr, hS', hi'⟩ := ih (m - 2) (by omega) x₁ hs.2.1 hS₁ hint₁ hc₁
      exact ⟨x', (RN.single hs |>.trans hr).mono (by omega), hS', hi'⟩
  obtain ⟨x', hr, hS', hi'⟩ := key _ x hx hS hint rfl
  have hle : (unitsOf ℓ x).card ≤ S.card := by
    refine Finset.card_le_card fun i hi => ?_
    by_contra h
    have : x i = 0 := by
      by_contra h'; exact h (hS (mem_supp.mpr h'))
    simp [unitsOf, this] at hi
  exact ⟨x', hr.mono (Nat.div_le_div_right hle), hS', hi'⟩

theorem RN.unit {k : ℕ} {x y : Fin n → GaussRat} (h : RN S k x y) (hx : IsUnitVec x) :
    IsUnitVec y := by
  induction h with
  | refl => exact hx
  | step hs _ ih => exact ih hs.2.1

/-- **Integralizing**: a unit vector of level `ℓ` supported on `S` reaches an integral one in at
most `ℓ · (|S| / 2)` moves inside `S`. -/
theorem rounds : ∀ (ℓ : ℕ) {x : Fin n → GaussRat}, IsUnitVec x → supp x ⊆ S →
    (∀ i, IsInt (piG ^ ℓ * x i)) →
    ∃ x', RN S (ℓ * (S.card / 2)) x x' ∧ supp x' ⊆ S ∧ ∀ i, IsInt (x' i)
  | 0, x, _, hS, hint => ⟨x, .refl _ _, hS, fun i => by simpa using hint i⟩
  | ℓ + 1, x, hx, hS, hint => by
    obtain ⟨x₁, h₁, hS₁, hint₁⟩ := round hx hS hint
    obtain ⟨x', h', hS', hint'⟩ := rounds ℓ (h₁.unit hx) hS₁ hint₁
    exact ⟨x', (h₁.trans h').mono (by rw [Nat.succ_mul]; omega), hS', hint'⟩

end TwoLevel.Bounded
