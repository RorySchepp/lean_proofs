import LeanProofs.Bounded.ShortW
import LeanProofs.Bounded.StepWords
import LeanProofs.Bounded.Steer3

/-!
# Integralizing rounds have level one; short words in gates

The moves of one integralizing round (`round`) act on disjoint pairs of coordinates, so their
product has level `1`, not one per move (`round_w`).  So `ℓ` rounds have level `ℓ`
(`rounds_w`).  An integral column is steered to `e₃` by at most five gates: the integral Mix
puts its zero on a wire `b ≠ 3`, and the three-wire steering after it leaves row `b` alone, so
row `b` of the product has level at most `2` (`steer4_w`).  So a column of level `ℓ` is steered
to `e₃` by `2 ℓ + 5` gates whose product has a row `j ≠ 3` of level `ℓ + 2` (`steer_level_w`).

* `short_level_w4`: a unitary `g` on four wires with `πˡ g` integral has a word of weight at most
  `4 ℓ + 10`: after the last column, row `j` of the rest has level `2 ℓ + 2`, and is steered from
  the right by `2 ℓ + 3` gates, since three-wire steering works at level `3` (`Steer3.lean`).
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

/-! ### Rows of low level -/

/-- Row `j` of `A` has level at most `m`. -/
def RowLev (m : ℕ) (A : Mat n) (j : Fin n) : Prop := ∀ k, IsInt (piG ^ m * A j k)

theorem RowLev.mono {a b : ℕ} {A : Mat n} {j : Fin n} (h : RowLev a A j) (hab : a ≤ b) :
    RowLev b A j := fun k => by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add, mul_comm (piG ^ a), mul_assoc]
  exact (isInt_pow_piG c).mul (h k)

theorem RowLev.mul {a b : ℕ} {A B : Mat n} {j : Fin n} (hA : RowLev a A j) (hB : LevLe b B) :
    RowLev (a + b) (A * B) j := fun k => by
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine isInt_sum _ _ fun m _ => ?_
  have : piG ^ (a + b) * (A j m * B m k) = (piG ^ a * A j m) * (piG ^ b * B m k) := by
    rw [pow_add]; ring
  rw [this]
  exact (hA m).mul (hB m k)

/-- A matrix supported away from `j` does not change row `j`. -/
theorem mul_apply_of_not_mem {A B : Mat n} {S : Finset (Fin n)} (hA : SupportedOn A S)
    {j : Fin n} (hj : j ∉ S) (k : Fin n) : (A * B) j k = B j k := by
  have h : ∀ m, A j m = (1 : Mat n) j m := fun m => hA j m (Or.inl hj)
  rw [Matrix.mul_apply]
  simp_rw [h]
  rw [← Matrix.mul_apply, Matrix.one_mul]

theorem rowLev_of_not_mem {A : Mat n} {S : Finset (Fin n)} (hA : SupportedOn A S) {j : Fin n}
    (hj : j ∉ S) : RowLev 0 A j := fun k => by
  rw [hA j k (Or.inl hj), pow_zero, one_mul, Matrix.one_apply]
  split_ifs
  · exact isInt_one
  · exact isInt_zero

theorem isInt_piG_pow_star {m : ℕ} {z : GaussRat} (h : IsInt (piG ^ m * z)) :
    IsInt (piG ^ m * star z) := by
  have e : piG ^ m * star z = I ^ m * star (piG ^ m * z) := by
    rw [star_mul', star_pow, ← mul_assoc, ← mul_pow]
    congr 2
    ext <;> simp [piG]
  rw [e]
  have hI : ∀ k : ℕ, IsInt (I ^ k) := fun k => by
    induction k with
    | zero => simpa using isInt_one
    | succ k ih => rw [pow_succ]; exact ih.mul isInt_I
  exact (hI m).mul h.star

/-! ### Moves under a permutation of the wires -/

theorem isUnitVec_comp_perm (σ : Equiv.Perm (Fin n)) {x : Fin n → GaussRat} (hx : IsUnitVec x) :
    IsUnitVec (x ∘ σ.symm) := by
  unfold IsUnitVec nrmSq at *
  rw [← hx]
  exact Equiv.sum_comp σ.symm (fun i => (x i).norm)

theorem diffSet_comp_perm (σ : Equiv.Perm (Fin n)) (x y : Fin n → GaussRat) :
    diffSet (x ∘ σ.symm) (y ∘ σ.symm) = (diffSet x y).map σ.toEmbedding := by
  ext i
  simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
    Function.comp]

theorem RN.perm (σ : Equiv.Perm (Fin n)) {S : Finset (Fin n)} {k : ℕ} {x y : Fin n → GaussRat}
    (h : RN S k x y) : RN (S.map σ.toEmbedding) k (x ∘ σ.symm) (y ∘ σ.symm) := by
  induction h with
  | refl k x => exact .refl _ _
  | step hs _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hs
    refine .step ⟨isUnitVec_comp_perm σ h1, isUnitVec_comp_perm σ h2, ?_, ?_⟩ ih
    · rw [diffSet_comp_perm, Finset.card_map]; exact h3
    · rw [diffSet_comp_perm]; exact Finset.map_subset_map.mpr h4

/-- A unit vector vanishing at `3` with `π^(m+3) x` integral reaches `e j`, for any `j ≠ 3`, in
at most `m + 3` moves on wires `0, 1, 2`. -/
theorem steer_three_wires_to (m : ℕ) {j : Fin 4} (hj : j ≠ 3) {x : Fin 4 → GaussRat}
    (hx : IsUnitVec x) (h3 : x 3 = 0) (hint : ∀ i, IsInt (piG ^ (m + 3) * x i)) :
    RN (Finset.univ.erase 3) (m + 3) x (GaussRat.e j) := by
  set σ : Equiv.Perm (Fin 4) := Equiv.swap 2 j
  have hσ3 : σ 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hj)
  have hσs : σ.symm = σ := Equiv.symm_swap _ _
  have hx' : IsUnitVec (x ∘ σ.symm) := isUnitVec_comp_perm σ hx
  have h3' : (x ∘ σ.symm) 3 = 0 := by simp only [Function.comp, hσs, hσ3, h3]
  have h := (steer_three_wires3 m hx' h3' fun i => hint _).perm σ
  have e1 : (x ∘ σ.symm) ∘ σ.symm = x := by
    funext i; simp [hσs, σ, Equiv.swap_apply_self]
  have e2 : (GaussRat.e (2 : Fin 4)) ∘ σ.symm = GaussRat.e j := by
    funext i
    simp only [Function.comp, hσs, GaussRat.e, Pi.single_apply]
    congr 1
    simp only [σ, eq_iff_iff]
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  have e3 : (Finset.univ.erase (3 : Fin 4)).map σ.toEmbedding = Finset.univ.erase 3 := by
    ext i
    simp only [Finset.mem_map_equiv, Finset.mem_erase, Finset.mem_univ, and_true]
    rw [hσs]
    constructor
    · intro h hi; apply h; rw [hi, hσ3]
    · intro h hi; apply h
      have := congrArg σ hi
      rwa [hσ3, ← Equiv.Perm.mul_apply, show σ * σ = 1 from Equiv.swap_mul_self _ _,
        Equiv.Perm.one_apply] at this
  rwa [e1, e2, e3] at h

/-- An integral unit vector with a zero coordinate is steered to `e₃` by at most four gates whose
product leaves a row `j ≠ 3` alone (the fourth gate, if any, is the integral swap of wires
`2, 3`); if the zero is not on wire `3`, three gates on the other wires suffice. -/
theorem steer_zero_w {x : Fin 4 → GaussRat} (hx : IsUnitVec x) (hint : ∀ i, IsInt (x i))
    {b : Fin 4} (hb : x b = 0) :
    ∃ l : List (Mat 4), l.length ≤ 4 ∧
      (∀ G ∈ l, TwoLevelUnitary G ∧ SupportedOn G Finset.univ ∧ IsGt G) ∧
      l.prod *ᵥ x = GaussRat.e 3 ∧ (∃ j, j ≠ 3 ∧ RowLev 0 l.prod j) ∧
      (b ≠ 3 → l.length ≤ 3 ∧ SupportedOn l.prod (Finset.univ.erase b)) := by
  obtain ⟨l, hl, hG, hw⟩ := (steer_three hx hint hb).wordG
  have hS : SupportedOn l.prod (Finset.univ.erase b) :=
    OnW.prod_supportedOn fun G hG' => ⟨(hG G hG').1, (hG G hG').2.1⟩
  have hG' : ∀ G ∈ l, TwoLevelUnitary G ∧ SupportedOn G Finset.univ ∧ IsGt G :=
    fun G hG' => ⟨(hG G hG').1, supportedOn_univ _, (hG G hG').2.2⟩
  by_cases hb3 : b = 3
  · subst hb3
    refine ⟨swap23 :: l, by simp; omega, fun G hGl => ?_, ?_, ⟨2, by decide, fun k => ?_⟩,
      fun h => absurd rfl h⟩
    · rcases List.mem_cons.mp hGl with rfl | hG''
      · exact ⟨isGt_twoLevel isGt_swap23, supportedOn_univ _, isGt_swap23⟩
      · exact hG' G hG''
    · rw [List.prod_cons, ← mulVec_mulVec, hw]
      exact swap23_mulVec
    · have e : (swap23 * l.prod) 2 k = l.prod 3 k := by
        simp [swap23, Matrix.mul_apply, Fin.sum_univ_four,
          show ({ re := 0, im := 0 } : GaussRat) = 0 from rfl,
          show ({ re := 1, im := 0 } : GaussRat) = 1 from rfl]
      rw [List.prod_cons, e]
      exact rowLev_of_not_mem hS (by simp) k
  · rw [succAbove_two hb3] at hw
    exact ⟨l, by omega, hG', hw, ⟨b, hb3, rowLev_of_not_mem hS (by simp)⟩, fun _ => ⟨hl, hS⟩⟩

/-- **Steering on four wires, with a row of level `2`.**  An integral unit vector is steered to
`e₃` by at most five gates, and some row `j ≠ 3` of their product has level at most `2`: the
integral Mix puts its zero on a wire `b ≠ 3`, and the three-wire steering after it leaves row `b`
alone. -/
theorem steer4_w {x : Fin 4 → GaussRat} (hx : IsUnitVec x) (hint : ∀ i, IsInt (x i)) :
    ∃ l : List (Mat 4), l.length ≤ 5 ∧
      (∀ G ∈ l, TwoLevelUnitary G ∧ SupportedOn G Finset.univ ∧ IsGt G) ∧
      l.prod *ᵥ x = GaussRat.e 3 ∧ ∃ j, j ≠ 3 ∧ RowLev 2 l.prod j := by
  by_cases hz : ∃ b, x b = 0
  · obtain ⟨b, hb⟩ := hz
    obtain ⟨l, hl, hG, hw, ⟨j, hj, hrow⟩, -⟩ := steer_zero_w hx hint hb
    exact ⟨l, by omega, hG, hw, j, hj, hrow.mono (by omega)⟩
  push Not at hz
  obtain ⟨b, x', h₁, hb, hb3, hint'⟩ := integral_mix hx hint hz
  obtain ⟨l₁, hl₁, hG₁, hw₁⟩ := h₁.wordG
  obtain ⟨l₂, -, hG₂, hw₂, -, hl₂⟩ := steer_zero_w (h₁.unit hx) hint' hb
  obtain ⟨hl₂', hS₂⟩ := hl₂ hb3
  have hlev₁ : LevLe 2 l₁.prod :=
    (levLe_list_prod fun G hG => twoLevel_levLe (hG₁ G hG).1).mono hl₁
  refine ⟨l₂ ++ l₁, by simp; omega, fun G hG => ?_, ?_, b, hb3, fun k => ?_⟩
  · rcases List.mem_append.mp hG with hG | hG
    · exact hG₂ G hG
    · exact hG₁ G hG
  · rw [List.prod_append, ← mulVec_mulVec, hw₁, hw₂]
  · rw [List.prod_append, mul_apply_of_not_mem hS₂ (by simp)]
    exact hlev₁ b k

/-- A column of level `ℓ` is steered to `e₃` by at most `2 ℓ + 5` gates, and some row `j ≠ 3` of
their product has level at most `ℓ + 2`. -/
theorem steer_level_w (ℓ : ℕ) {x : Fin 4 → GaussRat} (hx : IsUnitVec x)
    (hint : ∀ i, IsInt (piG ^ ℓ * x i)) :
    ∃ l : List (Mat 4), l.length ≤ 2 * ℓ + 5 ∧
      (∀ G ∈ l, TwoLevelUnitary G ∧ SupportedOn G Finset.univ ∧ IsGt G) ∧
      l.prod *ᵥ x = GaussRat.e 3 ∧ ∃ j, j ≠ 3 ∧ RowLev (ℓ + 2) l.prod j := by
  obtain ⟨x', l₁, h1, h2, h3, h4, -, hint'⟩ :=
    rounds_w (S := Finset.univ) ℓ hx (Finset.subset_univ _) hint
  have hu : IsUnitVec x' := by
    rw [← h4]
    exact isUnitVec_unitary (OnW.prod_mem fun G hG => ⟨(h2 G hG).1, (h2 G hG).2.1⟩) hx
  obtain ⟨l₂, hl₂, hG₂, hw₂, j, hj, hrow⟩ := steer4_w hu hint'
  refine ⟨l₂ ++ l₁, ?_, fun G hG => ?_, ?_, j, hj, ?_⟩
  · simp only [Finset.card_univ, Fintype.card_fin] at h1
    simp only [List.length_append]; omega
  · rcases List.mem_append.mp hG with hG | hG
    · exact hG₂ G hG
    · exact h2 G hG
  · rw [List.prod_append, ← mulVec_mulVec, h4, hw₂]
  · rw [List.prod_append, add_comm]
    exact hrow.mul h3

/-- **Short words, in gates.**  A unitary on four wires with `πˡ g` integral is a product of
two-level unitaries of total weight at most `4 ℓ + 10`.  The last column is steered to `e₃`
(`steer_level_w`); then a *row* `j ≠ 3` of the rest, of level at most `2 ℓ + 2`, is steered to
`e j` from the right, on wires `0, 1, 2` (`steer_three_wires_to`). -/
theorem short_level_w4 (ℓ : ℕ) {g : Mat 4} (hU : g ∈ unitaryGroup (Fin 4) GaussRat)
    (hg : LevLe ℓ g) :
    ∃ l : List (Mat 4), wlen l ≤ 4 * ℓ + 10 ∧ (∀ G ∈ l, TwoLevelUnitary G) ∧ l.prod = g := by
  -- column `3`
  have hx : IsUnitVec (g *ᵥ GaussRat.e 3) := isUnitVec_unitary hU (isUnitVec_single 3)
  obtain ⟨W₁, hl₁, hW₁, hW₁x, j, hj3, hrow⟩ := steer_level_w ℓ hx fun i => by
    rw [TwoLevel.Bridge.mulVec_e_apply]; simpa using hg i 3
  have hW₁' : OnW Finset.univ W₁ := fun G hG => ⟨(hW₁ G hG).1, (hW₁ G hG).2.1⟩
  have hW₁U : W₁.prod ∈ unitaryGroup (Fin 4) GaussRat := OnW.prod_mem hW₁'
  set g₁ := W₁.prod * g
  have hg₁U : g₁ ∈ unitaryGroup (Fin 4) GaussRat := Submonoid.mul_mem _ hW₁U hU
  have hfix₁ : g₁ *ᵥ GaussRat.e 3 = GaussRat.e 3 := by rw [← mulVec_mulVec, hW₁x]
  have hS₁ := TwoLevel.Bridge.supportedOn_erase hg₁U (supportedOn_univ g₁) hfix₁
  have hrow₁ : RowLev (ℓ + 2 + ℓ) g₁ j := hrow.mul hg
  -- row `j`, on wires `0, 1, 2`
  set y := g₁ᴴ *ᵥ GaussRat.e j
  have hy : IsUnitVec y := isUnitVec_unitary (unitary_ct_mem hg₁U) (isUnitVec_single j)
  have hy3 : y 3 = 0 := by
    simp only [y]
    rw [TwoLevel.Bridge.mulVec_e_apply, hS₁.conjTranspose 3 j (Or.inl (by simp)),
      Matrix.one_apply_ne (Ne.symm hj3)]
  have hyl : ∀ i, IsInt (piG ^ (2 * ℓ + 3) * y i) := fun i => by
    simp only [y]
    rw [TwoLevel.Bridge.mulVec_e_apply, conjTranspose_apply]
    exact isInt_piG_pow_star ((hrow₁.mono (by omega : ℓ + 2 + ℓ ≤ 2 * ℓ + 3)) i)
  obtain ⟨W₂, hl₂, hW₂, hW₂y⟩ := (steer_three_wires_to (2 * ℓ) hj3 hy hy3 hyl).wordG
  have hW₂' : OnW (Finset.univ.erase 3) W₂ := fun G hG => ⟨(hW₂ G hG).1, (hW₂ G hG).2.1⟩
  have hW₂U : W₂.prod ∈ unitaryGroup (Fin 4) GaussRat := OnW.prod_mem hW₂'
  set g₂ := g₁ * W₂.prodᴴ
  have hg₂U : g₂ ∈ unitaryGroup (Fin 4) GaussRat :=
    Submonoid.mul_mem _ hg₁U (unitary_ct_mem hW₂U)
  have hfix₂' : g₂ᴴ *ᵥ GaussRat.e j = GaussRat.e j := by
    simp only [g₂, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [← mulVec_mulVec]; exact hW₂y
  have hfix₂ : g₂ *ᵥ GaussRat.e j = GaussRat.e j := by
    conv_lhs => rw [← hfix₂']
    have h1 : g₂ * g₂ᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hg₂U
    rw [mulVec_mulVec, h1, one_mulVec]
  have hS₂ := TwoLevel.Bridge.supportedOn_erase hg₂U
    (hS₁.mul (OnW.prod_supportedOn hW₂').conjTranspose) hfix₂
  have hcard : ((Finset.univ.erase (3 : Fin 4)).erase j).card ≤ 2 := by
    rw [Finset.card_erase_of_mem (by simp [hj3]), Finset.card_erase_of_mem (by simp)]
    simp
  have hg₂ : TwoLevelUnitary g₂ := ⟨hg₂U, _, hcard, hS₂⟩
  -- assemble: `g = W₁ᴴ g₂ W₂`
  refine ⟨(W₁.map (·ᴴ)).reverse ++ [g₂] ++ W₂, ?_, ?_, ?_⟩
  · rw [wlen_append, wlen_append, wlen_ct_rev,
      wlen_of_isGt (fun G hG => (hW₁ G hG).2.2), wlen_of_isGt (fun G hG => (hW₂ G hG).2.2),
      wlen_singleton]
    have := wt_le_two g₂
    omega
  · intro G hG
    simp only [List.mem_append, List.mem_reverse, List.mem_map, List.mem_singleton] at hG
    rcases hG with (⟨G', hG', rfl⟩ | rfl) | hG
    · exact twoLevel_conjTranspose (hW₁ G' hG').1
    · exact hg₂
    · exact (hW₂ G hG).1
  · rw [List.prod_append, List.prod_append, List.prod_singleton, prod_ct]
    simp only [g₂, g₁]
    rw [Matrix.mul_assoc _ _ W₂.prod, Matrix.mul_assoc _ W₂.prodᴴ, unitary_ct_mul hW₂U,
      Matrix.mul_one, ← Matrix.mul_assoc, unitary_ct_mul hW₁U, Matrix.one_mul]

end TwoLevel.Bounded
