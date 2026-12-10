import LeanProofs.Bounded.Local
import LeanProofs.Bounded.RoundW
import LeanProofs.Bounded.Near1
import LeanProofs.Bounded.OddRealize
import LeanProofs.Bounded.PairRealize
import LeanProofs.Bounded.Weight
import LeanProofs.Bounded.PeakSq

/-!
# Letters, gates and the bounded four-wire relations

Two-level unitaries are letters `Near 1` (`near_one_of_twoLevel`, `Near1.lean`), and a letter
of level `k` (`Near k`) has level at most `k + 2` (`levLe_of_near_k`), so it is a word of weight
at most `4 k + 18` (`cost_le`, from `short_level_w4`).  The *cost* of a letter is the least
weight of a word for it.

Square peak reduction (`PeakSq.lean`) with the step `X` of `Local.lean` gives `FourW 34`:

* a step costs at most `4` (`StepWords.lean`) and lowers the height, so a letter of height `h`
  costs at most `4 h + 14` (`cost_le_H`): a letter of height `0` is a word of at most four
  gates times an integral unitary (`OddRealize.lean`), so it costs at most `4 + 10 = 14`
  (`cost_K`);
* a `Near 1` letter is a word of at most six gates times an integral unitary, by `4830`
  kernel-checked certificates (`PairRealize.lean`), so it costs at most `6 + 10 = 16`
  (`cost_near1`);
* a square `a → g → X g` versus `a → X a → X g` (two `Near 1` letters and two steps) is a chain
  of rewrites of weight at most `34` (`sq_rel`): the first letter is four gates times a letter
  of height `0`, which crosses the step as six gates times an integral unitary, and the
  integral unitaries meet at the end; this sets the bound;
* merging two letters at height `0` is a chain of rewrites of weight at most `32` (`base_rel`):
  a letter of height `0` is `w κ` and `κ' w'` with `w, w'` of at most four gates and `κ, κ'`
  integral, and the integral unitaries in the middle merge in weight `3 · 10 = 30`;
* inserting a step and its inverse costs at most `2 · 4 = 8`.
-/

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix

theorem sc_Lstd_of_levLe {ℓ : ℕ} {g : Mat 4} (h : LevLe ℓ g) : sc ℓ (actM g Lstd) ≤ Lstd := by
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  have hA : IsIntMat4 ((piG ^ ℓ) • g) := fun i j => by simpa using h i j
  have := isInt_mulVec hA hy
  convert this using 1
  show sM (piG ^ ℓ) *ᵥ (g *ᵥ y) = _
  rw [sM_mulVec, smul_mulVec]

theorem near_of_levLe {ℓ : ℕ} {g : U4} (h : LevLe ℓ (g : Mat 4)) (h' : LevLe ℓ (g : Mat 4)ᴴ) :
    Near (ℓ + 2) g := by
  have key : ∀ u : Mat 4, LevLe ℓ u → sc (ℓ + 2) (actM u E0) ≤ E0 := by
    intro u hu
    rw [show ℓ + 2 = 1 + (ℓ + 1) by omega, sc_add 1, sc_add ℓ 1, sc_actM 1 u E0]
    calc sc 1 (sc ℓ (actM u (sc 1 E0))) ≤ sc 1 (sc ℓ (actM u Lstd)) :=
          sc_mono (sc_mono (actM_mono sc_one_E0_le))
      _ ≤ sc 1 Lstd := sc_mono (sc_Lstd_of_levLe hu)
      _ ≤ E0 := sc_one_Lstd_le
  refine ⟨key _ h, ?_⟩
  have := actM_mono (g := (g : Mat 4)) (key _ h')
  rw [sc_actM, actM_inv_actM] at this
  exact this

theorem levLe_ct_of_twoLevel {G : Mat 4} (hG : TwoLevelUnitary G) : LevLe 1 Gᴴ := by
  intro i j
  have h2 := (isInt_of_den 0 1).mul (twoLevel_levLe hG j i).star
  convert h2 using 1
  rw [conjTranspose_apply, pow_one, star_mul']
  ext <;> simp [piG] ; ring

theorem near_of_twoLevel {G : Mat 4} (hG : TwoLevelUnitary G) : Near 3 (⟨G, hG.1⟩ : U4) :=
  near_of_levLe (ℓ := 1) (twoLevel_levLe hG) (levLe_ct_of_twoLevel hG)

theorem levLe_of_near {y : U4} (h : Near 3 y) : LevLe 5 (y : Mat 4) := by
  apply levLe_of_sc
  rw [show 5 = 1 + (3 + 1) by rfl, sc_add 1, sc_add 3 1, sc_actM 1]
  calc sc 1 (sc 3 (actM (y : Mat 4) (sc 1 Lstd))) ≤ sc 1 (sc 3 (actM (y : Mat 4) E0)) :=
        sc_mono (sc_mono (actM_mono sc_one_Lstd_le))
    _ ≤ sc 1 E0 := sc_mono h.1
    _ ≤ Lstd := sc_one_E0_le

theorem levLe_of_near_k {k : ℕ} {y : U4} (h : Near k y) : LevLe (k + 2) (y : Mat 4) := by
  apply levLe_of_sc
  rw [show k + 2 = 1 + (k + 1) by omega, sc_add 1, sc_add k 1, sc_actM 1]
  calc sc 1 (sc k (actM (y : Mat 4) (sc 1 Lstd))) ≤ sc 1 (sc k (actM (y : Mat 4) E0)) :=
        sc_mono (sc_mono (actM_mono sc_one_Lstd_le))
    _ ≤ sc 1 E0 := sc_mono h.1
    _ ≤ Lstd := sc_one_E0_le

theorem near_H (y : U4) : Near (H y) y := H_spec y

theorem Near.mono {k m : ℕ} {y : U4} (h : Near k y) (hkm : k ≤ m) : Near m y :=
  Close.mono h hkm

/-! ### Costs -/

theorem coe_list_prod (l : List U4) : (l.prod : Mat 4) = (l.map (fun y : U4 => (y : Mat 4))).prod := by
  induction l with
  | nil => simp
  | cons y l ih => simp [ih]

theorem exists_word (y : U4) : ∃ k, ∃ l : List (Mat 4), OnW Finset.univ l ∧ l.prod = y ∧ wlen l ≤ k := by
  obtain ⟨l, hl, hT, hp⟩ := short_level_w (H y + 2) y.2 (levLe_of_near_k (near_H y))
  exact ⟨_, l, fun G hG => ⟨hT G hG, supportedOn_univ G⟩, hp, hl⟩

open Classical in
/-- The cost of a letter: the least weight of a word in two-level unitaries for it. -/
noncomputable def cost (y : U4) : ℕ := Nat.find (exists_word y)

open Classical in
theorem cost_spec (y : U4) :
    ∃ l : List (Mat 4), OnW Finset.univ l ∧ l.prod = y ∧ wlen l ≤ cost y :=
  Nat.find_spec (exists_word y)

open Classical in
theorem cost_le_of {y : U4} {l : List (Mat 4)} (hl : OnW Finset.univ l) (hp : l.prod = y) :
    cost y ≤ wlen l :=
  Nat.find_min' (exists_word y) ⟨l, hl, hp, le_rfl⟩

theorem cost_le {k : ℕ} {y : U4} (h : Near k y) : cost y ≤ 4 * k + 18 := by
  obtain ⟨l, hl, hT, hp⟩ := short_level_w4 (k + 2) y.2 (levLe_of_near_k h)
  have := cost_le_of (fun G hG => ⟨hT G hG, supportedOn_univ G⟩) hp
  omega

theorem cost_inv_le (y : U4) : cost y⁻¹ ≤ cost y := by
  obtain ⟨l, hl, hp, hw⟩ := cost_spec y
  have h1 : OnW Finset.univ ((l.map (·ᴴ)).reverse) := by
    intro G hG
    simp only [List.mem_reverse, List.mem_map] at hG
    obtain ⟨G', hG', rfl⟩ := hG
    exact ⟨twoLevel_conjTranspose (hl G' hG').1, supportedOn_univ _⟩
  have := cost_le_of (y := y⁻¹) h1 (by rw [prod_ct, hp, coe_inv_U4])
  rw [wlen_ct_rev] at this
  omega

theorem cost_inv (y : U4) : cost y⁻¹ = cost y :=
  le_antisymm (cost_inv_le y) (by simpa using cost_inv_le y⁻¹)

open Classical in
/-- A letter as a word of least weight. -/
noncomputable def lift (y : U4) : List (Mat 4) := Classical.choose (cost_spec y)

theorem lift_spec (y : U4) :
    OnW Finset.univ (lift y) ∧ (lift y).prod = y ∧ wlen (lift y) ≤ cost y :=
  Classical.choose_spec (cost_spec y)

/-- A word in the letters as a word in two-level unitaries. -/
noncomputable def liftW (w : List U4) : List (Mat 4) := (w.map lift).flatten

theorem liftW_append (w w' : List U4) : liftW (w ++ w') = liftW w ++ liftW w' := by
  simp [liftW]

theorem liftW_spec (w : List U4) :
    wlen (liftW w) ≤ (w.map cost).sum ∧ OnW Finset.univ (liftW w) ∧
      (liftW w).prod = (w.prod : Mat 4) := by
  induction w with
  | nil => simp [liftW, OnW]
  | cons y w ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨l1, l2, l3⟩ := lift_spec y
    have e : liftW (y :: w) = lift y ++ liftW w := by simp [liftW]
    rw [e, wlen_append, List.prod_append, l2, h3, List.map_cons, List.sum_cons, List.prod_cons,
      Submonoid.coe_mul]
    refine ⟨by omega, ?_, rfl⟩
    intro G hG
    rcases List.mem_append.1 hG with hG | hG
    · exact l1 G hG
    · exact h2 G hG

/-! ### Assembly -/

theorem near_X1 (a : U4) : Near 1 (a⁻¹ * X a) := by
  rw [near_iff, pt_X]; exact close_XL _

theorem near_zero_of_H {g : U4} (h : H g = 0) : Near 0 g := h ▸ near_H g

theorem near_zero_mul {a b : U4} (ha : H a = 0) (hb : H b = 0) : Near 0 (a⁻¹ * b) := by
  have h1 : Close 0 (pt a) E0 := ha ▸ H_spec a
  have h2 : Close 0 (pt b) E0 := hb ▸ H_spec b
  rw [near_iff, eq_of_close_zero h1, eq_of_close_zero h2]
  exact ⟨(sc_zero _).le, (sc_zero _).le⟩

theorem cost_step (a : U4) : cost (a⁻¹ * X a) ≤ 4 := by
  obtain ⟨l, hl, hl4, hp⟩ := Zg_word a
  have e : a⁻¹ * X a = ⟨Classical.choose (Zg_realized a.2), (Zg_spec a).1⟩ := by simp [X]
  rw [e]
  refine (cost_le_of (fun G hG => ⟨isGt_twoLevel (hl G hG), supportedOn_univ G⟩) hp).trans ?_
  rw [wlen_of_isGt hl]; exact hl4

theorem cost_mul_le (a b : U4) : cost (a * b) ≤ cost a + cost b := by
  obtain ⟨l, hl, hp, hw⟩ := cost_spec a
  obtain ⟨l', hl', hp', hw'⟩ := cost_spec b
  have := cost_le_of (y := a * b) (l := l ++ l')
    (fun G hG => (List.mem_append.1 hG).elim (hl G) (hl' G))
    (by rw [List.prod_append, hp, hp', Submonoid.coe_mul])
  rw [wlen_append] at this; omega

/-- **Letters of height `0` cost at most `14`**: a word of at most four gates times an integral
unitary (`K_split`), which is a word of weight at most `10` (`short_level_w4`). -/
theorem cost_K {y : U4} (h : Near 0 y) : cost y ≤ 14 := by
  have hE : actM (y : Mat 4) E0 = E0 := eq_of_close_zero h
  obtain ⟨l, hl, hl4, hk⟩ := K_split y.2 hE
  have hP := isGt_prod_mem_unitary hl
  have hkU : (l.prod)ᴴ * (y : Mat 4) ∈ unitaryGroup (Fin 4) GaussRat :=
    Submonoid.mul_mem _ (unitary_ct_mem hP) y.2
  obtain ⟨l₀, hw₀, hT₀, hp₀⟩ := short_level_w4 0 hkU hk
  have hc := cost_le_of (y := y) (l := l ++ l₀)
    (fun G hG => (List.mem_append.1 hG).elim (fun hG => ⟨isGt_twoLevel (hl G hG), supportedOn_univ G⟩)
      (fun hG => ⟨hT₀ G hG, supportedOn_univ G⟩))
    (by rw [List.prod_append, hp₀, ← Matrix.mul_assoc, self_mul_ct hP,
      Matrix.one_mul])
  rw [wlen_append, wlen_of_isGt hl] at hc
  omega

/-- **Descent by steps.**  Each step lowers the height and costs at most `4`, and a letter of
height `0` costs at most `14` (`cost_K`). -/
theorem cost_le_H (n : ℕ) : ∀ g : U4, H g ≤ n → cost g ≤ 4 * H g + 14 := by
  induction n with
  | zero =>
    intro g hg
    have := cost_K (near_zero_of_H (show H g = 0 by omega)); omega
  | succ n ih =>
    intro g hg
    rcases Nat.eq_zero_or_pos (H g) with h0 | hpos
    · have := cost_K (near_zero_of_H h0); omega
    · have hlt : H (X g) < H g := H_X_lt hpos le_rfl
      have e : X g * (g⁻¹ * X g)⁻¹ = g := by group
      have h1 := ih (X g) (by omega)
      have h2 := cost_step g
      have h3 := cost_mul_le (X g) (g⁻¹ * X g)⁻¹
      rw [e, cost_inv] at h3
      omega

/-- **`Near 1` letters cost at most `16`**: six gates times an integral unitary
(`near1_split`, `PairRealize.lean`), which is a word of weight at most `10`
(`short_level_w4`). -/
theorem cost_near1 {y : U4} (h : Near 1 y) : cost y ≤ 16 := by
  obtain ⟨V, hV, hV6, hk⟩ := near1_split h
  have hP := isGt_prod_mem_unitary hV
  have hkU : (V.prod)ᴴ * (y : Mat 4)ᴴ ∈ unitaryGroup (Fin 4) GaussRat :=
    Submonoid.mul_mem _ (unitary_ct_mem hP) (y⁻¹ : U4).2
  obtain ⟨l₀, hw₀, hT₀, hp₀⟩ := short_level_w4 0 hkU hk
  have hc := cost_le_of (y := y⁻¹) (l := V ++ l₀)
    (fun G hG => (List.mem_append.1 hG).elim (fun hG => ⟨isGt_twoLevel (hV G hG), supportedOn_univ G⟩)
      (fun hG => ⟨hT₀ G hG, supportedOn_univ G⟩))
    (by rw [List.prod_append, hp₀, ← Matrix.mul_assoc, self_mul_ct hP, Matrix.one_mul]; rfl)
  rw [wlen_append, wlen_of_isGt hV, cost_inv] at hc
  omega

/-! ### Merges at height `0`

A letter of height `0` is `w κ` and also `κ' w'`, with `w, w'` words of at most four gates and
`κ, κ'` integral (`split_R`, `split_L`).  So a merge `y₁ y₂ = y₃` at height `0` is a chain of
short rewrites: split `y₁ = w₁ κ₁` and `y₂ = κ₂' w₂'` (`14 + 4 + 10 = 28`), merge the integral
unitaries `κ₁ κ₂'` (`3 · 10 = 30`), and compare `w₁ (κ₁ κ₂') w₂'` with `y₃`
(`4 + 10 + 4 + 14 = 32`). -/

/-- A rewrite of total weight at most `34`. -/
theorem rel34 {s s' : List (Mat 4)} (hs : OnW Finset.univ s) (hs' : OnW Finset.univ s')
    (hl : wlen s + wlen s' ≤ 34) (hp : s.prod = s'.prod) : EquivKW 4 34 s s' :=
  .rel ⟨Finset.univ, by simp, hs, hs', hl, hp⟩

theorem onW_append {s s' : List (Mat 4)} (hs : OnW Finset.univ s) (hs' : OnW Finset.univ s') :
    OnW Finset.univ (s ++ s') :=
  fun G hG => (List.mem_append.1 hG).elim (hs G) (hs' G)

theorem onW_ctrev {l : List (Mat 4)} (hl : OnW Finset.univ l) :
    OnW Finset.univ ((l.map (·ᴴ)).reverse) := by
  intro G hG
  simp only [List.mem_reverse, List.mem_map] at hG
  obtain ⟨G', hG', rfl⟩ := hG
  exact ⟨twoLevel_conjTranspose (hl G' hG').1, supportedOn_univ _⟩

theorem levLe_zero_ct {A : Mat 4} (h : LevLe 0 A) : LevLe 0 Aᴴ := fun i j => by
  have := (h j i).star
  simp only [pow_zero, one_mul] at this ⊢
  simpa [conjTranspose_apply] using this

/-- An integral unitary is a word of weight at most `10`. -/
theorem int_word {m : Mat 4} (hU : m ∈ unitaryGroup (Fin 4) GaussRat) (h : LevLe 0 m) :
    ∃ l : List (Mat 4), OnW Finset.univ l ∧ wlen l ≤ 10 ∧ l.prod = m := by
  obtain ⟨l, hw, hT, hp⟩ := short_level_w4 0 hU h
  exact ⟨l, fun G hG => ⟨hT G hG, supportedOn_univ G⟩, by simpa using hw, hp⟩

/-- A letter of height `0` is a word of at most four gates times an integral unitary. -/
theorem split_R {y : U4} (h : Near 0 y) :
    ∃ a b : List (Mat 4), OnW Finset.univ a ∧ OnW Finset.univ b ∧ wlen a ≤ 4 ∧ wlen b ≤ 10 ∧
      LevLe 0 b.prod ∧ a.prod * b.prod = y := by
  have hE : actM (y : Mat 4) E0 = E0 := eq_of_close_zero h
  obtain ⟨l, hl, hl4, hk⟩ := K_split y.2 hE
  have hP := isGt_prod_mem_unitary hl
  have hkU : (l.prod)ᴴ * (y : Mat 4) ∈ unitaryGroup (Fin 4) GaussRat :=
    Submonoid.mul_mem _ (unitary_ct_mem hP) y.2
  obtain ⟨b, hb, hbw, hbp⟩ := int_word hkU hk
  refine ⟨l, b, fun G hG => ⟨isGt_twoLevel (hl G hG), supportedOn_univ G⟩, hb,
    by rw [wlen_of_isGt hl]; exact hl4, hbw, hbp ▸ hk, ?_⟩
  rw [hbp, ← Matrix.mul_assoc, self_mul_ct hP, Matrix.one_mul]

/-- A letter of height `0` is an integral unitary times a word of at most four gates. -/
theorem split_L {y : U4} (h : Near 0 y) :
    ∃ a b : List (Mat 4), OnW Finset.univ a ∧ OnW Finset.univ b ∧ wlen a ≤ 10 ∧ wlen b ≤ 4 ∧
      LevLe 0 a.prod ∧ a.prod * b.prod = y := by
  obtain ⟨a, b, ha, hb, ha4, hb10, hbl, hp⟩ := split_R (near_inv h)
  refine ⟨(b.map (·ᴴ)).reverse, (a.map (·ᴴ)).reverse, onW_ctrev hb, onW_ctrev ha,
    by rw [wlen_ct_rev]; exact hb10, by rw [wlen_ct_rev]; exact ha4,
    by rw [prod_ct]; exact levLe_zero_ct hbl, ?_⟩
  rw [prod_ct, prod_ct, ← conjTranspose_mul, hp, coe_inv_U4, conjTranspose_conjTranspose]

theorem lift_rel {y : U4} {s : List (Mat 4)} (hs : OnW Finset.univ s)
    (hw : cost y + wlen s ≤ 34) (hp : s.prod = y) : EquivKW 4 34 (lift y) s := by
  obtain ⟨l1, l2, l3⟩ := lift_spec y
  exact rel34 l1 hs (by omega) (by rw [l2, hp])

/-- **Merges at height `0`** are chains of rewrites of weight at most `32`. -/
theorem base_rel {y₁ y₂ : U4} (h₁ : H y₁ = 0) (h₁₂ : H (y₁ * y₂) = 0) :
    EquivKW 4 34 (liftW [y₁, y₂]) (liftW [y₁ * y₂]) := by
  have n1 := near_zero_of_H h₁
  have n12 := near_zero_of_H h₁₂
  have n2 : Near 0 y₂ := by simpa using near_zero_mul h₁ h₁₂
  obtain ⟨a1, b1, ha1, hb1, wa1, wb1, lb1, p1⟩ := split_R n1
  obtain ⟨a2, b2, ha2, hb2, wa2, wb2, la2, p2⟩ := split_L n2
  have hmU : b1.prod * a2.prod ∈ unitaryGroup (Fin 4) GaussRat :=
    Submonoid.mul_mem _ (OnW.prod_mem hb1) (OnW.prod_mem ha2)
  obtain ⟨m, hm, wm, pm⟩ := int_word hmU (by simpa using lb1.mul la2)
  have c1 := cost_K n1
  have c2 := cost_K n2
  have c12 := cost_K n12
  have e : liftW [y₁, y₂] = lift y₁ ++ lift y₂ := by simp [liftW]
  have e' : liftW [y₁ * y₂] = lift (y₁ * y₂) := by simp [liftW]
  rw [e, e']
  have s1 : EquivKW 4 34 (lift y₁ ++ lift y₂) ((a1 ++ b1) ++ (a2 ++ b2)) :=
    .append (lift_rel (onW_append ha1 hb1) (by rw [wlen_append]; omega)
        (by rw [List.prod_append, p1]))
      (lift_rel (onW_append ha2 hb2) (by rw [wlen_append]; omega)
        (by rw [List.prod_append, p2]))
  have s2 : EquivKW 4 34 ((a1 ++ b1) ++ (a2 ++ b2)) (a1 ++ m ++ b2) := by
    rw [show (a1 ++ b1) ++ (a2 ++ b2) = a1 ++ (b1 ++ a2) ++ b2 by simp]
    exact .append (.append .refl (rel34 (onW_append hb1 ha2) hm
      (by rw [wlen_append]; omega) (by rw [List.prod_append, pm]))) .refl
  have s3 : EquivKW 4 34 (lift (y₁ * y₂)) (a1 ++ m ++ b2) :=
    lift_rel (onW_append (onW_append ha1 hm) hb2) (by simp only [wlen_append]; omega)
      (by
        rw [List.prod_append, List.prod_append, pm, Submonoid.coe_mul, ← p1, ← p2]
        simp only [Matrix.mul_assoc])
  exact WordEquiv.trans s1 (WordEquiv.trans s2 (WordEquiv.symm s3))

/-! ### Squares

A square `y s = t y'` (`y, y'` letters `Near 1`, `s, t` steps) is a chain of rewrites of weight at
most `34` (`sq_rel`):

* `y = S k` with `S` at most four gates and `k` of height `0` (`near1_step`): `16 + 4 + 14 = 34`;
* `k s` is `Near 1`, so `k s = V κ` with `V` at most six gates and `κ` integral (`near1_split`):
  `14 + 4 + 6 + 10 = 34`;
* `y' = V' κ'` likewise: `16 + 6 + 10 = 32`;
* `κ' = μ κ` with `μ` integral: `3 · 10 = 30`;
* `S V = t V' μ`: `4 + 6 + 4 + 6 + 10 = 30`. -/

/-- **A `Near 1` letter is at most four gates times a letter of height `0`.** -/
theorem near1_step {y : U4} (h : Near 1 y) :
    ∃ S : List (Mat 4), (∀ G ∈ S, IsGt G) ∧ S.length ≤ 4 ∧
      actM ((S.prod)ᴴ * (y : Mat 4)) E0 = E0 := by
  have hZ : NbrHyp (actM (y : Mat 4) E0) :=
    ⟨⟨by rw [← sc_one]; exact h.2,
      (sc_le_iff (k := 1)).1 (by rw [sc_one_piIM]; exact h.1), hdual_actM_E0 y.2⟩,
      isEvenL_E0.actM_unitary y.2⟩
  obtain ⟨z, -, hzE, l, hl, hl4, rfl⟩ := nbr_realized hZ
  refine ⟨l, hl, hl4, ?_⟩
  rw [actM_mul, hzE, ← actM_mul, unitary_ct_mul (isGt_prod_mem_unitary hl), actM_one]

/-- An element of `U4` from a word of gates. -/
noncomputable def wU (l : List (Mat 4)) (hl : ∀ G ∈ l, IsGt G) : U4 :=
  ⟨l.prod, isGt_prod_mem_unitary hl⟩

theorem onW_of_isGt {l : List (Mat 4)} (hl : ∀ G ∈ l, IsGt G) : OnW Finset.univ l :=
  fun G hG => ⟨isGt_twoLevel (hl G hG), supportedOn_univ G⟩

/-- **Squares** are chains of rewrites of weight at most `34`. -/
theorem sq_rel {y s t y' : U4} (hy : Near 1 y) (hy' : Near 1 y') (hs : Near 1 s)
    (cs : cost s ≤ 4) (ct : cost t ≤ 4) (h : y * s = t * y') :
    EquivKW 4 34 (liftW [y, s]) (liftW [t, y']) := by
  -- `y = S k`
  obtain ⟨S, hS, hS4, hSE⟩ := near1_step hy
  set Su := wU S hS
  set k : U4 := Su⁻¹ * y
  have hk : Near 0 k := by
    show Close 0 (actM ((S.prod)ᴴ * (y : Mat 4)) E0) E0
    rw [hSE]; exact ⟨(sc_zero _).le, (sc_zero _).le⟩
  have hkE : actM (k : Mat 4) E0 = E0 := eq_of_close_zero hk
  -- `k s = V κ`
  have hu : Near 1 (k * s) := by
    show Close 1 (pt (k * s)) E0
    rw [pt_mul, ← hkE]
    exact (close_actM k).2 hs
  obtain ⟨V, hV, hV6, hVi⟩ := near1_split (near_inv hu)
  set Vu := wU V hV
  set κ : U4 := Vu⁻¹ * (k * s)
  have hκ : LevLe 0 (κ : Mat 4) := by
    rw [coe_inv_U4, conjTranspose_conjTranspose] at hVi; exact hVi
  -- `y' = V' κ'`
  obtain ⟨V', hV', hV'6, hV'i⟩ := near1_split (near_inv hy')
  set V'u := wU V' hV'
  set κ' : U4 := V'u⁻¹ * y'
  have hκ' : LevLe 0 (κ' : Mat 4) := by
    rw [coe_inv_U4, conjTranspose_conjTranspose] at hV'i; exact hV'i
  set μ : U4 := κ' * κ⁻¹
  have hμ : LevLe 0 (μ : Mat 4) := by
    exact hκ'.mul (levLe_zero_ct hκ)
  obtain ⟨kw, hkw, wkw, pkw⟩ := int_word κ.2 hκ
  obtain ⟨kw', hkw', wkw', pkw'⟩ := int_word κ'.2 hκ'
  obtain ⟨mw, hmw, wmw, pmw⟩ := int_word μ.2 hμ
  have hSo := onW_of_isGt hS
  have hVo := onW_of_isGt hV
  have hV'o := onW_of_isGt hV'
  have wS : wlen S ≤ 4 := by rw [wlen_of_isGt hS]; exact hS4
  have wV : wlen V ≤ 6 := by rw [wlen_of_isGt hV]; exact hV6
  have wV' : wlen V' ≤ 6 := by rw [wlen_of_isGt hV']; exact hV'6
  have cy := cost_near1 hy
  have cy' := cost_near1 hy'
  have ck := cost_K hk
  obtain ⟨ly1, ly2, ly3⟩ := lift_spec y
  obtain ⟨ls1, ls2, ls3⟩ := lift_spec s
  obtain ⟨lt1, lt2, lt3⟩ := lift_spec t
  obtain ⟨ly'1, ly'2, ly'3⟩ := lift_spec y'
  obtain ⟨lk1, lk2, lk3⟩ := lift_spec k
  have pS : S.prod = (Su : Mat 4) := rfl
  have pV : V.prod = (Vu : Mat 4) := rfl
  have pV' : V'.prod = (V'u : Mat 4) := rfl
  have relL : ∀ {a b : List (Mat 4)}, OnW Finset.univ a → OnW Finset.univ b →
      wlen a + wlen b ≤ 34 → a.prod = b.prod → EquivKW 4 34 a b :=
    fun ha hb hl hp => .rel ⟨Finset.univ, by simp, ha, hb, hl, hp⟩
  -- the five rewrites
  have c1 : EquivKW 4 34 (lift y) (S ++ lift k) :=
    relL ly1 (onW_append hSo lk1) (by rw [wlen_append]; omega)
      (by rw [List.prod_append, ly2, lk2, pS, ← Submonoid.coe_mul]; congr 1; simp [k])
  have c2 : EquivKW 4 34 (lift k ++ lift s) (V ++ kw) :=
    relL (onW_append lk1 ls1) (onW_append hVo hkw) (by simp only [wlen_append]; omega)
      (by
        rw [List.prod_append, List.prod_append, lk2, ls2, pkw, pV, ← Submonoid.coe_mul,
          ← Submonoid.coe_mul]
        congr 1; simp [κ])
  have c3 : EquivKW 4 34 (lift y') (V' ++ kw') :=
    relL ly'1 (onW_append hV'o hkw') (by rw [wlen_append]; omega)
      (by rw [List.prod_append, ly'2, pkw', pV', ← Submonoid.coe_mul]; congr 1; simp [κ'])
  have c4 : EquivKW 4 34 kw' (mw ++ kw) :=
    relL hkw' (onW_append hmw hkw) (by rw [wlen_append]; omega)
      (by rw [List.prod_append, pkw', pmw, pkw, ← Submonoid.coe_mul]; congr 1; simp [μ])
  have ht : t = y * s * y'⁻¹ := by rw [h]; group
  have c5 : EquivKW 4 34 (S ++ V) (lift t ++ V' ++ mw) :=
    relL (onW_append hSo hVo) (onW_append (onW_append lt1 hV'o) hmw)
      (by simp only [wlen_append]; omega)
      (by
        rw [List.prod_append, List.prod_append, List.prod_append, lt2, pmw, pS, pV, pV',
          ← Submonoid.coe_mul, ← Submonoid.coe_mul, ← Submonoid.coe_mul]
        congr 1
        simp only [μ, κ, κ', k, ht]
        group)
  have e : liftW [y, s] = lift y ++ lift s := by simp [liftW]
  have e' : liftW [t, y'] = lift t ++ lift y' := by simp [liftW]
  rw [e, e']
  have d1 : EquivKW 4 34 (lift y ++ lift s) (S ++ (V ++ kw)) := by
    have := WordEquiv.append c1 (WordEquiv.refl (w := lift s))
    rw [List.append_assoc] at this
    exact this.trans (.append .refl c2)
  have d2 : EquivKW 4 34 (S ++ (V ++ kw)) (lift t ++ (V' ++ kw')) := by
    rw [← List.append_assoc]
    refine (WordEquiv.append c5 (WordEquiv.refl (w := kw))).trans ?_
    rw [List.append_assoc, List.append_assoc]
    exact .append .refl (.append .refl c4.symm)
  exact d1.trans (d2.trans (.append .refl c3.symm))

theorem costClosed : PeakReduction.CostClosed (Near 1) cost 34
    (fun w w' => EquivKW 4 34 (liftW w) (liftW w')) where
  cong :=
    { refl := fun _ => .refl
      symm := fun h => .symm h
      trans := fun h h' => .trans h h'
      left := fun p _ _ h => by simp only [liftW_append]; exact .append .refl h
      right := fun q _ _ h => by simp only [liftW_append]; exact .append h .refl }
  rw s s' _ _ hl hp := by
    obtain ⟨a1, a2, a3⟩ := liftW_spec s
    obtain ⟨b1, b2, b3⟩ := liftW_spec s'
    exact .rel ⟨Finset.univ, by simp, a2, b2, by omega, by rw [a3, b3, hp]⟩

/-- The square hypotheses, with rewrites of total weight at most `34`. -/
theorem sqHyp : PeakReduction.SqHyp H (Near 1) (fun w w' => EquivKW 4 34 (liftW w) (liftW w')) X where
  h1 := hyp.h1
  one := by
    have := near_zero_mul (a := 1) (b := 1) hyp.h1 hyp.h1
    simpa using this.mono (by norm_num)
  unit := by
    have h0 := near_zero_mul (a := 1) (b := 1) hyp.h1 hyp.h1
    have c := cost_K h0
    simp only [inv_one, mul_one] at h0 c
    exact costClosed.rw [1] [] (by simpa using h0.mono (by norm_num)) (by simp)
      (by simp; omega) (by simp)
  inv _ h := near_inv h
  base g hg := (near_zero_of_H hg).mono (by norm_num)
  merge _ _ _ _ h₁ h₂ := base_rel h₁ h₂
  stepY g _ := near_X1 g
  stepH g hg := H_X_lt hg le_rfl
  insert g _ := by
    have c := cost_step g
    have ci := cost_inv (g⁻¹ * X g)
    refine costClosed.rw [] _ (by simp) (fun y hy => ?_)
      (by simp only [List.map, List.sum_cons, List.sum_nil]; omega) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    exacts [near_X1 g, near_inv (near_X1 g)]
  square a g hg hag ha := by
    refine ⟨[a⁻¹ * X a, (X a)⁻¹ * X g], ?_, by simp [mul_assoc], ?_, ?_, ?_⟩
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact near_X1 a
      · exact near_XX_k hag
    · intro p hp
      simp [PeakReduction.pts] at hp
      subst hp; exact H_X_lt hg ha
    · exact sq_rel hag (near_XX_k hag) (near_X1 g) (cost_step g) (cost_step a)
        (by simp [mul_assoc])
    · have := sq_rel (near_inv (near_XX_k hag)) (near_inv hag) (near_inv (near_X1 a))
        (by rw [cost_inv]; exact cost_step a) (by rw [cost_inv]; exact cost_step g)
        (y := ((X a)⁻¹ * X g)⁻¹) (s := (a⁻¹ * X a)⁻¹) (t := (g⁻¹ * X g)⁻¹) (y' := (a⁻¹ * g)⁻¹)
        (by group)
      simpa [PeakReduction.irev] using this.symm

open Classical in
/-- A matrix as an element of `U4` (the identity if it is not unitary). -/
noncomputable def toU (G : Mat 4) : U4 := if h : G ∈ unitaryGroup (Fin 4) GaussRat then ⟨G, h⟩ else 1

theorem toU_val {G : Mat 4} (h : G ∈ unitaryGroup (Fin 4) GaussRat) : toU G = ⟨G, h⟩ := by
  simp only [toU, h, ↓reduceDIte]

theorem near_toU {G : Mat 4} (h : TwoLevelUnitary G) : Near 1 (toU G) := by
  rw [toU_val h.1]; exact near_one_of_twoLevel h

theorem prod_toU {x : List (Mat 4)} (hx : OnW Finset.univ x) : ((x.map toU).prod : Mat 4) = x.prod := by
  induction x with
  | nil => simp
  | cons G x ih =>
    rw [List.map_cons, List.prod_cons, Submonoid.coe_mul, List.prod_cons,
      ih (fun H hH => hx H (List.mem_cons_of_mem _ hH)), toU_val (hx G List.mem_cons_self).1.1]

theorem equiv_liftW {x : List (Mat 4)} (hx : OnW Finset.univ x) :
    EquivKW 4 34 x (liftW (x.map toU)) := by
  induction x with
  | nil => exact .refl
  | cons G x ih =>
    have hG := hx G List.mem_cons_self
    have e : liftW ((G :: x).map toU) = lift (toU G) ++ liftW (x.map toU) := by simp [liftW]
    rw [e, show G :: x = [G] ++ x from rfl]
    refine .append (.rel ?_) (ih (fun H hH => hx H (List.mem_cons_of_mem _ hH)))
    obtain ⟨l1, l2, l3⟩ := lift_spec (toU G)
    have hc : cost (toU G) ≤ wlen [G] :=
      cost_le_of (fun H hH => by simp only [List.mem_singleton] at hH; subst hH; exact hG)
        (by rw [toU_val hG.1.1]; simp)
    have h2 := wt_le_two G
    refine ⟨Finset.univ, by simp, fun H hH => ?_, l1, by simp at hc ⊢; omega, ?_⟩
    · simp only [List.mem_singleton] at hH; subst hH; exact hG
    · rw [l2, toU_val hG.1.1]; simp

/-- **Bounded four-wire relations, counted in gates.**  On four wires, every relation follows
from relations of weight at most `34`. -/
theorem four : GaussRat.FourW 34 := by
  intro x y hx hy hp
  have hX : ∀ z ∈ x.map toU, Near 1 z := by
    intro z hz
    obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hz
    exact near_toU (hx G hG).1
  have hY : ∀ z ∈ y.map toU, Near 1 z := by
    intro z hz
    obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hz
    exact near_toU (hy G hG).1
  have hR := (sqHyp.engine costClosed.cong).relations (fun z hz => near_inv hz) _ _ hX hY
    (Subtype.ext (by rw [prod_toU hx, prod_toU hy, hp]))
  exact (equiv_liftW hx).trans (hR.trans (equiv_liftW hy).symm)

end TwoLevel.Bounded
