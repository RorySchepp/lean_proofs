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

Square peak reduction (`PeakSq.lean`) with the step `X` of `Local.lean` gives `FourW 42`:

* a step costs at most `4` (`StepWords.lean`) and lowers the height, so a letter of height `h`
  costs at most `4 h + 14` (`cost_le_H`): a letter of height `0` is a word of at most four
  gates times an integral unitary (`OddRealize.lean`), so it costs at most `4 + 10 = 14`
  (`cost_K`);
* a `Near 1` letter is a word of at most six gates times an integral unitary, by `4830`
  kernel-checked certificates (`PairRealize.lean`), so it costs at most `6 + 10 = 16`
  (`cost_near1`);
* a square `a → g → X g` versus `a → X a → X g` has two `Near 1` letters and two steps:
  `16+4+4+16 = 40`;
* merging two letters at height `0` costs at most `3 · 14 = 42`;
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

/-- The square hypotheses, with rewrites of total weight at most `42`. -/
theorem sqHyp : PeakReduction.SqHyp H (Near 1) cost 42 X where
  h1 := hyp.h1
  one := by
    have := near_zero_mul (a := 1) (b := 1) hyp.h1 hyp.h1
    simpa using this.mono (by norm_num)
  c_one := by
    have := cost_K (near_zero_mul (a := 1) (b := 1) hyp.h1 hyp.h1)
    simp at this; omega
  inv _ h := near_inv h
  c_inv := cost_inv
  base g hg := (near_zero_of_H hg).mono (by norm_num)
  base_cost y₁ y₂ _ _ h₁ h₂ := by
    have c1 := cost_K (near_zero_of_H h₁)
    have c2 := cost_K (by simpa using near_zero_mul h₁ h₂)
    have c3 := cost_K (near_zero_of_H h₂)
    omega
  stepY g _ := near_X1 g
  stepH g hg := H_X_lt hg le_rfl
  step_cost g _ := by have := cost_step g; omega
  square a g hg hag ha := by
    refine ⟨[a⁻¹ * X a, (X a)⁻¹ * X g], ?_, by simp [mul_assoc], ?_, ?_⟩
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact near_X1 a
      · exact near_XX_k hag
    · intro p hp
      simp [PeakReduction.pts] at hp
      subst hp; exact H_X_lt hg ha
    · have c1 := cost_near1 hag
      have c2 := cost_step g
      have c3 := cost_step a
      have c4 := cost_near1 (near_XX_k hag)
      simp; omega

theorem costClosed : PeakReduction.CostClosed (Near 1) cost 42
    (fun w w' => EquivKW 4 42 (liftW w) (liftW w')) where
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
    EquivKW 4 42 x (liftW (x.map toU)) := by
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
from relations of weight at most `42`. -/
theorem four : GaussRat.FourW 42 := by
  intro x y hx hy hp
  have hX : ∀ z ∈ x.map toU, Near 1 z := by
    intro z hz
    obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hz
    exact near_toU (hx G hG).1
  have hY : ∀ z ∈ y.map toU, Near 1 z := by
    intro z hz
    obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hz
    exact near_toU (hy G hG).1
  have hR := (sqHyp.engine costClosed).relations (fun z hz => near_inv hz) _ _ hX hY
    (Subtype.ext (by rw [prod_toU hx, prod_toU hy, hp]))
  exact (equiv_liftW hx).trans (hR.trans (equiv_liftW hy).symm)

end TwoLevel.Bounded
