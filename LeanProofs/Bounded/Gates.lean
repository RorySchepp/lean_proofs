import LeanProofs.Bounded.Local
import LeanProofs.Bounded.Short
import LeanProofs.Bounded.Reduce

/-!
# Letters and gates

Two-level unitaries are letters (`near_of_twoLevel`), and a letter has level at most `5`
(`levLe_of_near`), so it is a product of at most `41` two-level unitaries.
-/

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix

theorem piG_eB_int : IsIntMat4 (piG • eB) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [eB, piG, IsInt, IsIntQ] <;> norm_num

theorem piG_eBinv_int : IsIntMat4 (piG • eBinv) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [eBinv, piG, IsInt, IsIntQ] <;> norm_num

theorem sc_one_E0_le : sc 1 E0 ≤ Lstd := by
  rintro _ ⟨y, hy, rfl⟩
  have hy' := mem_E0.1 hy
  have := isInt_mulVec piG_eB_int hy'
  convert this using 1
  show sM (piG ^ 1) *ᵥ y = _
  rw [sM_mulVec, smul_mulVec, mulVec_mulVec, eB_mul_eBinv, one_mulVec, pow_one]

theorem sc_one_Lstd_le : sc 1 Lstd ≤ E0 := by
  rintro _ ⟨y, hy, rfl⟩
  refine mem_E0.2 ?_
  have := isInt_mulVec piG_eBinv_int hy
  convert this using 1
  show eBinv *ᵥ (sM (piG ^ 1) *ᵥ y) = _
  rw [sM_mulVec, mulVec_smul, smul_mulVec, pow_one]

theorem sc_Lstd_of_levLe {ℓ : ℕ} {g : Mat 4} (h : LevLe ℓ g) : sc ℓ (actM g Lstd) ≤ Lstd := by
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  have hA : IsIntMat4 ((piG ^ ℓ) • g) := fun i j => by simpa using h i j
  have := isInt_mulVec hA hy
  convert this using 1
  show sM (piG ^ ℓ) *ᵥ (g *ᵥ y) = _
  rw [sM_mulVec, smul_mulVec]

theorem levLe_of_sc {ℓ : ℕ} {g : Mat 4} (h : sc ℓ (actM g Lstd) ≤ Lstd) : LevLe ℓ g := by
  intro i j
  have hm : sM (piG ^ ℓ) *ᵥ (g *ᵥ Pi.single j 1) ∈ sc ℓ (actM g Lstd) :=
    ⟨_, ⟨_, single_mem_Lstd j, rfl⟩, rfl⟩
  have := h hm i
  simpa [sM_mulVec, Matrix.mulVec_single_one] using this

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

/-! ### Assembly -/

theorem coe_list_prod (l : List U4) : (l.prod : Mat 4) = (l.map (fun y : U4 => (y : Mat 4))).prod := by
  induction l with
  | nil => simp
  | cons y l ih => simp [ih]

open Classical in
/-- A letter as a short word in two-level unitaries. -/
noncomputable def lift (y : U4) : List (Mat 4) :=
  if h : Near 3 y then Classical.choose (short_level 5 y.2 (levLe_of_near h)) else []

theorem lift_spec {y : U4} (h : Near 3 y) :
    (lift y).length ≤ 41 ∧ (∀ G ∈ lift y, TwoLevelUnitary G) ∧ (lift y).prod = y := by
  have := Classical.choose_spec (short_level 5 y.2 (levLe_of_near h))
  simp only [lift, h, ↓reduceDIte]
  exact ⟨by have := this.1; omega, this.2⟩

/-- A word in the letters as a word in two-level unitaries. -/
noncomputable def liftW (w : List U4) : List (Mat 4) := (w.map lift).flatten

theorem liftW_append (w w' : List U4) : liftW (w ++ w') = liftW w ++ liftW w' := by
  simp [liftW]

theorem liftW_spec {w : List U4} (h : ∀ y ∈ w, Near 3 y) :
    (liftW w).length ≤ 41 * w.length ∧ OnW Finset.univ (liftW w) ∧
      (liftW w).prod = (w.prod : Mat 4) := by
  induction w with
  | nil => simp [liftW, OnW]
  | cons y w ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    obtain ⟨l1, l2, l3⟩ := lift_spec (h y List.mem_cons_self)
    have e : liftW (y :: w) = lift y ++ liftW w := by simp [liftW]
    rw [e, List.length_append, List.prod_append, l3, h3, List.length_cons, List.prod_cons,
      Submonoid.coe_mul]
    refine ⟨by omega, ?_, rfl⟩
    intro G hG
    rcases List.mem_append.1 hG with hG | hG
    · exact ⟨l2 G hG, supportedOn_univ G⟩
    · exact h2 G hG

theorem closed : PeakReduction.Closed (Near 3) (4 + 3)
    (fun w w' => EquivKL 4 287 (liftW w) (liftW w')) where
  rw s s' hs hs' hl hp := by
    obtain ⟨a1, a2, a3⟩ := liftW_spec hs
    obtain ⟨b1, b2, b3⟩ := liftW_spec hs'
    refine .rel ⟨Finset.univ, by simp, a2, b2, by omega, by rw [a3, b3, hp]⟩
  refl _ := .refl
  symm h := .symm h
  trans h h' := .trans h h'
  left p _ _ h := by
    simp only [liftW_append]; exact .append .refl h
  right q _ _ h := by
    simp only [liftW_append]; exact .append h .refl

open Classical in
/-- A matrix as an element of `U4` (the identity if it is not unitary). -/
noncomputable def toU (G : Mat 4) : U4 := if h : G ∈ unitaryGroup (Fin 4) GaussRat then ⟨G, h⟩ else 1

theorem toU_val {G : Mat 4} (h : G ∈ unitaryGroup (Fin 4) GaussRat) : toU G = ⟨G, h⟩ := by
  simp only [toU, h, ↓reduceDIte]

theorem near_toU {G : Mat 4} (h : TwoLevelUnitary G) : Near 3 (toU G) := by
  rw [toU_val h.1]; exact near_of_twoLevel h

theorem prod_toU {x : List (Mat 4)} (hx : OnW Finset.univ x) : ((x.map toU).prod : Mat 4) = x.prod := by
  induction x with
  | nil => simp
  | cons G x ih =>
    rw [List.map_cons, List.prod_cons, Submonoid.coe_mul, List.prod_cons,
      ih (fun H hH => hx H (List.mem_cons_of_mem _ hH)), toU_val (hx G List.mem_cons_self).1.1]

theorem equiv_liftW {x : List (Mat 4)} (hx : OnW Finset.univ x) :
    EquivKL 4 287 x (liftW (x.map toU)) := by
  induction x with
  | nil => exact .refl
  | cons G x ih =>
    have hG := hx G List.mem_cons_self
    have e : liftW ((G :: x).map toU) = lift (toU G) ++ liftW (x.map toU) := by simp [liftW]
    rw [e, show G :: x = [G] ++ x from rfl]
    refine .append (.rel ?_) (ih (fun H hH => hx H (List.mem_cons_of_mem _ hH)))
    obtain ⟨l1, l2, l3⟩ := lift_spec (near_toU hG.1)
    refine ⟨Finset.univ, by simp, fun H hH => ?_, fun H hH => ⟨l2 H hH, supportedOn_univ H⟩,
      by simp; omega, ?_⟩
    · simp only [List.mem_singleton] at hH; subst hH; exact hG
    · rw [l3, toU_val hG.1.1]; simp

/-- **Bounded four-wire relations.**  On four wires, every relation follows from relations of
length at most `287`. -/
theorem four : GaussRat.Four 287 := by
  intro x y hx hy hp
  have hX : ∀ z ∈ x.map toU, Near 3 z := by
    intro z hz
    obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hz
    exact near_toU (hx G hG).1
  have hY : ∀ z ∈ y.map toU, Near 3 z := by
    intro z hz
    obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hz
    exact near_toU (hy G hG).1
  have hR := PeakReduction.relations hyp closed (fun z hz => near_inv hz) _ _ hX hY
    (Subtype.ext (by rw [prod_toU hx, prod_toU hy, hp]))
  exact (equiv_liftW hx).trans (hR.trans (equiv_liftW hy).symm)

end TwoLevel.Bounded
