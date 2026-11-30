import LeanProofs.Bounded.Realize
import LeanProofs.Bounded.Peak

/-!
# The local peak lemma for four-wire unitaries

Points are the lattices `g E0` (`pt g`), and two points are *`k`-close* if each contains the
other scaled by `πᵏ`.  The height `H g` is the least `k` with `g E0` and `E0` `k`-close, and
the letters are the unitaries `y` with `y E0` `3`-close to `E0`.

The projection `XL A = π A + (π⁻¹ A ∩ E0)` moves `A` one step towards `E0`: it is `1`-close to
`A`, lowers the height, does not increase distances (`XL_lip`), and is again a point
(`Realize`).  So a peak `a, g, b` is bypassed by `a, X a, X g, X b, b` (`hyp`).
-/

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix

/-! ### Scaling by powers of `π` -/

/-- `πᵏ L`. -/
def sc (k : ℕ) (L : Submodule O2 V4) : Submodule O2 V4 := actM (sM (piG ^ k)) L

theorem sM_pow_inv (k : ℕ) : sM (piInv ^ k) * sM (piG ^ k) = 1 := by
  rw [sM_mul, ← mul_pow, piInv_mul_piG, one_pow, sM_one]

theorem sM_pow_inv' (k : ℕ) : sM (piG ^ k) * sM (piInv ^ k) = 1 := by
  rw [sM_mul, ← mul_pow, piG_mul_piInv, one_pow, sM_one]

theorem actM_le_actM_iff {h h' : Mat 4} (hh : h' * h = 1) {L M : Submodule O2 V4} :
    actM h L ≤ actM h M ↔ L ≤ M := by
  refine ⟨fun H => ?_, actM_mono⟩
  have := actM_mono (g := h') H
  rwa [← actM_mul, ← actM_mul, hh, actM_one, actM_one] at this

theorem sc_zero (L : Submodule O2 V4) : sc 0 L = L := by simp [sc, sM_one, actM_one]

theorem sc_add (k j : ℕ) (L : Submodule O2 V4) : sc (k + j) L = sc k (sc j L) := by
  rw [sc, sc, sc, ← actM_mul, sM_mul, pow_add]

theorem sc_one (L : Submodule O2 V4) : sc 1 L = actM piM L := by simp [sc, piM]

theorem sc_mono {k : ℕ} {L M : Submodule O2 V4} (h : L ≤ M) : sc k L ≤ sc k M := actM_mono h

theorem sc_sup (k : ℕ) (L M : Submodule O2 V4) : sc k (L ⊔ M) = sc k L ⊔ sc k M :=
  actM_sup _ _ _

theorem sc_inf (k : ℕ) (L M : Submodule O2 V4) : sc k (L ⊓ M) = sc k L ⊓ sc k M :=
  actM_inf (sM_pow_inv k) (sM_pow_inv' k) _ _

theorem sc_actM (k : ℕ) (h : Mat 4) (L : Submodule O2 V4) : sc k (actM h L) = actM h (sc k L) := by
  rw [sc, sc, ← actM_mul, ← actM_mul, sM_comm]

theorem sc_le_self (k : ℕ) (L : Submodule O2 V4) : sc k L ≤ L := by
  rintro _ ⟨x, hx, rfl⟩
  show sM (piG ^ k) *ᵥ x ∈ L
  rw [sM_mulVec]
  exact L.smul_mem (⟨piG ^ k, isInt_pow_piG k⟩ : O2) hx

theorem sc_anti {k m : ℕ} (h : k ≤ m) (L : Submodule O2 V4) : sc m L ≤ sc k L := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, sc_add]
  exact sc_le_self j _

theorem sc_le_iff {k : ℕ} {L M : Submodule O2 V4} : sc k L ≤ sc k M ↔ L ≤ M :=
  actM_le_actM_iff (sM_pow_inv k)

theorem sc_piIM (k : ℕ) (L : Submodule O2 V4) : sc (k + 1) (actM piIM L) = sc k L := by
  rw [sc_add, sc_one, ← actM_mul, piM_mul_piIM, actM_one]

theorem sc_one_piIM (L : Submodule O2 V4) : sc 1 (actM piIM L) = L := by
  simpa [sc_zero] using sc_piIM 0 L

/-! ### The projection towards `E0` -/

/-- `π A + (π⁻¹ A ∩ E0)`. -/
def XL (A : Submodule O2 V4) : Submodule O2 V4 := actM piM A ⊔ (actM piIM A ⊓ E0)

theorem XL_lip {k : ℕ} {A B : Submodule O2 V4} (h : sc k A ≤ B) : sc k (XL A) ≤ XL B := by
  rw [XL, XL, sc_sup, sc_inf, sc_actM, sc_actM]
  exact sup_le_sup (actM_mono h) (inf_le_inf (actM_mono h) (sc_le_self k E0))

theorem XL_drop {k : ℕ} {A : Submodule O2 V4} (h1 : sc (k + 1) A ≤ E0) (h2 : sc (k + 1) E0 ≤ A) :
    sc k (XL A) ≤ E0 ∧ sc k E0 ≤ XL A := by
  constructor
  · rw [XL, sc_sup, sc_actM, ← sc_one, ← sc_add, add_comm]
    exact sup_le h1 ((sc_mono inf_le_right).trans (sc_le_self k E0))
  · refine le_trans (le_inf ?_ (sc_le_self k E0)) le_sup_right
    rw [← sc_le_iff (k := 1), sc_one_piIM, ← sc_add, add_comm]
    exact h2

theorem E0_le_piIE0 : E0 ≤ actM piIM E0 := by
  intro x hx
  rw [mem_actM_of_inv piM_mul_piIM piIM_mul_piM]
  have : sM (piG ^ 1) *ᵥ x ∈ E0 := sc_le_self 1 E0 ⟨x, hx, rfl⟩
  rwa [pow_one] at this

theorem XL_E0 : XL E0 = E0 := by
  rw [XL, inf_eq_right.2 E0_le_piIE0, ← sc_one]
  exact sup_eq_right.2 (sc_le_self 1 E0)

theorem actM_Zg {h : Mat 4} (hh : h ∈ unitaryGroup (Fin 4) GaussRat) :
    actM h (Zg h) = XL (actM h E0) := by
  have h1 := ct_mul_self hh
  have h2 := self_mul_ct hh
  have e1 : actM h (actM piM E0) = actM piM (actM h E0) := by
    rw [← actM_mul, ← actM_mul, piM, sM_comm]
  have e2 : actM h (actM piIM E0) = actM piIM (actM h E0) := by
    rw [← actM_mul, ← actM_mul, piIM, sM_comm]
  have e3 : actM h (actM hᴴ E0) = E0 := by rw [← actM_mul, h2, actM_one]
  rw [Zg, XL, actM_sup, actM_inf h1 h2, e1, e2, e3]

/-- Two lattices are `k`-close if each contains `πᵏ` times the other. -/
def Close (k : ℕ) (A B : Submodule O2 V4) : Prop := sc k A ≤ B ∧ sc k B ≤ A

theorem Close.symm {k : ℕ} {A B : Submodule O2 V4} (h : Close k A B) : Close k B A := ⟨h.2, h.1⟩

theorem Close.mono {k m : ℕ} {A B : Submodule O2 V4} (h : Close k A B) (hkm : k ≤ m) :
    Close m A B := ⟨(sc_anti hkm A).trans h.1, (sc_anti hkm B).trans h.2⟩

theorem close_XL (A : Submodule O2 V4) : Close 1 A (XL A) := by
  refine ⟨by rw [sc_one]; exact le_sup_left, ?_⟩
  rw [XL, sc_sup]
  refine sup_le ?_ ((sc_mono inf_le_left).trans (sc_one_piIM A).le)
  rw [← sc_one]
  exact (sc_le_self 1 _).trans (sc_le_self 1 _)

theorem Close.XL {k : ℕ} {A B : Submodule O2 V4} (h : Close k A B) : Close k (XL A) (XL B) :=
  ⟨XL_lip h.1, XL_lip h.2⟩

/-! ### Points, heights and letters -/

/-- The four-wire unitary group. -/
abbrev U4 := ↥(unitaryGroup (Fin 4) GaussRat)

/-- The point `g E0`. -/
def pt (g : U4) : Submodule O2 V4 := actM (g : Mat 4) E0

theorem coe_inv_U4 (g : U4) : ((g⁻¹ : U4) : Mat 4) = (g : Mat 4)ᴴ := rfl

theorem pt_mul (a b : U4) : pt (a * b) = actM a (pt b) := by
  rw [pt, pt, ← actM_mul]; rfl

theorem pt_one : pt 1 = E0 := actM_one E0

theorem actM_inv_actM (u : U4) (L : Submodule O2 V4) : actM (u : Mat 4) (actM (u : Mat 4)ᴴ L) = L := by
  rw [← actM_mul, self_mul_ct u.2, actM_one]

theorem close_actM {k : ℕ} (u : U4) {A B : Submodule O2 V4} :
    Close k (actM u A) (actM u B) ↔ Close k A B := by
  simp only [Close, sc_actM, actM_le_actM_iff (ct_mul_self u.2)]

/-- `y` is a letter of level `k`: `y E0` is `k`-close to `E0`. -/
def Near (k : ℕ) (y : U4) : Prop := Close k (pt y) E0

theorem near_iff {k : ℕ} (a g : U4) : Near k (a⁻¹ * g) ↔ Close k (pt a) (pt g) := by
  rw [Near, pt_mul, ← close_actM a, coe_inv_U4, actM_inv_actM]
  exact ⟨Close.symm, Close.symm⟩

theorem isInt_pow_mono {k m : ℕ} {z : GaussRat} (h : IsInt (piG ^ k * z)) (hkm : k ≤ m) :
    IsInt (piG ^ m * z) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [pow_add, mul_comm (piG ^ k), mul_assoc]
  exact (isInt_pow_piG j).mul h

theorem exists_level (g : Mat 4) : ∃ k, sc k (actM g E0) ≤ E0 := by
  classical
  choose k hk using fun i j => exists_isInt_piG_pow_mul ((eBinv * g * eB) i j)
  refine ⟨∑ i, ∑ j, k i j, ?_⟩
  have hA : IsIntMat4 ((piG ^ (∑ i, ∑ j, k i j)) • (eBinv * g * eB)) := by
    intro i j
    refine isInt_pow_mono (hk i j) ?_
    calc k i j ≤ ∑ j', k i j' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ ≤ ∑ i', ∑ j', k i' j' :=
        Finset.single_le_sum (f := fun i' => ∑ j', k i' j') (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  have hy' := mem_E0.1 hy
  refine mem_E0.2 ?_
  have := isInt_mulVec hA hy'
  convert this using 1
  show eBinv *ᵥ (sM (piG ^ (∑ i, ∑ j, k i j)) *ᵥ (g *ᵥ y)) = _
  rw [sM_mulVec, smul_mulVec, mulVec_smul, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc,
    Matrix.mul_assoc, eB_mul_eBinv, Matrix.mul_one]

theorem exists_close (g : U4) : ∃ k, Close k (pt g) E0 := by
  obtain ⟨k₁, h₁⟩ := exists_level (g : Mat 4)
  obtain ⟨k₂, h₂⟩ := exists_level (g : Mat 4)ᴴ
  refine ⟨k₁ + k₂, (sc_anti (Nat.le_add_right _ _) _).trans h₁, ?_⟩
  have := actM_mono (g := (g : Mat 4)) h₂
  rw [sc_actM, actM_inv_actM] at this
  exact (sc_anti (Nat.le_add_left _ _) _).trans this

open Classical in
/-- The height of `g`: the least `k` with `g E0` and `E0` `k`-close. -/
noncomputable def H (g : U4) : ℕ := Nat.find (exists_close g)

open Classical in
theorem H_spec (g : U4) : Close (H g) (pt g) E0 := Nat.find_spec (exists_close g)

open Classical in
theorem H_le {g : U4} {k : ℕ} (h : Close k (pt g) E0) : H g ≤ k := Nat.find_min' _ h

theorem eq_of_close_zero {A B : Submodule O2 V4} (h : Close 0 A B) : A = B := by
  simp only [Close, sc_zero] at h; exact le_antisymm h.1 h.2

theorem Zg_spec (g : U4) :
    Classical.choose (Zg_realized g.2) ∈ unitaryGroup (Fin 4) GaussRat ∧
      Zg g = actM (Classical.choose (Zg_realized g.2)) E0 :=
  ⟨(Classical.choose_spec (Zg_realized g.2)).1, (Classical.choose_spec (Zg_realized g.2)).2.1⟩

/-- The step is a word of at most four gates. -/
theorem Zg_word (g : U4) : ∃ l : List (Mat 4), (∀ G ∈ l, IsGt G) ∧ l.length ≤ 4 ∧
    l.prod = Classical.choose (Zg_realized g.2) :=
  (Classical.choose_spec (Zg_realized g.2)).2.2

/-- The step from `g` towards the base point. -/
noncomputable def X (g : U4) : U4 := g * ⟨Classical.choose (Zg_realized g.2), (Zg_spec g).1⟩

theorem pt_X (g : U4) : pt (X g) = XL (pt g) := by
  rw [X, pt_mul, pt]
  show actM g (actM (Classical.choose (Zg_realized g.2)) E0) = _
  rw [← (Zg_spec g).2, actM_Zg g.2]; rfl

theorem H_X_lt {g a : U4} (hg : 0 < H g) (ha : H a ≤ H g) : H (X a) < H g := by
  have hs := H_spec a
  rcases hHa : H a with _ | m
  · rw [hHa] at hs
    have h0 : pt (X a) = E0 := by rw [pt_X, eq_of_close_zero hs, XL_E0]
    have : H (X a) ≤ 0 := H_le (by rw [h0]; exact ⟨(sc_zero _).le, (sc_zero _).le⟩)
    omega
  · rw [hHa] at hs
    have := XL_drop hs.1 hs.2
    rw [← pt_X] at this
    have := H_le this
    omega

theorem near_X (a : U4) : Near 3 (a⁻¹ * X a) := by
  rw [near_iff, pt_X]; exact (close_XL _).mono (by norm_num)

theorem near_X' (b : U4) : Near 3 ((X b)⁻¹ * b) := by
  rw [near_iff, pt_X]; exact ((close_XL _).mono (by norm_num)).symm

theorem near_XX {a g : U4} (h : Near 3 (a⁻¹ * g)) : Near 3 ((X a)⁻¹ * X g) := by
  rw [near_iff, pt_X, pt_X]; exact ((near_iff a g).1 h).XL

theorem near_inv {k : ℕ} {y : U4} (h : Near k y) : Near k y⁻¹ := by
  have := (near_iff (k := k) y 1).2
  rw [mul_one] at this
  apply this
  rw [pt_one]
  have h' := (near_iff (k := k) 1 y).1 (by rw [inv_one, one_mul]; exact h)
  rw [pt_one] at h'
  exact h'.symm

/-- **The local peak lemma.** -/
theorem hyp : PeakReduction.Hyp H (Near 3) 4 where
  h1 := Nat.le_zero.1 (H_le (by rw [pt_one]; exact ⟨(sc_zero _).le, (sc_zero _).le⟩))
  base g g' hg hg' := by
    have e := eq_of_close_zero (hg ▸ H_spec g)
    have e' := eq_of_close_zero (hg' ▸ H_spec g')
    rw [near_iff, e, e']
    exact ⟨sc_le_self 3 E0, sc_le_self 3 E0⟩
  peak g a b hg hag hgb ha hb := by
    refine ⟨[a⁻¹ * X a, (X a)⁻¹ * X g, (X g)⁻¹ * X b, (X b)⁻¹ * b], ?_, by simp, ?_, ?_⟩
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact near_X a
      · exact near_XX hag
      · exact near_XX hgb
      · exact near_X' b
    · simp [mul_assoc]
    · intro p hp
      simp [PeakReduction.pts] at hp
      rcases hp with rfl | rfl | rfl
      · exact H_X_lt hg ha
      · exact H_X_lt hg le_rfl
      · exact H_X_lt hg hb

end TwoLevel.Bounded
