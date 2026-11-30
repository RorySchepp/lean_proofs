import LeanProofs.Bounded.Level
import LeanProofs.Bounded.Pair
import LeanProofs.ThreeSquares.Legendre
import LeanProofs.Relations.Words

/-!
# Short words for four-wire unitaries of level at most `1`

Every unitary `g` on four wires with `π g` integral is a product of at most `21` two-level
unitaries (`short_level_one`).

* `steer4`: an integral unit vector reaches `e₃` in at most `6` moves: an integral Mix
  (the pair lemma, `Pair.lean`) makes one coordinate zero, then the three-wire `steer` finishes;
* a column of level `1` is first made integral (`rounds`, `2` moves), so `8` moves in all;
* what is left fixes `e₃`; its column `e₂` has level at most `9` and reaches `e₂` in at most
  `9 + 3` moves on wires `0, 1, 2`;
* the rest fixes `e₂` and `e₃`, so it is one two-level unitary.
-/

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix Function

/-! ## Three wires inside four -/

/-- Insert a zero coordinate at `b`. -/
def ins (b : Fin 4) (y : Fin 3 → GaussRat) : Fin 4 → GaussRat := Fin.insertNth b 0 y

theorem nrmSq_ins (b : Fin 4) (y : Fin 3 → GaussRat) : nrmSq (ins b y) = nrmSq y := by
  unfold nrmSq ins
  rw [Fin.sum_univ_succAbove _ b]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem diffSet_ins (b : Fin 4) (y y' : Fin 3 → GaussRat) :
    diffSet (ins b y) (ins b y') = (diffSet y y').map ⟨b.succAbove, Fin.succAbove_right_injective⟩ := by
  ext i
  simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  constructor
  · intro h
    by_cases hib : i = b
    · subst hib; simp [ins, Fin.insertNth_apply_same] at h
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hib
    exact ⟨j, by simpa [ins, Fin.insertNth_apply_succAbove] using h, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    simpa [ins, Fin.insertNth_apply_succAbove] using hj

theorem diffSet_ins_subset (b : Fin 4) (y y' : Fin 3 → GaussRat) :
    diffSet (ins b y) (ins b y') ⊆ Finset.univ.erase b := by
  rw [diffSet_ins]
  intro i hi
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hi
  obtain ⟨j, -, rfl⟩ := hi
  exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne _ _, Finset.mem_univ _⟩

theorem step_ins (b : Fin 4) {y y' : Fin 3 → GaussRat} (h : Step Finset.univ y y') :
    Step (Finset.univ.erase b) (ins b y) (ins b y') := by
  obtain ⟨hy, hy', hc, -⟩ := h
  refine ⟨by unfold IsUnitVec; rw [nrmSq_ins]; exact hy,
    by unfold IsUnitVec; rw [nrmSq_ins]; exact hy', ?_, diffSet_ins_subset b y y'⟩
  rw [diffSet_ins, Finset.card_map]; exact hc

theorem reach_ins (b : Fin 4) {k : ℕ} {y z : Fin 3 → GaussRat} (h : ReachLe k y z) :
    RN (Finset.univ.erase b) k (ins b y) (ins b z) := by
  induction h with
  | refl k x => exact .refl _ _
  | step hs _ ih => exact .step (step_ins b hs) ih

theorem ins_restrict {b : Fin 4} {x : Fin 4 → GaussRat} (hx : x b = 0) :
    ins b (x ∘ b.succAbove) = x :=
  Fin.insertNth_eq_iff.mpr ⟨hx.symm, rfl⟩

theorem ins_e (b : Fin 4) (j : Fin 3) : ins b (GaussRat.e j) = GaussRat.e (b.succAbove j) := by
  refine Fin.insertNth_eq_iff.mpr ⟨?_, ?_⟩
  · simp [GaussRat.e, (Fin.succAbove_ne b j).symm]
  · funext i
    simp [Fin.removeNth, GaussRat.e, Pi.single_apply]

/-- A unit vector with `x b = 0` and integral coordinates reaches `e (b.succAbove 2)` in at most
three moves avoiding wire `b`. -/
theorem steer_three {b : Fin 4} {x : Fin 4 → GaussRat} (hx : IsUnitVec x) (hint : ∀ i, IsInt (x i))
    (hb : x b = 0) : RN (Finset.univ.erase b) 3 x (GaussRat.e (b.succAbove 2)) := by
  have hy : IsUnitVec (x ∘ b.succAbove) := by
    unfold IsUnitVec; rw [← nrmSq_ins b, ins_restrict hb]; exact hx
  have := reach_ins b (steer legendre hy fun i => hint _)
  rwa [ins_restrict hb, ins_e] at this

/-! ## The integral Mix -/

theorem isIntQ_div_odd (P : ℤ) {m : ℕ} (hm : Odd m) : IsIntQ ((P : ℚ) / m) := by
  rw [div_eq_mul_inv]
  refine (isIntQ_intCast P).mul ?_
  unfold IsIntQ
  rw [Rat.inv_natCast_den_of_pos hm.pos]; exact hm

theorem isInt_ratCast {q : ℚ} (hq : IsIntQ q) : IsInt (q : GaussRat) := ⟨hq, isIntQ_zero⟩

theorem norm_natCast' (D : ℕ) : (D : GaussRat).norm = (D : ℚ) ^ 2 := by
  simp [norm_apply]

/-- **Integral Mix.**  An integral unit vector with four nonzero coordinates is two moves away
from an integral unit vector with a zero coordinate. -/
theorem integral_mix {x : Fin 4 → GaussRat} (hx : IsUnitVec x) (hint : ∀ i, IsInt (x i))
    (h0 : ∀ i, x i ≠ 0) :
    ∃ b x', RN Finset.univ 2 x x' ∧ x' b = 0 ∧ b ≠ 3 ∧ ∀ i, IsInt (x' i) := by
  classical
  set D := denProd x
  have hDodd : Odd D :=
    Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
      (fun k _ => (show Odd (x k).re.den from (hint k).1).mul (hint k).2)
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hDodd.pos.ne'
  have hsc : ∀ k, ∃ A B : ℤ, (D : GaussRat) * x k = gi A B := by
    intro k
    have hd : (x k).re.den * (x k).im.den ∣ D :=
      Finset.dvd_prod_of_mem (fun k => (x k).re.den * (x k).im.den) (Finset.mem_univ k)
    exact natCast_mul_eq_gi ((Dvd.intro _ rfl).trans hd) ((Dvd.intro_left _ rfl).trans hd)
  choose A B hAB using hsc
  set n : Fin 4 → ℕ := fun k => (A k).natAbs ^ 2 + (B k).natAbs ^ 2
  have hn : ∀ k, (n k : ℚ) = (D : ℚ) ^ 2 * (x k).norm := fun k => by
    rw [← norm_natCast']; exact scaled_norm_cast (hAB k)
  have hn0 : ∀ k, n k ≠ 0 := fun k h => by
    have := hn k
    rw [h, Nat.cast_zero, eq_comm] at this
    exact h0 k (norm_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hD0)))
  choose e u hu hnu using fun k => Nat.exists_eq_two_pow_mul_odd (hn0 k)
  have hu4 : ∀ k, u k % 4 = 1 := fun k =>
    isSumTwoSq_odd_part ⟨_, _, rfl⟩ (hu k) (hnu k)
  have hsum : ∑ k, n k = D ^ 2 := by
    have : ((∑ k, n k : ℕ) : ℚ) = (D : ℚ) ^ 2 := by
      push_cast
      simp only [hn, ← Finset.mul_sum]
      unfold IsUnitVec nrmSq at hx
      rw [hx, mul_one]
    exact_mod_cast this
  have hodd : Odd (∑ k, 2 ^ e k * u k) := by
    simp only [← hnu]; rw [hsum]; exact hDodd.pow
  obtain ⟨a, b₀, c₀, hab₀, hac₀, hbc₀, hg₀⟩ := exists_good e u hu4 hodd
  -- the Mix is symmetric in `b, c`, so the zero can avoid wire `3`
  obtain ⟨b, c, hab, hac, hbc, hb3, hdvd, hobs⟩ :
      ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ b ≠ 3 ∧ Good e u a b c := by
    by_cases h : b₀ = 3
    · exact ⟨c₀, b₀, hac₀, hab₀, hbc₀.symm, fun h' => hbc₀ (h.trans h'.symm), hg₀.comm⟩
    · exact ⟨b₀, c₀, hab₀, hac₀, hbc₀, h, hg₀⟩
  simp only [← hnu] at hdvd hobs
  obtain ⟨t, ht⟩ := hdvd
  have hobs' : ¬ Obstructed (u a * t) := by
    rintro ⟨j, s, hj⟩
    apply hobs
    refine ⟨e a + j, s, ?_⟩
    rw [hnu a, ht, pow_add, mul_assoc (4 ^ e a), ← hj,
      show (4 : ℕ) ^ e a = 2 ^ e a * 2 ^ e a by rw [← mul_pow]; norm_num]
    ring
  have hpos : 0 < u a * t := by
    have : 0 < n b + n c := by have := hn0 b; omega
    rw [ht] at this
    exact Nat.mul_pos (hu a).pos (Nat.pos_of_mul_pos_left this)
  obtain ⟨P, Q, R, hPQR⟩ := legendre _ hpos hobs'
  set X : ℚ := (P : ℤ) / (u a : ℕ)
  set Y : ℚ := (Q : ℤ) / (u a : ℕ)
  set Z : ℚ := (R : ℤ) / (u a : ℕ)
  have hX := isIntQ_div_odd P (hu a)
  have hY := isIntQ_div_odd Q (hu a)
  have hZ := isIntQ_div_odd R (hu a)
  have hua : (u a : ℚ) ≠ 0 := by exact_mod_cast (hu a).pos.ne'
  -- the key identity, in norms
  have hkey : (x b).norm + (x c).norm = (X ^ 2 + Y ^ 2 + Z ^ 2) * (x a).norm := by
    have h1 : ((n b + n c : ℕ) : ℚ) = (X ^ 2 + Y ^ 2 + Z ^ 2) * (n a : ℚ) := by
      have hPQR' : ((u a * t : ℕ) : ℚ) = (P : ℚ) ^ 2 + (Q : ℚ) ^ 2 + (R : ℚ) ^ 2 := by
        exact_mod_cast hPQR
      push_cast at hPQR'
      have hs : X ^ 2 + Y ^ 2 + Z ^ 2 = (t : ℚ) / (u a : ℚ) := by
        simp only [X, Y, Z]
        rw [div_pow, div_pow, div_pow, ← add_div, ← add_div]
        push_cast
        rw [← hPQR']
        field_simp
      rw [ht, hnu a, hs]
      push_cast
      field_simp
    push_cast at h1
    rw [hn, hn, hn] at h1
    have : (D : ℚ) ^ 2 * ((x b).norm + (x c).norm) =
        (D : ℚ) ^ 2 * ((X ^ 2 + Y ^ 2 + Z ^ 2) * (x a).norm) := by linear_combination h1
    exact mul_left_cancel₀ (pow_ne_zero 2 hD0) this
  -- the two moves
  set ρ : GaussRat := (X : GaussRat)
  set σ : GaussRat := ⟨Y, Z⟩
  set w₁ := update (update x b (ρ * x a)) c (σ * x a)
  have s₁ : Step Finset.univ x w₁ := by
    refine step_update hx hbc (Finset.mem_univ _) (Finset.mem_univ _) ?_
    rw [hkey, norm_mul, norm_mul, norm_ratCast, norm_apply σ]
    simp only [σ]; ring
  have e_a : w₁ a = x a := update_update_ne hab hac
  have e_b : w₁ b = ρ * x a := update_update_left hbc
  set w₂ := update (update w₁ a ((ρ + I) * x a)) b 0
  have s₂ : Step Finset.univ w₁ w₂ := by
    refine step_update s₁.2.1 hab (Finset.mem_univ _) (Finset.mem_univ _) ?_
    rw [e_a, e_b, GaussRat.norm_zero, norm_mul, norm_mul, norm_ratCast]
    simp only [norm_apply, re_add, im_add, re_ratCast, im_ratCast, re_I, im_I, ρ]
    ring
  refine ⟨b, w₂, (RN.single s₁).trans (RN.single s₂), update_update_right, hb3, fun i => ?_⟩
  simp only [w₂]
  by_cases hib : i = b
  · rw [hib, update_update_right]; exact isInt_zero
  by_cases hia : i = a
  · rw [hia, update_update_left hab]
    exact ((isInt_ratCast hX).add isInt_I).mul (hint _)
  rw [update_update_ne hia hib]
  simp only [w₁]
  by_cases hic : i = c
  · rw [hic, update_update_right]; exact (show IsInt σ from ⟨hY, hZ⟩).mul (hint _)
  rw [update_update_ne hib hic]; exact hint i

/-! ## Steering columns -/

theorem succAbove_two {b : Fin 4} (hb : b ≠ 3) : b.succAbove 2 = 3 := by
  fin_cases b <;> first | rfl | exact absurd rfl hb

/-- An integral unit vector with a zero coordinate reaches `e₃` in at most four moves. -/
theorem steer_zero {x : Fin 4 → GaussRat} (hx : IsUnitVec x) (hint : ∀ i, IsInt (x i)) {b : Fin 4}
    (hb : x b = 0) : RN Finset.univ 4 x (GaussRat.e 3) := by
  have h := (steer_three hx hint hb).mono_set (Finset.subset_univ _)
  by_cases hb3 : b = 3
  · subst hb3
    have s : Step Finset.univ (GaussRat.e (2 : Fin 4)) (GaussRat.e 3) := by
      refine Step.of_agree (isUnitVec_single _) (isUnitVec_single _) (p := 2) (q := 3)
        (fun k h2 h3 => ?_) (Finset.mem_univ _) (Finset.mem_univ _)
      simp [GaussRat.e, h2, h3]
    exact h.trans (RN.single s)
  · rw [succAbove_two hb3] at h
    exact h.mono (by omega)

/-- **Steering on four wires.**  An integral unit vector reaches `e₃` in at most six moves. -/
theorem steer4 {x : Fin 4 → GaussRat} (hx : IsUnitVec x) (hint : ∀ i, IsInt (x i)) :
    RN Finset.univ 6 x (GaussRat.e 3) := by
  by_cases hz : ∃ b, x b = 0
  · obtain ⟨b, hb⟩ := hz
    exact (steer_zero hx hint hb).mono (by omega)
  push Not at hz
  obtain ⟨b, x', h₁, hb, -, hint'⟩ := integral_mix hx hint hz
  exact h₁.trans (steer_zero (h₁.unit hx) hint' hb)

/-- A column of level `1` reaches `e₃` in at most eight moves. -/
theorem steer_level_one {x : Fin 4 → GaussRat} (hx : IsUnitVec x) (hint : ∀ i, IsInt (piG * x i)) :
    RN Finset.univ 8 x (GaussRat.e 3) := by
  obtain ⟨x', h₁, -, hint'⟩ := rounds (S := Finset.univ) 1 hx (Finset.subset_univ _)
    (fun i => by rw [pow_one]; exact hint i)
  have h₁' : RN Finset.univ 2 x x' := h₁.mono (by simp)
  exact h₁'.trans (steer4 (h₁.unit hx) hint')

/-- A unit vector of level `ℓ` vanishing at `3` reaches `e₂` in at most `ℓ + 3` moves on wires
`0, 1, 2`. -/
theorem steer_three_wires (ℓ : ℕ) {x : Fin 4 → GaussRat} (hx : IsUnitVec x) (h3 : x 3 = 0)
    (hint : ∀ i, IsInt (piG ^ ℓ * x i)) :
    RN (Finset.univ.erase 3) (ℓ + 3) x (GaussRat.e 2) := by
  have hS : supp x ⊆ Finset.univ.erase 3 := by
    intro i hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rintro rfl; exact mem_supp.mp hi h3
  obtain ⟨x', h₁, hS', hint'⟩ := rounds ℓ hx hS hint
  have h₁' : RN (Finset.univ.erase 3) ℓ x x' := h₁.mono (by simp)
  have h3' : x' 3 = 0 := by
    by_contra h; simpa using hS' (mem_supp.mpr h)
  have h₂ := steer_three (h₁.unit hx) hint' h3'
  exact h₁'.trans h₂

/-! ## Short words -/

theorem twoLevel_conjTranspose {G : Mat 4} (h : TwoLevelUnitary G) : TwoLevelUnitary Gᴴ := by
  obtain ⟨hU, S, hS, hG⟩ := h
  exact ⟨unitary_ct_mem hU, S, hS, hG.conjTranspose⟩

theorem prod_ct (l : List (Mat 4)) : ((l.map (·ᴴ)).reverse).prod = l.prodᴴ :=
  (conjTranspose_list_prod l).symm

/-- **Short words.**  A unitary on four wires with `π g` integral is a product of at most `21`
two-level unitaries. -/
theorem short_level_one {g : Mat 4} (hU : g ∈ unitaryGroup (Fin 4) GaussRat) (hg : LevLe 1 g) :
    ∃ l : List (Mat 4), l.length ≤ 21 ∧ (∀ G ∈ l, TwoLevelUnitary G) ∧ l.prod = g := by
  -- column `3`
  have hx : IsUnitVec (g *ᵥ GaussRat.e 3) := isUnitVec_unitary hU (isUnitVec_single 3)
  obtain ⟨W₁, hl₁, hW₁, hW₁x⟩ := (steer_level_one hx fun i => by
    rw [TwoLevel.Bridge.mulVec_e_apply]; simpa using hg i 3).word
  have hW₁U : W₁.prod ∈ unitaryGroup (Fin 4) GaussRat := OnW.prod_mem hW₁
  set g₁ := W₁.prod * g
  have hg₁U : g₁ ∈ unitaryGroup (Fin 4) GaussRat := Submonoid.mul_mem _ hW₁U hU
  have hfix₁ : g₁ *ᵥ GaussRat.e 3 = GaussRat.e 3 := by rw [← mulVec_mulVec, hW₁x]
  have hlev₁ : LevLe 9 g₁ :=
    ((levLe_list_prod fun G hG => twoLevel_levLe (hW₁ G hG).1).mono hl₁).mul hg
  have hS₁ := TwoLevel.Bridge.supportedOn_erase hg₁U (supportedOn_univ g₁) hfix₁
  -- column `2`, on wires `0, 1, 2`
  have hx₂ : IsUnitVec (g₁ *ᵥ GaussRat.e 2) := isUnitVec_unitary hg₁U (isUnitVec_single 2)
  have h3 : (g₁ *ᵥ GaussRat.e 2) 3 = 0 := by
    rw [TwoLevel.Bridge.mulVec_e_apply, hS₁ 3 2 (Or.inl (by simp))]; rfl
  obtain ⟨W₂, hl₂, hW₂, hW₂x⟩ := (steer_three_wires 9 hx₂ h3 fun i => by
    rw [TwoLevel.Bridge.mulVec_e_apply]; exact hlev₁ i 2).word
  have hW₂U : W₂.prod ∈ unitaryGroup (Fin 4) GaussRat := OnW.prod_mem hW₂
  set g₂ := W₂.prod * g₁
  have hg₂U : g₂ ∈ unitaryGroup (Fin 4) GaussRat := Submonoid.mul_mem _ hW₂U hg₁U
  have hfix₂ : g₂ *ᵥ GaussRat.e 2 = GaussRat.e 2 := by rw [← mulVec_mulVec, hW₂x]
  have hS₂ := TwoLevel.Bridge.supportedOn_erase hg₂U ((OnW.prod_supportedOn hW₂).mul hS₁) hfix₂
  have hg₂ : TwoLevelUnitary g₂ := ⟨hg₂U, _, by decide, hS₂⟩
  -- assemble
  refine ⟨(W₁.map (·ᴴ)).reverse ++ (W₂.map (·ᴴ)).reverse ++ [g₂], by simp; omega, ?_, ?_⟩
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

/-- A unit vector of level `ℓ` reaches `e₃` in at most `2 ℓ + 6` moves. -/
theorem steer_level (ℓ : ℕ) {x : Fin 4 → GaussRat} (hx : IsUnitVec x)
    (hint : ∀ i, IsInt (piG ^ ℓ * x i)) : RN Finset.univ (2 * ℓ + 6) x (GaussRat.e 3) := by
  obtain ⟨x', h₁, -, hint'⟩ := rounds (S := Finset.univ) ℓ hx (Finset.subset_univ _) hint
  have h₁' : RN Finset.univ (2 * ℓ) x x' := h₁.mono (by simp; omega)
  exact h₁'.trans (steer4 (h₁.unit hx) hint')

/-- **Short words.**  A unitary on four wires with `πˡ g` integral is a product of at most
`5 ℓ + 16` two-level unitaries. -/
theorem short_level (ℓ : ℕ) {g : Mat 4} (hU : g ∈ unitaryGroup (Fin 4) GaussRat) (hg : LevLe ℓ g) :
    ∃ l : List (Mat 4), l.length ≤ 5 * ℓ + 16 ∧ (∀ G ∈ l, TwoLevelUnitary G) ∧ l.prod = g := by
  -- column `3`
  have hx : IsUnitVec (g *ᵥ GaussRat.e 3) := isUnitVec_unitary hU (isUnitVec_single 3)
  obtain ⟨W₁, hl₁, hW₁, hW₁x⟩ := (steer_level ℓ hx fun i => by
    rw [TwoLevel.Bridge.mulVec_e_apply]; simpa using hg i 3).word
  have hW₁U : W₁.prod ∈ unitaryGroup (Fin 4) GaussRat := OnW.prod_mem hW₁
  set g₁ := W₁.prod * g
  have hg₁U : g₁ ∈ unitaryGroup (Fin 4) GaussRat := Submonoid.mul_mem _ hW₁U hU
  have hfix₁ : g₁ *ᵥ GaussRat.e 3 = GaussRat.e 3 := by rw [← mulVec_mulVec, hW₁x]
  have hlev₁ : LevLe (2 * ℓ + 6 + ℓ) g₁ :=
    ((levLe_list_prod fun G hG => twoLevel_levLe (hW₁ G hG).1).mono hl₁).mul hg
  have hS₁ := TwoLevel.Bridge.supportedOn_erase hg₁U (supportedOn_univ g₁) hfix₁
  -- column `2`, on wires `0, 1, 2`
  have hx₂ : IsUnitVec (g₁ *ᵥ GaussRat.e 2) := isUnitVec_unitary hg₁U (isUnitVec_single 2)
  have h3 : (g₁ *ᵥ GaussRat.e 2) 3 = 0 := by
    rw [TwoLevel.Bridge.mulVec_e_apply, hS₁ 3 2 (Or.inl (by simp))]; rfl
  obtain ⟨W₂, hl₂, hW₂, hW₂x⟩ := (steer_three_wires (2 * ℓ + 6 + ℓ) hx₂ h3 fun i => by
    rw [TwoLevel.Bridge.mulVec_e_apply]; exact hlev₁ i 2).word
  have hW₂U : W₂.prod ∈ unitaryGroup (Fin 4) GaussRat := OnW.prod_mem hW₂
  set g₂ := W₂.prod * g₁
  have hg₂U : g₂ ∈ unitaryGroup (Fin 4) GaussRat := Submonoid.mul_mem _ hW₂U hg₁U
  have hfix₂ : g₂ *ᵥ GaussRat.e 2 = GaussRat.e 2 := by rw [← mulVec_mulVec, hW₂x]
  have hS₂ := TwoLevel.Bridge.supportedOn_erase hg₂U ((OnW.prod_supportedOn hW₂).mul hS₁) hfix₂
  have hg₂ : TwoLevelUnitary g₂ := ⟨hg₂U, _, by decide, hS₂⟩
  -- assemble
  refine ⟨(W₁.map (·ᴴ)).reverse ++ (W₂.map (·ᴴ)).reverse ++ [g₂], by simp; omega, ?_, ?_⟩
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
