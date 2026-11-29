import LeanProofs.Bridge
import LeanProofs.ThreeWire.PingPong

/-!
# Short circuits for integral unitaries (the paper's Lemma "short words for `A`")

Every integral unitary `a` on three wires is a circuit of at most `5` gates:

* `steer`: the third column `x = a e₂` reaches `e₂` in at most `3` two-wire moves
  (`ReachLe 3`).  With three nonzero entries, Fold or Mix applies: the Hadamard branch
  of the paper's loop is impossible for an integral vector (`no_halve`).
* each move is one map gate, and so is its inverse (`reach_word`);
* the rest, `W a`, fixes `e₂`, so it is a unitary on wires `0, 1`: at most `2` gates.
-/

namespace TwoLevel.ThreeWire

open GaussRat Matrix Function

/-! ## Counted reachability -/

/-- `ReachLe k x y`: `y` is reached from `x` by at most `k` two-wire moves of unit vectors. -/
inductive ReachLe : ℕ → (Fin 3 → GaussRat) → (Fin 3 → GaussRat) → Prop
  | refl (k : ℕ) (x : Fin 3 → GaussRat) : ReachLe k x x
  | step {k : ℕ} {x y z : Fin 3 → GaussRat} : Step Finset.univ x y → ReachLe k y z →
      ReachLe (k + 1) x z

theorem ReachLe.mono {k l : ℕ} {x y : Fin 3 → GaussRat} (h : ReachLe k x y) (hkl : k ≤ l) :
    ReachLe l x y := by
  induction h generalizing l with
  | refl => exact .refl _ _
  | step hs _ ih =>
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    exact .step hs (ih (by omega))

/-- The last move: a unit vector vanishing on a wire `q ≠ 2` is one move from `e₂`. -/
theorem final_move {w : Fin 3 → GaussRat} (hw : IsUnitVec w) {q : Fin 3} (hq : q ≠ 2)
    (hwq : w q = 0) : Step Finset.univ w (e 2) := by
  have key : ∃ p : Fin 3, ∀ k, k ≠ p → k ≠ 2 → k = q := by
    fin_cases q
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact absurd rfl hq
  obtain ⟨p, hp⟩ := key
  refine Step.of_agree hw (isUnitVec_single 2) (fun k hkp hk2 => ?_) (Finset.mem_univ p)
    (Finset.mem_univ 2)
  rw [hp k hkp hk2, hwq]; simp [GaussRat.e, hq]

/-! ## The Hadamard branch is impossible for integral vectors -/

theorem isIntQ_norm {z : GaussRat} (hz : IsInt z) : IsIntQ z.norm :=
  (hz.1.mul hz.1).add (hz.2.mul hz.2)

theorem redQ_natCast (m : ℕ) : redQ (m : ℚ) = (m : ZMod 2) := by
  simp [redQ]

theorem odd_contra {m s : ℕ} {r : ℚ} (hm : Odd m) (hs : Even s) (hr : IsIntQ r)
    (h : (m : ℚ) = s * r) : False := by
  have hsI : IsIntQ (s : ℚ) := by simpa using isIntQ_intCast s
  have := congrArg redQ h
  rw [redQ_mul hsI hr, redQ_natCast, redQ_natCast, (ZMod.natCast_eq_one_iff_odd).mpr hm,
    (ZMod.natCast_eq_zero_iff_even).mpr hs, zero_mul] at this
  exact one_ne_zero this

/-- For an integral unit vector with three nonzero entries, some Mix is unobstructed. -/
theorem no_halve {x : Fin 3 → GaussRat} (hx : IsUnitVec x) (hint : ∀ i, IsInt (x i))
    (h0 : ∀ i, x i ≠ 0) (o₁ : Obstructed (key (mixValue x 0 1 2)))
    (o₂ : Obstructed (key (mixValue x 1 0 2))) (o₃ : Obstructed (key (mixValue x 2 0 1))) :
    False := by
  obtain ⟨c, hc, A₁, B₁, A₂, B₂, A₃, B₃, e₁, e₂, e₃, hodd⟩ :=
    GaussRat.exists_scale (h0 0) (h0 1) (h0 2)
  have hlam : 0 < c.norm := norm_pos.mpr hc
  have k₁ := scaled_norm_cast e₁
  have k₂ := scaled_norm_cast e₂
  have k₃ := scaled_norm_cast e₃
  set m₁ := A₁.natAbs ^ 2 + B₁.natAbs ^ 2
  set m₂ := A₂.natAbs ^ 2 + B₂.natAbs ^ 2
  set m₃ := A₃.natAbs ^ 2 + B₃.natAbs ^ 2
  have pos : ∀ {k : Fin 3} {m : ℕ}, (m : ℚ) = c.norm * (x k).norm → m ≠ 0 :=
    fun e h => (mul_pos hlam (norm_pos.mpr (h0 _))).ne' (by rw [← e, h]; simp)
  have obs : ∀ {a b c' : Fin 3} {ma mb mc : ℕ},
      Obstructed (key (mixValue x a b c')) → (ma : ℚ) = c.norm * (x a).norm →
      (mb : ℚ) = c.norm * (x b).norm → (mc : ℚ) = c.norm * (x c').norm →
      Obstructed (ma * (mb + mc)) := by
    intro a b c' ma mb mc ho ea eb ec
    have hpos : 0 < mixValue x a b c' := mul_pos (norm_pos.mpr (h0 a))
      (add_pos (norm_pos.mpr (h0 b)) (norm_pos.mpr (h0 c')))
    have h1 := (obstructed_key_mul_sq (c := c.norm) hpos hlam.ne').mpr ho
    have h2 : c.norm ^ 2 * mixValue x a b c' = ((ma * (mb + mc) : ℕ) : ℚ) := by
      push_cast; rw [ea, eb, ec, mixValue]; ring
    rwa [h2, key_natCast] at h1
  have par := parity_two_odd ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (pos k₁) (pos k₂) (pos k₃)
    (by simpa only [← scaled_odd] using hodd) (obs o₁ k₁ k₂ k₃) (obs o₂ k₂ k₁ k₃)
    (obs o₃ k₃ k₁ k₂)
  have hsum : (x 0).norm + (x 1).norm + (x 2).norm = 1 := by
    have := hx; simp only [IsUnitVec, nrmSq, Fin.sum_univ_three] at this; exact this
  have hS : ((m₁ + m₂ + m₃ : ℕ) : ℚ) = c.norm := by
    push_cast; rw [k₁, k₂, k₃]; linear_combination c.norm * hsum
  rcases par with ⟨q₁, q₂, q₃⟩ | ⟨q₁, q₂, q₃⟩ | ⟨q₁, q₂, q₃⟩
  · exact odd_contra q₁ ((q₁.add_odd q₂).add q₃) (isIntQ_norm (hint 0)) (by rw [hS]; exact k₁)
  · exact odd_contra q₁ ((q₁.add_even q₂).add_odd q₃) (isIntQ_norm (hint 0)) (by rw [hS]; exact k₁)
  · exact odd_contra q₂ ((q₁.add_odd q₂).add_odd q₃ |> fun h => by
      simpa [Nat.even_add_one] using h) (isIntQ_norm (hint 1)) (by rw [hS]; exact k₂)

/-! ## Fold and Mix as explicit moves -/

theorem mix_steps {u : Fin 3 → GaussRat} (hu : IsUnitVec u) {a b c : Fin 3} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (ha : u a ≠ 0) {X Y Z : ℚ}
    (h : mixValue u a b c = X ^ 2 + Y ^ 2 + Z ^ 2) :
    ∃ w₁ w₂, Step Finset.univ u w₁ ∧ Step Finset.univ w₁ w₂ ∧ w₂ b = 0 := by
  have hN : (u a).norm ≠ 0 := norm_ne_zero.mpr ha
  set ρ : ℚ := X / (u a).norm
  set σ : GaussRat := (⟨Y, Z⟩ : GaussRat) / ((u a).norm : GaussRat)
  set w₁ := update (update u b ((ρ : GaussRat) * u a)) c (σ * u a)
  have s₁ : Step Finset.univ u w₁ := by
    refine step_update hu hbc (Finset.mem_univ _) (Finset.mem_univ _) ?_
    have hYZ : (⟨Y, Z⟩ : GaussRat).norm = Y ^ 2 + Z ^ 2 := norm_apply _
    rw [norm_mul, norm_mul, norm_ratCast, norm_div, norm_ratCast, hYZ]
    simp only [mixValue] at h
    have : (u b).norm + (u c).norm = (X ^ 2 + Y ^ 2 + Z ^ 2) / (u a).norm := by
      rw [← h]; field_simp
    rw [this]
    simp only [ρ]
    field_simp
    ring
  have e_a : w₁ a = u a := update_update_ne hab hac
  have e_b : w₁ b = (ρ : GaussRat) * u a := update_update_left hbc
  have s₂ : Step Finset.univ w₁ (update (update w₁ a (((ρ : GaussRat) + I) * u a)) b 0) := by
    refine step_update s₁.2.1 hab (Finset.mem_univ _) (Finset.mem_univ _) ?_
    rw [e_a, e_b, norm_zero, norm_mul, norm_mul, norm_ratCast]
    simp only [norm_apply, re_add, im_add, re_ratCast, im_ratCast, re_I, im_I]
    ring
  exact ⟨w₁, _, s₁, s₂, update_update_right⟩

/-- **Steering.**  An integral unit vector reaches `e₂` in at most three moves. -/
theorem steer (hL : Legendre) {x : Fin 3 → GaussRat} (hx : IsUnitVec x)
    (hint : ∀ i, IsInt (x i)) : ReachLe 3 x (e 2) := by
  by_cases hz : ∃ q, q ≠ 2 ∧ x q = 0
  · obtain ⟨q, hq, hxq⟩ := hz
    exact (ReachLe.step (final_move hx hq hxq) (.refl 0 _)).mono (by omega)
  push_neg at hz
  have h0 := hz 0 (by decide)
  have h1 := hz 1 (by decide)
  by_cases h2 : x 2 = 0
  · -- support `{0, 1}`: move to `e₁`, then to `e₂`
    have s : Step Finset.univ x (e 1) := by
      refine Step.of_agree hx (isUnitVec_single 1) (p := 0) (q := 1) (fun k hk0 hk1 => ?_)
        (Finset.mem_univ _) (Finset.mem_univ _)
      have : k = 2 := by fin_cases k <;> simp_all
      subst this; simp [h2]
    exact (ReachLe.step s (.step (final_move (isUnitVec_single 1) (q := 0) (by decide)
      (by simp)) (.refl 0 _))).mono (by omega)
  have hall : ∀ i, x i ≠ 0 := by
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  by_cases hf : ∃ p q, p ≠ q ∧ q ≠ 2 ∧ IsRatSumTwoSq ((x p).norm + (x q).norm)
  · -- Fold, putting the zero on a wire other than `2`
    obtain ⟨p, q, hpq, hq2, a, b, hab⟩ := hf
    have s : Step Finset.univ x (update (update x p ⟨a, b⟩) q 0) :=
      step_update hx hpq (Finset.mem_univ _) (Finset.mem_univ _)
        (by rw [norm_zero, norm_apply, hab]; simp)
    exact (ReachLe.step s (.step (final_move s.2.1 hq2 update_update_right)
      (.refl 0 _))).mono (by omega)
  -- Mix (its zero lands on wire `b ≠ 2`), then the last move
  have hmix : ∀ {a b c : Fin 3}, a ≠ b → a ≠ c → b ≠ c → b ≠ 2 →
      ¬ Obstructed (key (mixValue x a b c)) → ReachLe 3 x (e 2) := by
    intro a b c hab hac hbc hb2 ho
    have hpos : 0 < mixValue x a b c := mul_pos (norm_pos.mpr (hall a))
      (add_pos (norm_pos.mpr (hall b)) (norm_pos.mpr (hall c)))
    obtain ⟨X, Y, Z, h⟩ := exists_rat_three_sq hL hpos ho
    obtain ⟨w₁, w₂, s₁, s₂, hw⟩ := mix_steps hx hab hac hbc (hall a) h
    exact .step s₁ (.step s₂ (.step (final_move s₂.2.1 hb2 hw) (.refl 0 _)))
  by_cases o₁ : Obstructed (key (mixValue x 0 1 2))
  swap; · exact hmix (by decide) (by decide) (by decide) (by decide) o₁
  by_cases o₂ : Obstructed (key (mixValue x 1 0 2))
  swap; · exact hmix (by decide) (by decide) (by decide) (by decide) o₂
  by_cases o₃ : Obstructed (key (mixValue x 2 0 1))
  swap; · exact hmix (by decide) (by decide) (by decide) (by decide) o₃
  exact (no_halve hx hint hall o₁ o₂ o₃).elim

/-! ## From moves to gates -/

local notation "toC" => GaussRat.toComplex

open TwoLevel.Bridge

theorem exists_pair_superset (D : Finset (Fin 3)) (h : D.card ≤ 2) :
    ∃ p q : Fin 3, p ≠ q ∧ D ⊆ {p, q} := by
  obtain ⟨r, hr⟩ : ∃ r, r ∉ D := by
    by_contra hc
    push_neg at hc
    have : D = Finset.univ := Finset.eq_univ_of_forall hc
    rw [this] at h
    simp at h
  have hsub : ∀ k ∈ D, k ≠ r := fun k hk h => hr (h ▸ hk)
  fin_cases r
  · exact ⟨1, 2, by decide, fun k hk => by have := hsub k hk; fin_cases k <;> simp_all⟩
  · exact ⟨0, 2, by decide, fun k hk => by have := hsub k hk; fin_cases k <;> simp_all⟩
  · exact ⟨0, 1, by decide, fun k hk => by have := hsub k hk; fin_cases k <;> simp_all⟩

variable {γ : Type} (S : GateSys 3 γ) (wm : List γ → Matrix (Fin 3) (Fin 3) ℂ)
  (hnil : wm [] = 1) (hcons : ∀ g w, wm (g :: w) = wm w * S.mat g)
include hnil hcons

/-- One move is a unitary whose inverse is (at most) one gate. -/
theorem step_gate {x y : Fin 3 → GaussRat} (h : Step Finset.univ x y) :
    ∃ Q : Mat 3, Q ∈ unitaryGroup (Fin 3) GaussRat ∧ Q *ᵥ x = y ∧
      ∃ u : List γ, u.length ≤ 1 ∧ wm u = Qᴴ.map toC := by
  by_cases hxy : x = y
  · refine ⟨1, Submonoid.one_mem _, by rw [hxy, one_mulVec], [], by simp, ?_⟩
    rw [hnil, conjTranspose_one, Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨hx, hy, hc, -⟩ := h
  have hi := inner_self_eq_of_unit hx hy
  obtain ⟨p, q, hpq, hpqD⟩ := exists_pair_superset _ hc
  have hd : supp (y - x) ⊆ {p, q} := by rw [supp_sub_eq_diffSet]; exact hpqD
  have hd0 : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hμ : star (star (gateMu x y)) * star (gateMu x y) = 1 := by
    rw [star_star, mul_comm]; exact star_gateMu_mul_self hxy hi
  obtain ⟨g, hg, -⟩ := S.exists_map_gate hpq hd hd0 hμ (star_gateMu_ne_one hxy hi)
  refine ⟨gate x y, gate_mem_unitaryGroup hxy hi, gate_mulVec hxy hi, [g], by simp, ?_⟩
  rw [S.wm_single wm hnil hcons, hg, gate, quasiRefl_conjTranspose]

/-- `k` moves give a unitary `W` with `W x = y` whose inverse is a circuit of at most `k`
gates. -/
theorem reach_word {k : ℕ} {x y : Fin 3 → GaussRat} (h : ReachLe k x y) :
    ∃ W : Mat 3, W ∈ unitaryGroup (Fin 3) GaussRat ∧ W *ᵥ x = y ∧
      ∃ u : List γ, u.length ≤ k ∧ wm u = Wᴴ.map toC := by
  induction h with
  | refl k x =>
    refine ⟨1, Submonoid.one_mem _, one_mulVec _, [], by simp, ?_⟩
    rw [hnil, conjTranspose_one, Matrix.map_one _ (map_zero _) (map_one _)]
  | step hs _ ih =>
    obtain ⟨Q, hQ, hQx, uQ, hlQ, hwQ⟩ := step_gate S wm hnil hcons hs
    obtain ⟨W, hW, hWy, uW, hlW, hwW⟩ := ih
    refine ⟨W * Q, Submonoid.mul_mem _ hW hQ, by rw [← mulVec_mulVec, hQx, hWy], uW ++ uQ,
      by simp; omega, ?_⟩
    rw [S.wm_append wm hnil hcons, hwQ, hwW, ← Matrix.map_mul, conjTranspose_mul]

/-- **Short words.**  Every integral unitary on three wires is a circuit of at most `5`
gates. -/
theorem short_word (hL : Legendre) {a : Mat 3} (hU : a ∈ unitaryGroup (Fin 3) GaussRat)
    (ha : IsIntMat a) : ∃ u : List γ, u.length ≤ 5 ∧ wm u = a.map toC := by
  have hx : IsUnitVec (a *ᵥ e 2) := isUnitVec_unitary hU (isUnitVec_single 2)
  have hint : ∀ i, IsInt ((a *ᵥ e 2) i) := fun i => by rw [mulVec_e_apply]; exact ha i 2
  obtain ⟨W, hW, hWx, uW, hlW, hwW⟩ := reach_word S wm hnil hcons (steer hL hx hint)
  have hVU : W * a ∈ unitaryGroup (Fin 3) GaussRat := Submonoid.mul_mem _ hW hU
  have hfix : (W * a) *ᵥ e 2 = e 2 := by rw [← mulVec_mulVec, hWx]
  have hS := supportedOn_erase hVU (supportedOn_univ (W * a)) hfix
  obtain ⟨uV, hwV, -, hlV⟩ := S.dec_two wm hnil hcons hVU (by simp) hS
  refine ⟨uV ++ uW, by simp; omega, ?_⟩
  rw [S.wm_append wm hnil hcons, hwW, hwV, ← Matrix.map_mul, ← Matrix.mul_assoc,
    unitary_ct_mul hW, Matrix.one_mul]

end TwoLevel.ThreeWire
