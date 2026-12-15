import LeanProofs.Paper.Synthesis
import LeanProofs.Relations.KeyPush

/-!
# §5 Four wires fixing a vector

Paper §5: a circuit on `q, r, r₁, r₂` that fixes `v = c e_t + a e_q + b e_r` has the matrix of a
product of circuits, each fixing `v` and on `r₁, r₂`, on `q, r, r₂` or on `q, r, r₁`
(**Theorem 5.17**, `VSetup.gen`).

The section follows the paper:

* Definition 5.1 (virtual wires) `vd`, `vz`; Definition 5.2 (the vector `v`) `VSetup`;
* Definition 5.3 (`v`-boxes) `VSetup.IsVBox`; Definition 5.4 (`v`-decomposable)
  `VSetup.Basic`, `VSetup.Decomp`;
* Lemma 5.5 (`v`-boxes act on `z_v, r₁, r₂`) `VSetup.lem_E`;
* Lemma 5.7 (the three shapes) `VSetup.thin`;
* Definition 5.8 (`v`-anchored) `VSetup.Anchored`; Lemma 5.9 (anchoring spreads) `VSetup.free1`;
* Definition 5.10 / Lemma 5.11 (pivoted reflection) `VSetup.hop`;
* Lemma 5.12 (anchored by orthogonality) `VSetup.free3`;
* Lemma 5.13 (equal weights) `VSetup.equal`;
* Definition 5.15 / Lemma 5.16 (a `v`-bridge suffices) `VSetup.twohops`;
* Lemma 5.17 (a `v`-bridge exists) `VSetup.bridge`;
* Proposition 5.18 (every `v`-box is `v`-decomposable) `VSetup.cert`;
* Theorem 5.19 (four-wire circuits fixing `v`) `VSetup.gen`.

Vectors "on `z_v, r₁, r₂`" are the vectors on `q, r, r₁, r₂` orthogonal to `d_v` (`VSetup.OnV`).
-/

namespace Paper

open GaussRat Matrix Function

variable {n : ℕ}

/-! ## Virtual wires (Definition 5.1) -/

section Virtual

/-- The virtual wire `d = α e_j + β e_k`. -/
def vd (j k : Fin n) (α β : K) : Fin n → K := Pi.single j α + Pi.single k β

/-- Its partner `z = -β̄ e_j + ᾱ e_k`. -/
def vz (j k : Fin n) (α β : K) : Fin n → K := Pi.single j (-star β) + Pi.single k (star α)

variable {i j k : Fin n} {α β : K}

theorem inner_vd_left (x : Fin n → K) : inner (vd j k α β) x = star α * x j + star β * x k :=
  inner_pair_left _ _ _

theorem inner_vz_left (x : Fin n → K) : inner (vz j k α β) x = -β * x j + α * x k := by
  rw [vz, inner_pair_left]; simp only [star_neg, star_star]

theorem vd_apply_of_ne (hj : i ≠ j) (hk : i ≠ k) : vd j k α β i = 0 := by
  simp [vd, Pi.single_apply, hj, hk]

theorem vz_apply_of_ne (hj : i ≠ j) (hk : i ≠ k) : vz j k α β i = 0 := by
  simp [vz, Pi.single_apply, hj, hk]

theorem vd_apply_left (hjk : j ≠ k) : vd j k α β j = α := by simp [vd, Pi.single_apply, hjk]
theorem vd_apply_right (hjk : j ≠ k) : vd j k α β k = β := by
  simp [vd, Pi.single_apply, hjk.symm]
theorem vz_apply_left (hjk : j ≠ k) : vz j k α β j = -star β := by
  simp [vz, Pi.single_apply, hjk]
theorem vz_apply_right (hjk : j ≠ k) : vz j k α β k = star α := by
  simp [vz, Pi.single_apply, hjk.symm]

theorem supp_vd : supp (vd j k α β) ⊆ {j, k} :=
  supp_subset_of fun _ hi => vd_apply_of_ne (fun h => hi (by simp [h]))
    (fun h => hi (by simp [h]))

theorem supp_vz : supp (vz j k α β) ⊆ {j, k} :=
  supp_subset_of fun _ hi => vz_apply_of_ne (fun h => hi (by simp [h]))
    (fun h => hi (by simp [h]))

/-- `d ⊥ z`. -/
theorem inner_vd_vz (hjk : j ≠ k) : inner (vd j k α β) (vz j k α β) = 0 := by
  rw [inner_vd_left, vz_apply_left hjk, vz_apply_right hjk]; ring

/-- `‖d‖² = ‖α‖² + ‖β‖²`. -/
theorem inner_vd_vd (hjk : j ≠ k) :
    inner (vd j k α β) (vd j k α β) = ((α.norm + β.norm : ℚ) : K) := by
  rw [inner_vd_left, vd_apply_left hjk, vd_apply_right hjk, star_mul_eq, star_mul_eq]
  push_cast; ring

/-- `‖z‖² = ‖α‖² + ‖β‖²`. -/
theorem inner_vz_vz (hjk : j ≠ k) :
    inner (vz j k α β) (vz j k α β) = ((α.norm + β.norm : ℚ) : K) := by
  rw [inner_vz_left, vz_apply_left hjk, vz_apply_right hjk, neg_mul_neg, mul_star_eq,
    mul_star_eq]
  push_cast; ring

end Virtual

/-- A scalar `(q : K)` is self-conjugate. -/
theorem star_ratCast' (q : ℚ) : star (q : K) = q := by ext <;> simp

/-! ## The setup (Definition 5.2) -/

/-- **Definition 5.2 (the vector `v`).**  Distinct wires `t, q, r, r₁, r₂` and
`v = c e_t + a e_q + b e_r` a unit with `‖c‖ < 1`. -/
structure VSetup (n : ℕ) where
  t : Fin n
  q : Fin n
  r : Fin n
  r₁ : Fin n
  r₂ : Fin n
  c : K
  a : K
  b : K
  hqr : q ≠ r
  hq₁ : q ≠ r₁
  hq₂ : q ≠ r₂
  hr₁ : r ≠ r₁
  hr₂ : r ≠ r₂
  h₁₂ : r₁ ≠ r₂
  htq : t ≠ q
  htr : t ≠ r
  ht₁ : t ≠ r₁
  ht₂ : t ≠ r₂
  hunit : c.norm + a.norm + b.norm = 1
  hc : c.norm < 1

namespace VSetup

variable (D : VSetup n)

/-- The four wires `q, r, r₁, r₂`. -/
def Q : Finset (Fin n) := {D.q, D.r, D.r₁, D.r₂}

/-- `m_v = 1 - ‖c‖² = ‖a‖² + ‖b‖²`. -/
def m : ℚ := D.a.norm + D.b.norm

/-- `d_v = a e_q + b e_r`. -/
def d : Fin n → K := vd D.q D.r D.a D.b
/-- `z_v = -b̄ e_q + ā e_r`. -/
def z : Fin n → K := vz D.q D.r D.a D.b
/-- `p_v = a e_{r₁} + b e_{r₂}`. -/
def p : Fin n → K := vd D.r₁ D.r₂ D.a D.b
/-- `s_v = -b̄ e_{r₁} + ā e_{r₂}`. -/
def s : Fin n → K := vz D.r₁ D.r₂ D.a D.b

/-- `v = c e_t + d_v`. -/
def v : Fin n → K := Pi.single D.t D.c + D.d

theorem m_pos : 0 < D.m := by have := D.hunit; have := D.hc; unfold m; linarith

theorem m_eq : D.m = 1 - D.c.norm := by unfold m; linarith [D.hunit]

theorem m_ne : (D.m : K) ≠ 0 := Rat.cast_ne_zero.mpr D.m_pos.ne'

theorem q_mem : D.q ∈ D.Q := by simp [Q]
theorem r_mem : D.r ∈ D.Q := by simp [Q]
theorem r₁_mem : D.r₁ ∈ D.Q := by simp [Q]
theorem r₂_mem : D.r₂ ∈ D.Q := by simp [Q]
theorem t_not_Q : D.t ∉ D.Q := by simp [Q, D.htq, D.htr, D.ht₁, D.ht₂]

theorem ne_of_not_Q {k : Fin n} (hk : k ∉ D.Q) :
    k ≠ D.q ∧ k ≠ D.r ∧ k ≠ D.r₁ ∧ k ≠ D.r₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp [Q] at hk

theorem supp_d : supp D.d ⊆ D.Q := supp_vd.trans (by intro k; simp [Q]; tauto)
theorem supp_z : supp D.z ⊆ D.Q := supp_vz.trans (by intro k; simp [Q]; tauto)
theorem supp_p : supp D.p ⊆ D.Q := supp_vd.trans (by intro k; simp [Q]; tauto)
theorem supp_s : supp D.s ⊆ D.Q := supp_vz.trans (by intro k; simp [Q]; tauto)

theorem inner_d_left (x : Fin n → K) : inner D.d x = star D.a * x D.q + star D.b * x D.r :=
  inner_vd_left x
theorem inner_z_left (x : Fin n → K) : inner D.z x = -D.b * x D.q + D.a * x D.r :=
  inner_vz_left x
theorem inner_p_left (x : Fin n → K) : inner D.p x = star D.a * x D.r₁ + star D.b * x D.r₂ :=
  inner_vd_left x
theorem inner_s_left (x : Fin n → K) : inner D.s x = -D.b * x D.r₁ + D.a * x D.r₂ :=
  inner_vz_left x

theorem inner_d_d : inner D.d D.d = D.m := inner_vd_vd D.hqr
theorem inner_z_z : inner D.z D.z = D.m := inner_vz_vz D.hqr
theorem inner_p_p : inner D.p D.p = D.m := inner_vd_vd D.h₁₂
theorem inner_s_s : inner D.s D.s = D.m := inner_vz_vz D.h₁₂
theorem inner_d_z : inner D.d D.z = 0 := inner_vd_vz D.hqr
theorem inner_p_s : inner D.p D.s = 0 := inner_vd_vz D.h₁₂

theorem d_r₁ : D.d D.r₁ = 0 := vd_apply_of_ne D.hq₁.symm D.hr₁.symm
theorem d_r₂ : D.d D.r₂ = 0 := vd_apply_of_ne D.hq₂.symm D.hr₂.symm
theorem z_r₁ : D.z D.r₁ = 0 := vz_apply_of_ne D.hq₁.symm D.hr₁.symm
theorem z_r₂ : D.z D.r₂ = 0 := vz_apply_of_ne D.hq₂.symm D.hr₂.symm
theorem p_q : D.p D.q = 0 := vd_apply_of_ne D.hq₁ D.hq₂
theorem p_r : D.p D.r = 0 := vd_apply_of_ne D.hr₁ D.hr₂
theorem s_q : D.s D.q = 0 := vz_apply_of_ne D.hq₁ D.hq₂
theorem s_r : D.s D.r = 0 := vz_apply_of_ne D.hr₁ D.hr₂

theorem inner_z_p : inner D.z D.p = 0 := by rw [inner_z_left, D.p_q, D.p_r]; ring
theorem inner_z_s : inner D.z D.s = 0 := by rw [inner_z_left, D.s_q, D.s_r]; ring
theorem inner_p_z : inner D.p D.z = 0 := by rw [inner_p_left, D.z_r₁, D.z_r₂]; ring
theorem inner_s_z : inner D.s D.z = 0 := by rw [inner_s_left, D.z_r₁, D.z_r₂]; ring
theorem inner_s_p : inner D.s D.p = 0 := by rw [← star_inner, inner_p_s, star_zero]

/-! ### Vectors on `z_v, r₁, r₂` -/

/-- `x` is a vector on `z_v, r₁, r₂`: on `q, r, r₁, r₂` and orthogonal to `d_v`. -/
def OnV (x : Fin n → K) : Prop := supp x ⊆ D.Q ∧ inner D.d x = 0

variable {D}

theorem OnV.apply_of_not_mem {x : Fin n → K} (hx : D.OnV x) {k : Fin n} (hk : k ∉ D.Q) :
    x k = 0 := eq_zero_of_not_mem_supp hx.1 hk

theorem OnV.add {x y : Fin n → K} (hx : D.OnV x) (hy : D.OnV y) : D.OnV (x + y) :=
  ⟨supp_subset_of fun k hk => by simp [hx.apply_of_not_mem hk, hy.apply_of_not_mem hk],
    by rw [GaussRat.inner_add_right, hx.2, hy.2, add_zero]⟩

theorem OnV.smul {x : Fin n → K} (hx : D.OnV x) (c : K) : D.OnV (c • x) :=
  ⟨supp_subset_of fun k hk => by simp [hx.apply_of_not_mem hk],
    by rw [GaussRat.inner_smul_right, hx.2, mul_zero]⟩

theorem OnV.sub {x y : Fin n → K} (hx : D.OnV x) (hy : D.OnV y) : D.OnV (x - y) := by
  rw [sub_eq_add_neg, ← neg_one_smul K y]; exact hx.add (hy.smul _)

variable (D)

theorem onV_z : D.OnV D.z := ⟨D.supp_z, D.inner_d_z⟩
theorem onV_p : D.OnV D.p := ⟨D.supp_p, by rw [inner_d_left, D.p_q, D.p_r]; ring⟩
theorem onV_s : D.OnV D.s := ⟨D.supp_s, by rw [inner_d_left, D.s_q, D.s_r]; ring⟩

theorem onV_single₁ (c : K) : D.OnV (Pi.single D.r₁ c) :=
  ⟨(supp_single_subset _ _).trans (by simp [D.r₁_mem]),
    by rw [inner_d_left]; simp [Pi.single_apply, D.hq₁, D.hr₁]⟩

theorem onV_single₂ (c : K) : D.OnV (Pi.single D.r₂ c) :=
  ⟨(supp_single_subset _ _).trans (by simp [D.r₂_mem]),
    by rw [inner_d_left]; simp [Pi.single_apply, D.hq₂, D.hr₂]⟩

theorem m_cast : (D.m : K) = star D.a * D.a + star D.b * D.b := by
  rw [m, star_mul_eq, star_mul_eq]; push_cast; ring

variable {D}

/-- Coordinates on `z_v, r₁, r₂`: `x = (⟨z_v|x⟩/m_v) z_v + x_{r₁} e_{r₁} + x_{r₂} e_{r₂}`. -/
theorem OnV.repr {x : Fin n → K} (hx : D.OnV x) :
    x = (inner D.z x / D.m) • D.z + Pi.single D.r₁ (x D.r₁) + Pi.single D.r₂ (x D.r₂) := by
  have h := hx.2
  rw [inner_d_left] at h
  have hm := D.m_ne
  have hmc := D.m_cast
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hkq : k = D.q
  · subst hkq
    rw [inner_z_left, show D.z D.q = -star D.b from vz_apply_left D.hqr]
    simp only [Pi.single_apply, D.hq₁, D.hq₂, if_false, add_zero]
    field_simp
    rw [hmc]
    linear_combination D.a * h
  by_cases hkr : k = D.r
  · subst hkr
    rw [inner_z_left, show D.z D.r = star D.a from vz_apply_right D.hqr]
    simp only [Pi.single_apply, D.hr₁, D.hr₂, if_false, add_zero]
    field_simp
    rw [hmc]
    linear_combination D.b * h
  by_cases hk₁ : k = D.r₁
  · subst hk₁
    simp [D.z_r₁, Pi.single_apply, D.h₁₂]
  by_cases hk₂ : k = D.r₂
  · subst hk₂
    simp [D.z_r₂, Pi.single_apply, D.h₁₂.symm]
  have hkQ : k ∉ D.Q := by simp [Q, hkq, hkr, hk₁, hk₂]
  simp [hx.apply_of_not_mem hkQ, vz_apply_of_ne hkq hkr, z, Pi.single_apply, hk₁, hk₂]

/-- A vector orthogonal to `d_v` and `z_v` vanishes on `q, r`. -/
theorem apply_qr_of_perp {x : Fin n → K} (hd : inner D.d x = 0) (hz : inner D.z x = 0) :
    x D.q = 0 ∧ x D.r = 0 := by
  rw [inner_d_left] at hd
  rw [inner_z_left] at hz
  have h1 : (D.m : K) * x D.q = 0 := by
    rw [D.m_cast]; linear_combination D.a * hd - star D.b * hz
  have h2 : (D.m : K) * x D.r = 0 := by
    rw [D.m_cast]; linear_combination D.b * hd + star D.a * hz
  exact ⟨(mul_eq_zero.mp h1).resolve_left D.m_ne, (mul_eq_zero.mp h2).resolve_left D.m_ne⟩

/-- A vector on `z_v, r₁, r₂` orthogonal to `z_v` is on `r₁, r₂`. -/
theorem OnV.eq_of_perp_z {x : Fin n → K} (hx : D.OnV x) (hz : inner D.z x = 0) :
    x = Pi.single D.r₁ (x D.r₁) + Pi.single D.r₂ (x D.r₂) := by
  conv_lhs => rw [hx.repr, hz, zero_div, zero_smul, zero_add]

/-- The inner product with a vector on `z_v, r₁, r₂`, in coordinates. -/
theorem OnV.inner_left {x : Fin n → K} (hx : D.OnV x) (y : Fin n → K) :
    inner x y = star (inner D.z x / D.m) * inner D.z y + star (x D.r₁) * y D.r₁ +
      star (x D.r₂) * y D.r₂ := by
  conv_lhs => rw [hx.repr]
  rw [GaussRat.inner_add_left, GaussRat.inner_add_left, GaussRat.inner_smul_left, inner_single_left, inner_single_left]

/-- A vector on `z_v, r₁, r₂` is orthogonal to `v`. -/
theorem OnV.inner_v {x : Fin n → K} (hx : D.OnV x) : inner x D.v = 0 := by
  rw [v, GaussRat.inner_add_right, ← star_inner D.d, hx.2, star_zero, add_zero, ← star_inner,
    inner_single_left, hx.apply_of_not_mem D.t_not_Q, mul_zero, star_zero]

/-! ## `v`-boxes and `v`-decomposable matrices (Definitions 5.3, 5.4) -/

variable (D)

/-- **Definition 5.3 (`v`-box).**  The matrix of a circuit on `q, r, r₁, r₂` that fixes `v`. -/
def IsVBox (M : Mat n) : Prop := (∃ w : Circuit n, w.On D.Q ∧ ⟦w⟧ = M) ∧ M *ᵥ D.v = D.v

/-- A `v`-box fixing one of `z_v`, `e_{r₁}`, `e_{r₂}`. -/
def Basic (M : Mat n) : Prop :=
  D.IsVBox M ∧ (M *ᵥ D.z = D.z ∨ M *ᵥ e D.r₁ = e D.r₁ ∨ M *ᵥ e D.r₂ = e D.r₂)

/-- **Definition 5.4 (`v`-decomposable).**  The matrix of a product of `v`-boxes, each fixing one
of `z_v`, `e_{r₁}`, `e_{r₂}`. -/
def Decomp (M : Mat n) : Prop := ∃ l : List (Mat n), (∀ G ∈ l, D.Basic G) ∧ l.prod = M

variable {D}

theorem isVBox_iff {M : Mat n} :
    D.IsVBox M ↔ M ∈ unitaryGroup (Fin n) K ∧ SupportedOn M D.Q ∧ M *ᵥ D.v = D.v := by
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hv⟩; exact ⟨Circuit.mat_mem w, hw.supportedOn, hv⟩
  · rintro ⟨hU, hS, hv⟩; exact ⟨synthesis hU hS, hv⟩

theorem IsVBox.mem {M : Mat n} (h : D.IsVBox M) : M ∈ unitaryGroup (Fin n) K :=
  (isVBox_iff.mp h).1

theorem IsVBox.supportedOn {M : Mat n} (h : D.IsVBox M) : SupportedOn M D.Q :=
  (isVBox_iff.mp h).2.1

theorem IsVBox.one : D.IsVBox 1 := ⟨⟨[], Circuit.On.nil, rfl⟩, one_mulVec _⟩

theorem IsVBox.mul {M M' : Mat n} (h : D.IsVBox M) (h' : D.IsVBox M') : D.IsVBox (M * M') := by
  obtain ⟨⟨w, hw, rfl⟩, hv⟩ := h
  obtain ⟨⟨w', hw', rfl⟩, hv'⟩ := h'
  exact ⟨⟨w' ++ w, hw'.append hw, Circuit.mat_append _ _⟩, by rw [← mulVec_mulVec, hv', hv]⟩

theorem IsVBox.ct {M : Mat n} (h : D.IsVBox M) : D.IsVBox Mᴴ := by
  obtain ⟨⟨w, hw, rfl⟩, hv⟩ := h
  exact ⟨⟨w.inv, hw.inv, Circuit.mat_inv w⟩, ct_mulVec_of_mulVec (Circuit.mat_mem w) hv⟩

/-- **Lemma 5.5 (`v`-boxes act on `z_v, r₁, r₂`).**  A circuit `w` on `q, r, r₁, r₂` is a
`v`-box iff `⟦w⟧` fixes `e_t` and `d_v` (and then it keeps the vectors on `z_v, r₁, r₂`). -/
theorem lem_E {w : Circuit n} (hw : w.On D.Q) :
    ⟦w⟧ *ᵥ D.v = D.v ↔ ⟦w⟧ *ᵥ e D.t = e D.t ∧ ⟦w⟧ *ᵥ D.d = D.d := by
  have ht : ⟦w⟧ *ᵥ Pi.single D.t D.c = Pi.single D.t D.c :=
    hw.supportedOn.mulVec_single D.t_not_Q _
  constructor
  · intro hv
    refine ⟨hw.supportedOn.mulVec_single D.t_not_Q _, ?_⟩
    rw [v, mulVec_add, ht] at hv
    exact add_left_cancel hv
  · rintro ⟨-, hd⟩
    rw [v, mulVec_add, ht, hd]

theorem IsVBox.fix_d {M : Mat n} (h : D.IsVBox M) : M *ᵥ D.d = D.d := by
  obtain ⟨⟨w, hw, rfl⟩, hv⟩ := h
  exact ((lem_E hw).mp hv).2

/-- Lemma 5.5, second half: a `v`-box keeps the vectors on `z_v, r₁, r₂`. -/
theorem IsVBox.onV {M : Mat n} (h : D.IsVBox M) {x : Fin n → K} (hx : D.OnV x) :
    D.OnV (M *ᵥ x) := by
  refine ⟨supp_mulVec_subset h.supportedOn hx.1, ?_⟩
  rw [inner_mulVec_right, ct_mulVec_of_mulVec h.mem h.fix_d, hx.2]

theorem Basic.isVBox {M : Mat n} (h : D.Basic M) : D.IsVBox M := h.1

theorem Basic.ct {M : Mat n} (h : D.Basic M) : D.Basic Mᴴ :=
  ⟨h.1.ct, by
    rcases h.2 with h2 | h2 | h2
    · exact Or.inl (ct_mulVec_of_mulVec h.1.mem h2)
    · exact Or.inr (Or.inl (ct_mulVec_of_mulVec h.1.mem h2))
    · exact Or.inr (Or.inr (ct_mulVec_of_mulVec h.1.mem h2))⟩

theorem Decomp.one : D.Decomp 1 := ⟨[], by simp, rfl⟩

theorem Decomp.of_basic {M : Mat n} (h : D.Basic M) : D.Decomp M :=
  ⟨[M], by simpa using h, by simp⟩

theorem Decomp.mul {M M' : Mat n} (h : D.Decomp M) (h' : D.Decomp M') : D.Decomp (M * M') := by
  obtain ⟨l, hl, rfl⟩ := h
  obtain ⟨l', hl', rfl⟩ := h'
  refine ⟨l ++ l', fun G hG => ?_, List.prod_append⟩
  rcases List.mem_append.mp hG with hG | hG
  · exact hl G hG
  · exact hl' G hG

theorem Decomp.isVBox {M : Mat n} (h : D.Decomp M) : D.IsVBox M := by
  obtain ⟨l, hl, rfl⟩ := h
  induction l with
  | nil => exact IsVBox.one
  | cons G l ih =>
    rw [List.prod_cons]
    exact (hl G (List.mem_cons_self ..)).1.mul (ih fun G' hG' => hl G' (List.mem_cons_of_mem _ hG'))

theorem Decomp.ct {M : Mat n} (h : D.Decomp M) : D.Decomp Mᴴ := by
  obtain ⟨l, hl, rfl⟩ := h
  induction l with
  | nil => simpa using (Decomp.one (D := D))
  | cons G l ih =>
    rw [List.prod_cons, conjTranspose_mul]
    exact (ih fun G' hG' => hl G' (List.mem_cons_of_mem _ hG')).mul
      (Decomp.of_basic (hl G (List.mem_cons_self ..)).ct)

/-! ## The three shapes (Lemma 5.7) -/

/-- **Lemma 5.7 (the three shapes).**  A `v`-box fixing `z_v` has the matrix of a circuit on
`r₁, r₂`; one fixing `e_{r₁}`, of a circuit on `q, r, r₂`; one fixing `e_{r₂}`, of a circuit on
`q, r, r₁`. -/
theorem thin {M : Mat n} (h : D.Basic M) :
    ∃ u : Circuit n, ⟦u⟧ = M ∧
      (u.On {D.r₁, D.r₂} ∨ u.On {D.q, D.r, D.r₂} ∨ u.On {D.q, D.r, D.r₁}) := by
  obtain ⟨⟨⟨w, hw, rfl⟩, hv⟩, hfix⟩ := h
  rcases hfix with hz | h₁ | h₂
  · -- fixes `d_v, z_v`, so `e_q, e_r`: strip twice
    have hd := ((lem_E hw).mp hv).2
    have hab : D.a.norm + D.b.norm ≠ 0 := D.m_pos.ne'
    obtain ⟨hq, hr⟩ := fixes_basis_of_fixes_plane D.hqr hab hd hz
    obtain ⟨w₁, hw₁, hm₁⟩ := strip hw hq
    obtain ⟨w₂, hw₂, hm₂⟩ := strip hw₁ (show ⟦w₁⟧ *ᵥ e D.r = e D.r by rw [hm₁]; exact hr)
    refine ⟨w₂, hm₂.trans hm₁, Or.inl (hw₂.mono ?_)⟩
    intro k hk
    simp only [Q, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hk ⊢
    tauto
  · obtain ⟨w₁, hw₁, hm₁⟩ := strip hw h₁
    refine ⟨w₁, hm₁, Or.inr (Or.inl (hw₁.mono ?_))⟩
    intro k hk
    simp only [Q, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hk ⊢
    tauto
  · obtain ⟨w₁, hw₁, hm₁⟩ := strip hw h₂
    refine ⟨w₁, hm₁, Or.inr (Or.inr (hw₁.mono ?_))⟩
    intro k hk
    simp only [Q, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hk ⊢
    tauto

/-! ## `v`-anchored vectors (Definition 5.8, Lemma 5.9) -/

variable (D)

/-- **Definition 5.8 (`v`-anchored).**  A nonzero vector on `z_v, r₁, r₂` such that every
`v`-box fixing it is `v`-decomposable. -/
def Anchored (x : Fin n → K) : Prop :=
  D.OnV x ∧ x ≠ 0 ∧ ∀ M, D.IsVBox M → M *ᵥ x = x → D.Decomp M

variable {D}

theorem single_ne_zero {k : Fin n} {c : K} (hc : c ≠ 0) : (Pi.single k c : Fin n → K) ≠ 0 :=
  fun h => hc (by simpa using congrFun h k)

theorem z_ne_zero : D.z ≠ 0 := fun h => by
  have := D.inner_z_z; rw [h, GaussRat.inner_zero_left] at this; exact D.m_ne this.symm

/-- **Lemma 5.9 (anchoring spreads).**  `z_v`, `e_{r₁}`, `e_{r₂}` are `v`-anchored; if `x` is,
so are `λ x` (`λ ≠ 0`) and `⟦w⟧ x` for every `v`-decomposable `w`. -/
theorem free1 :
    D.Anchored D.z ∧ D.Anchored (e D.r₁) ∧ D.Anchored (e D.r₂) ∧
    (∀ x, D.Anchored x → ∀ lam : K, lam ≠ 0 → D.Anchored (lam • x)) ∧
    (∀ x, D.Anchored x → ∀ W, D.Decomp W → D.Anchored (W *ᵥ x)) := by
  refine ⟨⟨D.onV_z, z_ne_zero, fun M hM hx => Decomp.of_basic ⟨hM, Or.inl hx⟩⟩,
    ⟨D.onV_single₁ 1, single_ne_zero one_ne_zero,
      fun M hM hx => Decomp.of_basic ⟨hM, Or.inr (Or.inl hx)⟩⟩,
    ⟨D.onV_single₂ 1, single_ne_zero one_ne_zero,
      fun M hM hx => Decomp.of_basic ⟨hM, Or.inr (Or.inr hx)⟩⟩, ?_, ?_⟩
  · rintro x ⟨hx, hx0, hxa⟩ lam hlam
    refine ⟨hx.smul lam, smul_ne_zero hlam hx0, fun M hM hfix => hxa M hM ?_⟩
    rw [mulVec_smul] at hfix
    exact smul_right_injective _ hlam hfix
  · rintro x ⟨hx, hx0, hxa⟩ W hW
    have hWv := hW.isVBox
    refine ⟨hWv.onV hx, fun h0 => hx0 ?_, fun M hM hfix => ?_⟩
    · exact (ct_mulVec_of_mulVec hWv.mem h0).symm.trans (mulVec_zero _)
    · -- `Wᴴ M W` fixes `x`, so is decomposable; `M = W (Wᴴ M W) Wᴴ`
      have h1 : D.Decomp (Wᴴ * M * W) := hxa _ (hWv.ct.mul hM |>.mul hWv) (by
        rw [← mulVec_mulVec, ← mulVec_mulVec, hfix, mulVec_mulVec, unitary_ct_mul hWv.mem,
          one_mulVec])
      have h2 : M = W * (Wᴴ * M * W) * Wᴴ := by
        rw [show W * (Wᴴ * M * W) * Wᴴ = (W * Wᴴ) * M * (W * Wᴴ) by
          simp only [Matrix.mul_assoc], unitary_mul_ct hWv.mem, Matrix.one_mul, Matrix.mul_one]
      rw [h2]
      exact (hW.mul h1).mul hW.ct

theorem Anchored.smul {x : Fin n → K} (hx : D.Anchored x) {lam : K} (hlam : lam ≠ 0) :
    D.Anchored (lam • x) := free1.2.2.2.1 x hx lam hlam

theorem Anchored.image {x : Fin n → K} (hx : D.Anchored x) {W : Mat n} (hW : D.Decomp W) :
    D.Anchored (W *ᵥ x) := free1.2.2.2.2 x hx W hW

/-! ## Pivoted reflections (Definition 5.10, Lemma 5.11) -/

/-- `h_{x→x'}` between vectors on `z_v, r₁, r₂` of equal norm is a `v`-box. -/
theorem isVBox_h {x x' : Fin n → K} (hx : D.OnV x) (hx' : D.OnV x')
    (hn : nrmSq x = nrmSq x') : D.IsVBox (h x x') := by
  refine isVBox_iff.mpr ⟨reflect_mem hn, (reflect_supportedOn x x').mono ?_, reflect_fixes ?_⟩
  · intro k hk
    by_contra hkQ
    simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact hk (by rw [hx.apply_of_not_mem hkQ, hx'.apply_of_not_mem hkQ])
  · exact (hx'.sub hx).inner_v

/-- **Definition 5.10 / Lemma 5.11 (pivoted reflection).**  If `ℓ` is a `v`-anchored pivot for
`x → x'` (`ℓ ⊥ x, x'`), then `h_{x→x'}` is `v`-decomposable and sends `x` to `x'`. -/
theorem hop {l x x' : Fin n → K} (hl : D.Anchored l) (hx : D.OnV x) (hx' : D.OnV x')
    (hn : nrmSq x = nrmSq x') (h₁ : inner l x = 0) (h₂ : inner l x' = 0) :
    D.Decomp (h x x') ∧ h x x' *ᵥ x = x' := by
  refine ⟨hl.2.2 _ (isVBox_h hx hx' hn) (reflect_fixes ?_), reflect_mulVec hn⟩
  rw [← star_inner, GaussRat.inner_sub_right, h₁, h₂, sub_zero, star_zero]

/-- **Lemma 5.12 (anchored by orthogonality).**  If `W` is `v`-decomposable and `ℓ ≠ 0` on
`z_v, r₁, r₂` has `ℓ ⊥ W z_v` and `‖ℓ‖² ∈ NN`, then `ℓ` is `v`-anchored. -/
theorem free3 {W : Mat n} (hW : D.Decomp W) {l : Fin n → K} (hl : D.OnV l) (hl0 : l ≠ 0)
    (hperp : inner l (W *ᵥ D.z) = 0) (hN : nrmSq l ∈ NN) : D.Anchored l := by
  have hWv := hW.isVBox
  set l' := Wᴴ *ᵥ l with hl'
  have hl'v : D.OnV l' := hWv.ct.onV hl
  have hl'z : inner D.z l' = 0 := by
    rw [hl', inner_mulVec_right, conjTranspose_conjTranspose, ← star_inner, hperp, star_zero]
  have hl'eq := hl'v.eq_of_perp_z hl'z
  have hn' : nrmSq l' = nrmSq l := nrmSq_eq_of_inner (inner_unitary hWv.ct.mem l l)
  obtain ⟨μ, hμ⟩ := hN
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [GaussRat.norm_zero] at hμ
    exact hl0 (nrmSq_eq_zero.mp hμ.symm)
  -- `h_{μ e_{r₁} → ℓ'}` with pivot `z_v`
  have hx0 : D.OnV (Pi.single D.r₁ μ) := D.onV_single₁ μ
  have hn0 : nrmSq (Pi.single D.r₁ μ) = nrmSq l' := by rw [nrmSq_single, hn', hμ]
  have hz0 : inner D.z (Pi.single D.r₁ μ) = 0 := by
    rw [inner_z_left]; simp [Pi.single_apply, D.hq₁, D.hr₁]
  obtain ⟨hdec, hmap⟩ := hop free1.1 hx0 hl'v hn0 hz0 hl'z
  have ha0 : D.Anchored (Pi.single D.r₁ μ) := by
    have := free1.2.1.smul hμ0 (D := D)
    rwa [show μ • e D.r₁ = Pi.single D.r₁ μ by
      funext k; by_cases hk : k = D.r₁ <;> simp [hk]] at this
  have ha1 := (ha0.image hdec).image hW
  rwa [hmap, hl', mulVec_mulVec, unitary_mul_ct hWv.mem, one_mulVec] at ha1

/-! ## Equal weights (Lemma 5.13) -/

section Equal

variable {b : Fin 3 → Fin n → K} {μ : ℚ}

/-- The coordinates of a vector on `z_v, r₁, r₂`. -/
noncomputable def coord (D : VSetup n) (x : Fin n → K) : Fin 3 → K :=
  ![inner D.z x / D.m, x D.r₁, x D.r₂]

/-- An orthogonal family of three vectors on `z_v, r₁, r₂` with equal nonzero weights spans:
a vector on `z_v, r₁, r₂` orthogonal to all of them is `0`. -/
theorem eq_zero_of_perp (hb : ∀ j, D.OnV (b j))
    (horth : ∀ j k, inner (b j) (b k) = if j = k then (μ : K) else 0) (hμ : (μ : K) ≠ 0)
    {y : Fin n → K} (hy : D.OnV y) (hperp : ∀ j, inner (b j) y = 0) : y = 0 := by
  set C : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j => coord D (b j) i
  set g : Fin 3 → K := ![(D.m : K), 1, 1]
  set A : Matrix (Fin 3) (Fin 3) K := Cᴴ * diagonal g with hAdef
  have hA : ∀ x, A *ᵥ coord D x = fun j => inner (b j) x := by
    intro x
    funext j
    rw [(hb j).inner_left x, hAdef, ← mulVec_mulVec]
    simp only [mulVec, dotProduct, Fin.sum_univ_three, conjTranspose_apply, C, Matrix.of_apply,
      diagonal_apply, g, coord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, mul_div_cancel₀ _ D.m_ne, one_mul]
  have hAC : A * C = (μ : K) • 1 := by
    refine Matrix.ext fun j k => ?_
    have := congrFun (hA (b k)) j
    simp only [mulVec, dotProduct] at this
    rw [Matrix.mul_apply]
    simp only [C, Matrix.of_apply]
    rw [this, horth, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
  have hCA : C * ((μ : K)⁻¹ • A) = 1 := by
    apply mul_eq_one_comm.mp
    rw [Matrix.smul_mul, hAC, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have hc : coord D y = 0 := by
    have h0 : A *ᵥ coord D y = 0 := by rw [hA]; funext j; exact hperp j
    rw [← one_mulVec (coord D y), ← hCA, ← mulVec_mulVec, Matrix.smul_mulVec, h0,
      smul_zero, mulVec_zero]
  have h0 : inner D.z y / D.m = 0 := congrFun hc 0
  have h1 : y D.r₁ = 0 := congrFun hc 1
  have h2 : y D.r₂ = 0 := congrFun hc 2
  rw [hy.repr, h0, h1, h2]
  simp

/-- A vector orthogonal to the family is fixed by every `v`-box. -/
theorem fix_of_perp (hb : ∀ j, D.OnV (b j))
    (horth : ∀ j k, inner (b j) (b k) = if j = k then (μ : K) else 0) (hμ : (μ : K) ≠ 0)
    {M : Mat n} (hM : D.IsVBox M) {u : Fin n → K} (hu : ∀ j, inner (b j) u = 0) :
    M *ᵥ u = u := by
  set α := inner D.d u / D.m with hα
  set y := restrict D.Q u - α • D.d
  have hyv : D.OnV y := by
    refine ⟨supp_subset_of fun k hk => ?_, ?_⟩
    · simp [y, restrict, hk, eq_zero_of_not_mem_supp D.supp_d hk]
    · rw [GaussRat.inner_sub_right, inner_restrict_right D.supp_d, GaussRat.inner_smul_right, D.inner_d_d, hα,
        div_mul_cancel₀ _ D.m_ne, sub_self]
  have hy0 : y = 0 := by
    refine eq_zero_of_perp hb horth hμ hyv fun j => ?_
    rw [GaussRat.inner_sub_right, inner_restrict_right (hb j).1, GaussRat.inner_smul_right, hu j,
      ← star_inner, (hb j).2, star_zero, mul_zero, sub_zero]
  have hres : restrict D.Q u = α • D.d := sub_eq_zero.mp hy0
  have hsplit : u = (u - restrict D.Q u) + α • D.d := by rw [hres]; abel
  rw [hsplit, mulVec_add, mulVec_smul, hM.fix_d,
    hM.supportedOn.mulVec_of_vanish (fun k hk => by simp [restrict, hk])]

/-- `phi B K M * B = B * M`. -/
theorem phi_mul_B {m : ℕ} {B : Matrix (Fin n) (Fin m) K} {Kd G M : Matrix (Fin m) (Fin m) K}
    (hBB : Bᴴ * B = G) (hKG : Kd * G = 1) : phi B Kd M * B = B * M := by
  rw [phi, Matrix.add_mul, Matrix.one_mul,
    show B * (M - 1) * Kd * Bᴴ * B = B * (M - 1) * (Kd * (Bᴴ * B)) by
      simp only [Matrix.mul_assoc], hBB, hKG, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one]
  abel

variable (D) in
/-- **Lemma 5.13 (equal weights).**  If `b₀, b₁, b₂` is an orthogonal basis of `v`-anchored
vectors on `z_v, r₁, r₂` with `‖b_j‖² = μ` for each `j`, then every `v`-box is
`v`-decomposable.

Proof: `⟦w⟧` acts on `z_v, r₁, r₂` by the unitary `A_{jk} = ⟨b_j|⟦w⟧|b_k⟩/μ`; Theorem A writes
`A` as a product of gates `a_i` on `Fin 3`, each fixing some `e_{j(i)}`; the matrix `Φ(a_i)` that
`a_i` gives in the basis `b_j` is a `v`-box fixing the `v`-anchored `b_{j(i)}`, so it is
`v`-decomposable, and `⟦w⟧ = Φ(A) = ∏ Φ(a_i)`. -/
theorem equal (hb : ∀ j, D.Anchored (b j))
    (horth : ∀ j k, inner (b j) (b k) = if j = k then (μ : K) else 0) :
    ∀ M, D.IsVBox M → D.Decomp M := by
  have hbv : ∀ j, D.OnV (b j) := fun j => (hb j).1
  have hμ : (μ : K) ≠ 0 := by
    intro h0
    have := horth 0 0
    rw [if_pos rfl, h0, GaussRat.inner_self_eq_zero] at this
    exact (hb 0).2.1 this
  intro g hg
  set B : Matrix (Fin n) (Fin 3) K := Matrix.of fun i j => b j i
  set G : Matrix (Fin 3) (Fin 3) K := diagonal fun _ => (μ : K)
  set Kd : Matrix (Fin 3) (Fin 3) K := diagonal fun _ => (μ : K)⁻¹
  have hBB : Bᴴ * B = G := by
    refine Matrix.ext fun j k => ?_
    have hG : G j k = if j = k then (μ : K) else 0 := diagonal_apply _ _ _
    rw [Matrix.mul_apply, hG, ← horth j k]
    rfl
  have hKG : Kd * G = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext; exact inv_mul_cancel₀ hμ
  have hGK : G * Kd = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext; exact mul_inv_cancel₀ hμ
  have hK : Kdᴴ = Kd := by
    rw [diagonal_conjTranspose]; congr 1; funext
    simp only [Pi.star_apply, ← Rat.cast_inv, star_ratCast']
  have hBcol : ∀ j, B *ᵥ e j = b j := fun j => by rw [mulVec_single_one]; rfl
  have hBv : Bᴴ *ᵥ D.v = 0 := by
    funext j
    exact (hbv j).inner_v
  have hBQ : ∀ a ∉ D.Q, ∀ j ∈ (Finset.univ : Finset (Fin 3)), B a j = 0 :=
    fun a ha j _ => (hbv j).apply_of_not_mem ha
  -- the image `Φ(a)` of a gate `a` on `Fin 3` is `v`-decomposable
  have hgate : ∀ a : Gate 3, D.Decomp (phi B Kd a.mat) := by
    intro a
    obtain ⟨j, hj⟩ : ∃ j, j ∉ a.wires := by
      by_contra hall
      push_neg at hall
      have : (Finset.univ : Finset (Fin 3)) ⊆ a.wires := fun j _ => hall j
      have := Finset.card_le_card this
      have := a.card_wires_le
      simp at *; omega
    have haU := a.mat_mem
    have hGa : a.matᴴ * G * a.mat = G := by
      rw [show G = (μ : K) • 1 by rw [Matrix.smul_one_eq_diagonal], Matrix.mul_smul,
        Matrix.mul_one, Matrix.smul_mul, unitary_ct_mul haU]
    have hU := phi_mem hBB hKG hGK hK hGa
    have hS : SupportedOn (phi B Kd a.mat) D.Q :=
      phi_supportedOn rfl (T' := Finset.univ) (fun i k h => by simp at h) hBQ
    have hV : D.IsVBox (phi B Kd a.mat) := isVBox_iff.mpr ⟨hU, hS, phi_mulVec hBv _⟩
    refine (hb j).2.2 _ hV ?_
    rw [← hBcol, mulVec_mulVec, phi_mul_B hBB hKG, ← mulVec_mulVec,
      a.supportedOn.mulVec_single hj]
  -- the matrix `A` of `g` in the basis `b_j`
  set P : Mat n := B * Kd * Bᴴ with hP_def
  have hBP : Bᴴ * (1 - P) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hP_def,
      show Bᴴ * (B * Kd * Bᴴ) = (Bᴴ * B) * Kd * Bᴴ by simp only [Matrix.mul_assoc], hBB, hGK,
      Matrix.one_mul, sub_self]
  have hgU := hg.mem
  have hP : g * (1 - P) = 1 - P := mat_ext_mulVec fun y => by
    rw [← mulVec_mulVec]
    refine fix_of_perp hbv horth hμ hg fun j => ?_
    have := congrFun (show Bᴴ *ᵥ ((1 - P) *ᵥ y) = 0 by rw [mulVec_mulVec, hBP, zero_mulVec]) j
    exact this
  have hPh : Pᴴ = P := by
    simp only [hP_def, conjTranspose_mul, conjTranspose_conjTranspose, hK, Matrix.mul_assoc]
  have h2 : g - 1 = (g - 1) * P := by
    have h1 : (g - 1) * (1 - P) = 0 := by rw [sub_mul, hP, one_mul, sub_self]
    rw [mul_sub, mul_one] at h1
    exact sub_eq_zero.mp h1
  have h3 : gᴴ * (1 - P) = 1 - P := by
    conv_lhs => rw [← hP]
    rw [← mul_assoc, unitary_ct_mul hgU, one_mul]
  have h5 : g - 1 = P * (g - 1) := by
    have h4 : ((gᴴ - 1) * (1 - P))ᴴ = 0 := by
      rw [sub_mul, h3, one_mul, sub_self, conjTranspose_zero]
    rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_sub, conjTranspose_one,
      conjTranspose_conjTranspose, hPh, sub_mul, one_mul] at h4
    exact sub_eq_zero.mp h4
  have hkey : g - 1 = P * (g - 1) * P := by rw [mul_assoc, ← h2]; exact h5
  set A : Matrix (Fin 3) (Fin 3) K := Kd * Bᴴ * g * B
  have hAG : Aᴴ * G * A = G := by
    have hPB : P * B = B := by
      rw [hP_def, show B * Kd * Bᴴ * B = B * (Kd * (Bᴴ * B)) by simp only [Matrix.mul_assoc],
        hBB, hKG, Matrix.mul_one]
    have hPg : P * g = g - 1 + P := by
      have := h5
      rw [mul_sub, mul_one, eq_sub_iff_add_eq] at this
      exact this.symm
    have hPgB : P * g * B = g * B := by
      rw [hPg, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, hPB, sub_add_cancel]
    have e1 : Aᴴ * G * A = Bᴴ * gᴴ * B * (Kd * G) * Kd * Bᴴ * g * B := by
      simp only [A, conjTranspose_mul, conjTranspose_conjTranspose, hK, Matrix.mul_assoc]
    rw [e1, hKG, Matrix.mul_one,
      show Bᴴ * gᴴ * B * Kd * Bᴴ * g * B = Bᴴ * gᴴ * (P * g * B) by
        simp only [hP_def, Matrix.mul_assoc],
      hPgB, show Bᴴ * gᴴ * (g * B) = Bᴴ * (gᴴ * g) * B by simp only [Matrix.mul_assoc],
      unitary_ct_mul hgU, Matrix.mul_one, hBB]
  have hphi : phi B Kd A = g := by
    have e1 : A - 1 = Kd * Bᴴ * (g - 1) * B := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        show Kd * Bᴴ * B = Kd * (Bᴴ * B) by simp only [Matrix.mul_assoc], hBB, hKG]
    have e2 : B * (A - 1) * Kd * Bᴴ = P * (g - 1) * P := by
      rw [e1]; simp only [hP_def, Matrix.mul_assoc]
    rw [phi, e2, ← hkey]
    abel
  have hAU : A ∈ unitaryGroup (Fin 3) K := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    have : (μ : K) • (Aᴴ * A) = (μ : K) • 1 := by
      have hGs : G = (μ : K) • 1 := (Matrix.smul_one_eq_diagonal _).symm
      rw [hGs] at hAG
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at hAG
      exact hAG
    exact smul_right_injective _ hμ this
  -- Theorem A on `Fin 3`
  obtain ⟨X, -, hX⟩ := synthesis hAU (supportedOn_univ A)
  rw [← hphi, ← hX]
  clear hX hphi
  induction X with
  | nil => rw [Circuit.mat_nil, phi_one]; exact Decomp.one
  | cons a X ih => rw [Circuit.mat_cons, phi_mul hBB hKG]; exact ih.mul (hgate a)

end Equal

/-- Three vectors with equal weights, pairwise orthogonal. -/
theorem orth_three {x₀ x₁ x₂ : Fin n → K} {μ : K} (h₀ : inner x₀ x₀ = μ) (h₁ : inner x₁ x₁ = μ)
    (h₂ : inner x₂ x₂ = μ) (h₀₁ : inner x₀ x₁ = 0) (h₀₂ : inner x₀ x₂ = 0)
    (h₁₂ : inner x₁ x₂ = 0) :
    ∀ j k, inner (![x₀, x₁, x₂] j) (![x₀, x₁, x₂] k) = if j = k then μ else 0 := by
  have h₁₀ := inner_eq_zero_symm h₀₁
  have h₂₀ := inner_eq_zero_symm h₀₂
  have h₂₁ := inner_eq_zero_symm h₁₂
  intro j k
  fin_cases j <;> fin_cases k <;> simp [h₀, h₁, h₂, h₀₁, h₀₂, h₁₂, h₁₀, h₂₀, h₂₁]

/-! ## The norm case and a `v`-bridge (Definition 5.15, Lemmas 5.16, 5.17) -/

/-- If `m_v = ‖λ‖²` is a norm, Lemma 5.13 applies to `z_v/λ, e_{r₁}, e_{r₂}`. -/
theorem norm_case (hNN : D.m ∈ NN) : ∀ M, D.IsVBox M → D.Decomp M := by
  obtain ⟨lam, hlam⟩ := hNN
  have hlam0 : lam ≠ 0 := by
    rintro rfl; rw [GaussRat.norm_zero] at hlam; exact D.m_pos.ne' hlam.symm
  have hlamK : star lam⁻¹ * lam⁻¹ * (D.m : K) = 1 := by
    rw [← hlam, ← star_mul_eq, star_inv₀]
    field_simp
    exact div_self (star_ne_zero.mpr hlam0)
  refine equal D (b := ![lam⁻¹ • D.z, e D.r₁, e D.r₂]) (μ := 1) ?_ (orth_three ?_ ?_ ?_ ?_ ?_ ?_)
  · intro j
    fin_cases j
    · exact free1.1.smul (inv_ne_zero hlam0)
    · exact free1.2.1
    · exact free1.2.2.1
  · rw [inner_smul_self, D.inner_z_z, hlamK, Rat.cast_one]
  · rw [inner_single_one_left]; simp
  · rw [inner_single_one_left]; simp
  · rw [GaussRat.inner_smul_left, inner_z_left]; simp [Pi.single_apply, D.hq₁, D.hr₁]
  · rw [GaussRat.inner_smul_left, inner_z_left]; simp [Pi.single_apply, D.hq₂, D.hr₂]
  · rw [inner_single_one_left]; simp [Pi.single_apply, D.h₁₂.symm]

/-- **Definition 5.15 (`v`-bridge).**  `y = (y₀, y₁, y₂)` on `z_v, p_v, s_v` with
`‖y₀‖² + ‖y₁‖² + ‖y₂‖² = 1`, `m_v (1 - ‖y₀‖²) ∈ NN` and `m_v (1 - ‖y₁‖²) ∈ NN`. -/
def Bridge (D : VSetup n) (y₀ y₁ y₂ : K) : Prop :=
  y₀.norm + y₁.norm + y₂.norm = 1 ∧ D.m * (1 - y₀.norm) ∈ NN ∧ D.m * (1 - y₁.norm) ∈ NN

/-- Inner products of a combination of `z_v, p_v, s_v`. -/
theorem inner_zps (α β γ : K) (x : Fin n → K) :
    inner (α • D.z + β • D.p + γ • D.s) x =
      star α * inner D.z x + star β * inner D.p x + star γ * inner D.s x := by
  rw [GaussRat.inner_add_left, GaussRat.inner_add_left, GaussRat.inner_smul_left, GaussRat.inner_smul_left, GaussRat.inner_smul_left]

theorem inner_z_zps (α β γ : K) :
    inner D.z (α • D.z + β • D.p + γ • D.s) = α * D.m := by
  rw [GaussRat.inner_add_right, GaussRat.inner_add_right, GaussRat.inner_smul_right, GaussRat.inner_smul_right, GaussRat.inner_smul_right,
    D.inner_z_z, D.inner_z_p, D.inner_z_s]; ring

theorem inner_p_zps (α β γ : K) :
    inner D.p (α • D.z + β • D.p + γ • D.s) = β * D.m := by
  rw [GaussRat.inner_add_right, GaussRat.inner_add_right, GaussRat.inner_smul_right, GaussRat.inner_smul_right, GaussRat.inner_smul_right,
    D.inner_p_z, D.inner_p_p, D.inner_p_s]; ring

theorem inner_s_zps (α β γ : K) :
    inner D.s (α • D.z + β • D.p + γ • D.s) = γ * D.m := by
  rw [GaussRat.inner_add_right, GaussRat.inner_add_right, GaussRat.inner_smul_right, GaussRat.inner_smul_right, GaussRat.inner_smul_right,
    D.inner_s_z, D.inner_s_p, D.inner_s_s]; ring

theorem onV_zps (α β γ : K) : D.OnV (α • D.z + β • D.p + γ • D.s) :=
  ((D.onV_z.smul α).add (D.onV_p.smul β)).add (D.onV_s.smul γ)

theorem nrmSq_zps (α β γ : K) :
    ((nrmSq (α • D.z + β • D.p + γ • D.s) : ℚ) : K) =
      ((D.m * (α.norm + β.norm + γ.norm) : ℚ) : K) := by
  rw [← inner_self, inner_zps, inner_z_zps, inner_p_zps, inner_s_zps]
  push_cast
  rw [← star_mul_eq α, ← star_mul_eq β, ← star_mul_eq γ]
  ring

/-- **Lemma 5.16 (a `v`-bridge suffices).**  If there is a `v`-bridge, every `v`-box is
`v`-decomposable.

Proof: the chain `z_v → y → p_v → s_v` of pivoted reflections, with pivots
`ℓ₁ = ȳ₂ p_v - ȳ₁ s_v`, `ℓ₂ = ȳ₂ z_v - ȳ₀ s_v` and `z_v`, makes `p_v` and `s_v` `v`-anchored;
then Lemma 5.13 applies to `z_v, p_v, s_v`.  (If `ℓ₁` or `ℓ₂` vanishes, `m_v` is a norm.) -/
theorem twohops {y₀ y₁ y₂ : K} (hy : D.Bridge y₀ y₁ y₂) : ∀ M, D.IsVBox M → D.Decomp M := by
  by_cases hNN : D.m ∈ NN
  · exact norm_case hNN
  obtain ⟨hunit, hN₁, hN₂⟩ := hy
  set y := y₀ • D.z + y₁ • D.p + y₂ • D.s
  have hyv : D.OnV y := onV_zps y₀ y₁ y₂
  have hzps : ∀ α β γ : K, nrmSq (α • D.z + β • D.p + γ • D.s) =
      D.m * (α.norm + β.norm + γ.norm) := fun α β γ => Rat.cast_injective (nrmSq_zps α β γ)
  have hny : nrmSq y = nrmSq D.z := by
    rw [hzps, hunit, mul_one, ← Rat.cast_inj (α := K), ← inner_self, D.inner_z_z]
  -- first pivot `ℓ₁ = ȳ₂ p_v - ȳ₁ s_v`
  set l₁ := (0 : K) • D.z + star y₂ • D.p + (-star y₁) • D.s
  have hl₁N : nrmSq l₁ = D.m * (1 - y₀.norm) := by
    rw [hzps, GaussRat.norm_zero, GaussRat.norm_star, GaussRat.norm_neg, GaussRat.norm_star]; congr 1; linarith
  have hl₁0 : l₁ ≠ 0 := by
    intro h0
    rw [h0, nrmSq_eq_zero.mpr rfl] at hl₁N
    have : y₀.norm = 1 := by
      rcases mul_eq_zero.mp hl₁N.symm with h | h
      · exact absurd h D.m_pos.ne'
      · linarith
    apply hNN
    have h1 : y₁.norm = 0 := by linarith [GaussRat.norm_nonneg y₁, GaussRat.norm_nonneg y₂]
    simpa [h1] using hN₂
  have hl₁z : inner l₁ (1 *ᵥ D.z) = 0 := by
    rw [one_mulVec, inner_zps, D.inner_p_z, D.inner_s_z, D.inner_z_z]; simp
  have hl₁y : inner l₁ y = 0 := by
    rw [inner_zps, inner_z_zps, inner_p_zps, inner_s_zps]; simp only [star_star, star_neg, star_zero]; ring
  have ha₁ : D.Anchored l₁ := free3 Decomp.one (onV_zps _ _ _) hl₁0 hl₁z (hl₁N ▸ hN₁)
  obtain ⟨hW₁, hW₁z⟩ := hop ha₁ D.onV_z hyv hny.symm
    (by rw [← hl₁z, one_mulVec]) hl₁y
  -- second pivot `ℓ₂ = ȳ₂ z_v - ȳ₀ s_v`
  set l₂ := star y₂ • D.z + (0 : K) • D.p + (-star y₀) • D.s
  have hl₂N : nrmSq l₂ = D.m * (1 - y₁.norm) := by
    rw [hzps, GaussRat.norm_zero, GaussRat.norm_star, GaussRat.norm_neg, GaussRat.norm_star]; congr 1; linarith
  have hl₂0 : l₂ ≠ 0 := by
    intro h0
    rw [h0, nrmSq_eq_zero.mpr rfl] at hl₂N
    have : y₁.norm = 1 := by
      rcases mul_eq_zero.mp hl₂N.symm with h | h
      · exact absurd h D.m_pos.ne'
      · linarith
    apply hNN
    have h1 : y₀.norm = 0 := by linarith [GaussRat.norm_nonneg y₀, GaussRat.norm_nonneg y₂]
    simpa [h1] using hN₁
  have hl₂y : inner l₂ y = 0 := by
    rw [inner_zps, inner_z_zps, inner_p_zps, inner_s_zps]; simp only [star_star, star_neg, star_zero]; ring
  have hl₂p : inner l₂ D.p = 0 := by
    rw [inner_zps, D.inner_z_p, D.inner_p_p, D.inner_s_p]; simp
  have ha₂ : D.Anchored l₂ :=
    free3 hW₁ (onV_zps _ _ _) hl₂0 (by rw [hW₁z]; exact hl₂y) (hl₂N ▸ hN₂)
  have hnp : nrmSq D.p = nrmSq D.z := by
    rw [← Rat.cast_inj (α := K), ← inner_self, ← inner_self, D.inner_p_p, D.inner_z_z]
  have hns : nrmSq D.s = nrmSq D.z := by
    rw [← Rat.cast_inj (α := K), ← inner_self, ← inner_self, D.inner_s_s, D.inner_z_z]
  obtain ⟨hW₂, hW₂y⟩ := hop ha₂ hyv D.onV_p (by rw [hny, hnp]) hl₂y hl₂p
  -- third pivot `z_v`
  obtain ⟨hW₃, hW₃p⟩ := hop free1.1 D.onV_p D.onV_s (by rw [hnp, hns]) D.inner_z_p D.inner_z_s
  have hay : D.Anchored y := by rw [← hW₁z]; exact free1.1.image hW₁
  have hap : D.Anchored D.p := by rw [← hW₂y]; exact hay.image hW₂
  have has : D.Anchored D.s := by rw [← hW₃p]; exact hap.image hW₃
  refine equal D (b := ![D.z, D.p, D.s]) (μ := D.m) ?_
    (orth_three D.inner_z_z D.inner_p_p D.inner_s_s D.inner_z_p D.inner_z_s D.inner_p_s)
  intro j
  fin_cases j
  · exact free1.1
  · exact hap
  · exact has

/-- **Lemma 5.17 (a `v`-bridge exists).**  If `m_v ∉ NN` there is a `v`-bridge
(Proposition A.6 with `ν = m_v`). -/
theorem bridge (hNN : D.m ∉ NN) : ∃ y₀ y₁ y₂ : K, D.Bridge y₀ y₁ y₂ :=
  bridgevec D.m_pos hNN

/-- **Proposition 5.18 (every `v`-box is `v`-decomposable).** -/
theorem cert : ∀ M, D.IsVBox M → D.Decomp M := by
  by_cases hNN : D.m ∈ NN
  · exact norm_case hNN
  · obtain ⟨y₀, y₁, y₂, hy⟩ := bridge hNN
    exact twohops hy

/-- **Theorem 5.19 (four-wire circuits fixing `v`).**  If a circuit `w` on `q, r, r₁, r₂` fixes
`v`, then `⟦w⟧ = ⟦w₁ w₂ ⋯⟧` for circuits `wᵢ`, each fixing `v` and on `r₁, r₂`, on `q, r, r₂`
or on `q, r, r₁`. -/
theorem gen {w : Circuit n} (hw : w.On D.Q) (hv : ⟦w⟧ *ᵥ D.v = D.v) :
    ∃ ws : List (Circuit n), (∀ u ∈ ws, ⟦u⟧ *ᵥ D.v = D.v ∧
      (u.On {D.r₁, D.r₂} ∨ u.On {D.q, D.r, D.r₂} ∨ u.On {D.q, D.r, D.r₁})) ∧
      ⟦w⟧ = ⟦ws.flatten⟧ := by
  obtain ⟨l, hl, hprod⟩ := cert ⟦w⟧ ⟨⟨w, hw, rfl⟩, hv⟩
  rw [← hprod]
  clear hprod
  induction l with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons G l ih =>
    obtain ⟨ws, hws, hm⟩ := ih fun G' hG' => hl G' (List.mem_cons_of_mem _ hG')
    have hG := hl G (List.mem_cons_self ..)
    obtain ⟨u, rfl, hu⟩ := thin hG
    refine ⟨ws ++ [u], fun u' hu' => ?_, ?_⟩
    · rcases List.mem_append.mp hu' with hu' | hu'
      · exact hws u' hu'
      · rw [List.mem_singleton.mp hu']; exact ⟨hG.1.2, hu⟩
    · rw [List.prod_cons, List.flatten_append, Circuit.mat_append, ← hm]
      simp

end VSetup

end Paper
