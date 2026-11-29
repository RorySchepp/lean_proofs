import LeanProofs.Relations.Setup

/-!
# Moving words past the column word `C c`

`commute_C`: a word `M` on `S.erase t` that fixes `V c` can be pushed through `C c` up to
`Equiv5`, i.e. `M ++ C c ≡ C c ++ M'` with `M'` again on `S.erase t`.  When `|c| = 1`
the word `C c` lives on wire `t` alone and commutes directly.  Otherwise `straighten`
writes the product of `M` as `g₁⁻¹ g₂⁻¹ m'` with `g₁`, `m'` supported away from `t, q, r`
(so they commute with `C c`) and `g₂` on at most four wires including `q, r`, which is
pushed through `C c` by a five-wire rewrite (`commute_C_small`).
-/

namespace GaussRat

open Matrix

variable {n : ℕ}

noncomputable def fillA (c : GaussRat) : GaussRat := packA (1 - c.norm)

noncomputable def fillB (c : GaussRat) : GaussRat := packB (1 - c.norm)

theorem fillA_norm_add {c : GaussRat} (hc : c.norm ≤ 1) :
    (fillA c).norm + (fillB c).norm = 1 - c.norm :=
  packA_norm_add (by linarith)

namespace Setup

variable (D : Setup n)

noncomputable def Wv (c : GaussRat) : Fin n → GaussRat :=
  Pi.single D.q (fillA c) + Pi.single D.r (fillB c)

noncomputable def Zv (c : GaussRat) : Fin n → GaussRat :=
  Pi.single D.q (-star (fillB c)) + Pi.single D.r (star (fillA c))

variable {D}

theorem V_eq (c : GaussRat) : D.V c = Pi.single D.t c + D.Wv c := rfl

theorem Zv_apply_q (c : GaussRat) : D.Zv c D.q = -star (fillB c) := by
  simp [Zv, Pi.single_eq_of_ne D.hqr]

theorem Zv_apply_r (c : GaussRat) : D.Zv c D.r = star (fillA c) := by
  simp [Zv, Pi.single_eq_of_ne D.hqr.symm]

theorem Zv_apply_of_ne {c : GaussRat} {k : Fin n} (h1 : k ≠ D.q) (h2 : k ≠ D.r) :
    D.Zv c k = 0 := by
  simp [Zv, h1, h2]

theorem Wv_apply_of_ne {c : GaussRat} {k : Fin n} (h1 : k ≠ D.q) (h2 : k ≠ D.r) :
    D.Wv c k = 0 := by
  simp [Wv, h1, h2]

theorem Zv_Lo2 {c : GaussRat} : ∀ k ∈ D.Lo2, D.Zv c k = 0 := fun _ hk =>
  Zv_apply_of_ne (D.mem_Lo2.mp hk).2.1 (D.mem_Lo2.mp hk).2.2

theorem Wv_Lo2 {c : GaussRat} : ∀ k ∈ D.Lo2, D.Wv c k = 0 := fun _ hk =>
  Wv_apply_of_ne (D.mem_Lo2.mp hk).2.1 (D.mem_Lo2.mp hk).2.2

theorem inner_Wv_Zv (c : GaussRat) : inner (D.Wv c) (D.Zv c) = 0 := by
  rw [Wv, inner_pair_left, Zv_apply_q, Zv_apply_r]; ring

theorem inner_Zv_Zv (c : GaussRat) :
    inner (D.Zv c) (D.Zv c) = star (fillA c) * fillA c + star (fillB c) * fillB c := by
  have h : inner (D.Zv c) (D.Zv c) =
      star (-star (fillB c)) * D.Zv c D.q + star (star (fillA c)) * D.Zv c D.r :=
    inner_pair_left _ _ _
  rw [h, Zv_apply_q, Zv_apply_r]
  simp only [star_neg, star_star]
  ring

theorem inner_Zv_V (c : GaussRat) : inner (D.Zv c) (D.V c) = 0 := by
  rw [V_eq, inner_add_right, ← star_inner (D.Wv c), inner_Wv_Zv, star_zero, add_zero]
  refine inner_eq_zero_of_disjoint fun k => ?_
  by_cases hk : k = D.t
  · left; rw [hk]; exact Zv_apply_of_ne D.q_ne_t.symm D.r_ne_t.symm
  · right; simp [hk]

theorem fill_ne_zero {c : GaussRat} (hc : c.norm < 1) :
    star (fillA c) * fillA c + star (fillB c) * fillB c ≠ 0 := by
  rw [star_mul_eq, star_mul_eq, ← Rat.cast_add, fillA_norm_add hc.le]
  exact Rat.cast_ne_zero.mpr (sub_pos.mpr hc).ne'

theorem fixes_Wv {c : GaussRat} {m : Mat n} (hmS : SupportedOn m D.Lo)
    (hfix : m *ᵥ D.V c = D.V c) : m *ᵥ D.Wv c = D.Wv c := by
  rw [V_eq, mulVec_add, hmS.mulVec_single D.t_not_Lo c] at hfix
  exact add_left_cancel hfix

theorem fixes_qr {c : GaussRat} (hc : c.norm < 1) {m : Mat n} (hW : m *ᵥ D.Wv c = D.Wv c)
    (hZ : m *ᵥ D.Zv c = D.Zv c) : m *ᵥ e D.q = e D.q ∧ m *ᵥ e D.r = e D.r :=
  fixes_basis_of_fixes_plane D.hqr (by rw [fillA_norm_add hc.le]; exact (sub_pos.mpr hc).ne') hW hZ

theorem decomp {c : GaussRat} (hc : c.norm < 1) {m : Mat n}
    (hmU : m ∈ unitaryGroup (Fin n) GaussRat) (hmS : SupportedOn m D.Lo)
    (hfix : m *ᵥ D.V c = D.V c) :
    ∃ (κ : GaussRat) (y : Fin n → GaussRat), m *ᵥ D.Zv c = κ • D.Zv c + y ∧ supp y ⊆ D.Lo2 := by
  have hN0 := fill_ne_zero hc
  obtain ⟨mz, hmz⟩ : ∃ mz, mz = m *ᵥ D.Zv c := ⟨_, rfl⟩
  have h4 : star (fillA c) * mz D.q + star (fillB c) * mz D.r = 0 := by
    have h4' : inner (D.Wv c) mz = 0 := by
      rw [hmz, ← fixes_Wv hmS hfix, inner_unitary hmU, inner_Wv_Zv]
    rwa [Wv, inner_pair_left] at h4'
  have hzmz : inner (D.Zv c) mz = -fillB c * mz D.q + fillA c * mz D.r := by
    rw [Zv, inner_pair_left]; simp only [star_neg, star_star]
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = inner (D.Zv c) mz / inner (D.Zv c) (D.Zv c) := ⟨_, rfl⟩
  have hκN : κ * (star (fillA c) * fillA c + star (fillB c) * fillB c) =
      -fillB c * mz D.q + fillA c * mz D.r := by
    rw [hκ, inner_Zv_Zv, div_mul_cancel₀ _ hN0, hzmz]
  obtain ⟨y, hy⟩ : ∃ y, y = mz - κ • D.Zv c := ⟨_, rfl⟩
  have hyq : y D.q = 0 := by
    have h : (mz D.q - κ * (-star (fillB c))) *
        (star (fillA c) * fillA c + star (fillB c) * fillB c) = 0 := by
      linear_combination star (fillB c) * hκN + fillA c * h4
    rw [hy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Zv_apply_q]
    exact (mul_eq_zero.mp h).resolve_right hN0
  have hyr : y D.r = 0 := by
    have h : (mz D.r - κ * star (fillA c)) *
        (star (fillA c) * fillA c + star (fillB c) * fillB c) = 0 := by
      linear_combination (-star (fillA c)) * hκN + fillB c * h4
    rw [hy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Zv_apply_r]
    exact (mul_eq_zero.mp h).resolve_right hN0
  refine ⟨κ, y, by rw [← hmz, hy]; abel, supp_subset_of fun k hk => ?_⟩
  by_cases hkq : k = D.q
  · rw [hkq]; exact hyq
  by_cases hkr : k = D.r
  · rw [hkr]; exact hyr
  have hkLo : k ∉ D.Lo := fun h => hk (D.mem_Lo2.mpr ⟨h, hkq, hkr⟩)
  rw [hy, Pi.sub_apply, hmz, hmS.mulVec_apply_of_not_mem hkLo, Pi.smul_apply,
    Zv_apply_of_ne hkq hkr]
  simp

theorem straighten {c : GaussRat} (hc : c.norm < 1) {m : Mat n}
    (hmU : m ∈ unitaryGroup (Fin n) GaussRat) (hmS : SupportedOn m D.Lo)
    (hfix : m *ᵥ D.V c = D.V c) :
    ∃ (g₁ g₂ : Mat n) (W₂ : Finset (Fin n)),
      g₁ ∈ unitaryGroup (Fin n) GaussRat ∧ SupportedOn g₁ D.Lo2 ∧
      g₂ ∈ unitaryGroup (Fin n) GaussRat ∧ SupportedOn g₂ W₂ ∧
      W₂.card ≤ 4 ∧ D.q ∈ W₂ ∧ D.r ∈ W₂ ∧ W₂ ⊆ D.Lo ∧
      g₂ *ᵥ D.V c = D.V c ∧ SupportedOn (g₂ * g₁ * m) D.Lo2 := by
  obtain ⟨κ, y, hmzd, hsy⟩ := decomp hc hmU hmS hfix
  obtain ⟨r₁, hr₁, r₂, hr₂, h12⟩ := Finset.one_lt_card.mp D.one_lt_card_Lo2
  obtain ⟨P, hP⟩ : ∃ P, P = pack r₁ r₂ (nrmSq y) := ⟨_, rfl⟩
  have hPn : nrmSq P = nrmSq y := by rw [hP]; exact nrmSq_pack h12 (nrmSq_nonneg y)
  have hP0 : ∀ k ∉ D.Lo2, P k = 0 := by
    intro k hk
    rw [hP]
    exact pack_apply_of_ne (fun (h : k = r₁) => hk (h ▸ hr₁)) (fun (h : k = r₂) => hk (h ▸ hr₂)) _
  have hsP : supp P ⊆ D.Lo2 := supp_subset_of hP0
  have hdisj : ∀ v : Fin n → GaussRat, supp v ⊆ D.Lo2 → ∀ k, (κ • D.Zv c) k = 0 ∨ v k = 0 := by
    intro v hv k
    by_cases hk : k ∈ D.Lo2
    · left; simp [Zv_Lo2 k hk]
    · right; exact eq_zero_of_not_mem_supp hv hk
  have hr₁' := D.mem_Lo2.mp hr₁
  have hr₂' := D.mem_Lo2.mp hr₂
  set W₂ : Finset (Fin n) := {D.q, D.r, r₁, r₂} with hW₂
  have hW₂Lo : W₂ ⊆ D.Lo := by
    intro k hk
    simp only [hW₂, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact D.hq
    · exact D.hr
    · exact hr₁'.1
    · exact hr₂'.1
  have hW₂card : W₂.card ≤ 4 := by
    simp only [hW₂]
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
    simp
  set g₁ := gate y P with hg₁
  have hg1U : g₁ ∈ unitaryGroup (Fin n) GaussRat := gate_mem' hPn.symm
  have hg1S : SupportedOn g₁ D.Lo2 := (gate_supportedOn y P).mono (diffSet_subset' hsy hsP)
  have hg1y : g₁ *ᵥ y = P := gate_mulVec' hPn.symm
  have hnz : nrmSq (κ • D.Zv c + P) = nrmSq (D.Zv c) := by
    rw [nrmSq_add_of_disjoint (hdisj P hsP), hPn, ← nrmSq_add_of_disjoint (hdisj y hsy), ← hmzd]
    exact nrmSq_eq_of_inner (inner_unitary hmU _ _)
  set g₂ := gate (κ • D.Zv c + P) (D.Zv c) with hg₂
  have hg2U : g₂ ∈ unitaryGroup (Fin n) GaussRat := gate_mem' hnz
  have hg2z : g₂ *ᵥ (κ • D.Zv c + P) = D.Zv c := gate_mulVec' hnz
  have hg2S : SupportedOn g₂ W₂ := by
    refine (gate_supportedOn _ _).mono (diffSet_subset' (supp_subset_of ?_) (supp_subset_of ?_))
    · intro k hk
      simp only [hW₂, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hPk : P k = 0 := by rw [hP]; exact pack_apply_of_ne hk.2.2.1 hk.2.2.2 _
      simp [Zv_apply_of_ne hk.1 hk.2.1, hPk]
    · intro k hk
      simp only [hW₂, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact Zv_apply_of_ne hk.1 hk.2.1
  have hPV : inner P (D.V c) = 0 := by
    refine inner_eq_zero_of_disjoint fun k => ?_
    by_cases hk : k ∈ D.Lo2
    · right
      exact eq_zero_of_not_mem_supp (D.supp_V c) (Finset.disjoint_left.mp D.disj_Lo2_tqr hk)
    · left; exact hP0 k hk
  have hg2V : g₂ *ᵥ D.V c = D.V c := by
    refine gate_fixes ?_
    rw [inner_sub_left, inner_add_left, inner_smul_left, inner_Zv_V, hPV]
    ring
  have hm'w : (g₂ * g₁ * m) *ᵥ D.Wv c = D.Wv c := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, fixes_Wv hmS hfix, hg1S.mulVec_of_vanish Wv_Lo2,
      fixes_Wv (hg2S.mono hW₂Lo) hg2V]
  have hm'z : (g₂ * g₁ * m) *ᵥ D.Zv c = D.Zv c := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hmzd, mulVec_add, mulVec_smul,
      hg1S.mulVec_of_vanish Zv_Lo2, hg1y, hg2z]
  have hm'U : g₂ * g₁ * m ∈ unitaryGroup (Fin n) GaussRat :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hg2U hg1U) hmU
  have hplane := fixes_qr hc hm'w hm'z
  refine ⟨g₁, g₂, W₂, hg1U, hg1S, hg2U, hg2S, hW₂card, by simp [hW₂], by simp [hW₂], hW₂Lo, hg2V,
    ?_⟩
  refine (((hg2S.mono hW₂Lo).mul (hg1S.mono D.Lo2_sub)).mul hmS).sdiff_of_fixes hm'U
    fun k hk => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact hplane.1
  · exact hplane.2

theorem commute_C_small {c : GaussRat} (hc : c.norm ≤ 1) {W₂ : Finset (Fin n)}
    (hW : W₂.card ≤ 4) (hq : D.q ∈ W₂) (hr : D.r ∈ W₂) (hWLo : W₂ ⊆ D.Lo)
    {G : List (Mat n)} (hG : OnW W₂ G) (hfix : G.prod *ᵥ D.V c = D.V c) :
    ∃ G', OnW W₂ G' ∧ Equiv5 (G ++ D.C c) (D.C c ++ G') := by
  have htW : D.t ∉ W₂ := fun h => D.t_not_Lo (hWLo h)
  have hCon := D.C_on hc
  set Cc := (D.C c).prod with hCc
  have hCU : Cc ∈ unitaryGroup (Fin n) GaussRat := hCon.prod_mem
  have hCS : SupportedOn Cc {D.t, D.q, D.r} := hCon.prod_supportedOn
  have htqrW : ({D.t, D.q, D.r} : Finset (Fin n)) ⊆ insert D.t W₂ := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hq
    · exact Finset.mem_insert_of_mem hr
  have hWW : W₂ ⊆ insert D.t W₂ := Finset.subset_insert _ _
  set X := Ccᴴ * G.prod * Cc with hX
  have hXU : X ∈ unitaryGroup (Fin n) GaussRat :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (unitary_ct_mem hCU) hG.prod_mem) hCU
  have hXS : SupportedOn X (insert D.t W₂) :=
    ((hCS.mono htqrW).conjTranspose.mul (hG.prod_supportedOn.mono hWW)).mul (hCS.mono htqrW)
  have hXe : X *ᵥ e D.t = e D.t := by
    simp only [hX, ← mulVec_mulVec]
    rw [D.C_mulVec hc, hfix, ct_mulVec_of_mulVec hCU (D.C_mulVec hc)]
  have hXW : SupportedOn X W₂ := by
    have := hXS.erase_of_fixes hXU hXe
    rwa [Finset.erase_insert htW] at this
  obtain ⟨G', hG', hG'p⟩ := exists_word_on D.hL hXU hXW
  refine ⟨G', hG', Equiv5.of_few (W := insert D.t W₂) ((Finset.card_insert_le _ _).trans (by omega))
    ((hG.mono hWW).append (hCon.mono htqrW)) ((hCon.mono htqrW).append (hG'.mono hWW)) ?_⟩
  rw [List.prod_append, List.prod_append, hG'p, ← hCc, hX]
  rw [show Cc * (Ccᴴ * G.prod * Cc) = (Cc * Ccᴴ) * G.prod * Cc by simp only [mul_assoc],
    unitary_mul_ct hCU, one_mul]

theorem commute_C {c : GaussRat} (hc : c.norm ≤ 1) {M : List (Mat n)} (hM : OnW D.Lo M)
    (hfix : M.prod *ᵥ D.V c = D.V c) :
    ∃ M', OnW D.Lo M' ∧ Equiv5 (M ++ D.C c) (D.C c ++ M') := by
  by_cases hc1 : c.norm = 1
  · exact ⟨M, hM, Equiv5.swap hM (D.C_on_t hc1) D.disj_Lo_t⟩
  have hmU := hM.prod_mem
  obtain ⟨g₁, g₂, W₂, hg1U, hg1S, hg2U, hg2S, hW, hq, hr, hWLo, hg2V, hm'S⟩ :=
    straighten (lt_of_le_of_ne hc hc1) hmU hM.prod_supportedOn hfix
  have hm'U : g₂ * g₁ * M.prod ∈ unitaryGroup (Fin n) GaussRat :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hg2U hg1U) hmU
  obtain ⟨G₁, hG₁, hG₁p⟩ := exists_word_on D.hL (unitary_ct_mem hg1U) hg1S.conjTranspose
  obtain ⟨G₂, hG₂, hG₂p⟩ := exists_word_on D.hL (unitary_ct_mem hg2U) hg2S.conjTranspose
  obtain ⟨M'', hM'', hM''p⟩ := exists_word_on D.hL hm'U hm'S
  have hCon := D.C_on hc
  obtain ⟨G₂', hG₂', e3⟩ := commute_C_small hc hW hq hr hWLo hG₂
    (by rw [hG₂p]; exact ct_mulVec_of_mulVec hg2U hg2V)
  have e1 : Equiv5 M (G₁ ++ G₂ ++ M'') := by
    refine D.IH _ _ hM (((hG₁.mono D.Lo2_sub).append (hG₂.mono hWLo)).append
      (hM''.mono D.Lo2_sub)) ?_
    rw [List.prod_append, List.prod_append, hG₁p, hG₂p, hM''p,
      show g₁ᴴ * g₂ᴴ * (g₂ * g₁ * M.prod) = g₁ᴴ * ((g₂ᴴ * g₂) * g₁) * M.prod by
        simp only [mul_assoc],
      unitary_ct_mul hg2U, one_mul, unitary_ct_mul hg1U, one_mul]
  have e2 : Equiv5 (M'' ++ D.C c) (D.C c ++ M'') := Equiv5.swap hM'' hCon D.disj_Lo2_tqr
  have e4 : Equiv5 (G₁ ++ D.C c) (D.C c ++ G₁) := Equiv5.swap hG₁ hCon D.disj_Lo2_tqr
  refine ⟨G₁ ++ G₂' ++ M'', ((hG₁.mono D.Lo2_sub).append (hG₂'.mono hWLo)).append
    (hM''.mono D.Lo2_sub), ?_⟩
  have s1 := e1.append_right (D.C c)
  have s2 := e2.append_left (G₁ ++ G₂)
  have s3 := e3.congr G₁ M''
  have s4 := e4.append_right (G₂' ++ M'')
  simp only [List.append_assoc] at s1 s2 s3 s4 ⊢
  exact s1.trans (s2.trans (s3.trans s4))

end Setup

end GaussRat
