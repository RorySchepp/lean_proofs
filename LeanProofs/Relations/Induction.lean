import LeanProofs.Relations.KeyPush

/-!
# The induction step for Theorem B

For a `Setup` on `S`: every word `w` on `S` is `EquivK k`-related to `col (w · e t) ++ L` with
`L` on `S.erase t` (`good`, by pushing one letter at a time with `pass`).  Comparing two words
with the same product and applying the induction hypothesis to the tails gives
`eqOn : EqOn k S`.
-/

namespace GaussRat

open Matrix

variable {n : ℕ}

namespace Setup

variable (D : Setup n)

theorem flex {u : Fin n → GaussRat} (hu : D.UnitOn u) {N₁ : List (Mat n)} (hN : OnW D.Lo N₁)
    (hNV : N₁.prod *ᵥ D.V (u D.t) = u) :
    ∃ L, OnW D.Lo L ∧ EquivK D.k (N₁ ++ D.C (u D.t)) (D.col u ++ L) := by
  have hNs := D.N_spec hu
  have hhU : (D.N u).prod ∈ unitaryGroup (Fin n) GaussRat := hNs.1.prod_mem
  obtain ⟨Mt, hMt, hMtp⟩ := exists_word_on D.hL
    (Submonoid.mul_mem _ (unitary_ct_mem hhU) hN.prod_mem)
    (hNs.1.prod_supportedOn.conjTranspose.mul hN.prod_supportedOn)
  have hfix : Mt.prod *ᵥ D.V (u D.t) = D.V (u D.t) := by
    rw [hMtp, ← mulVec_mulVec, hNV]; exact ct_mulVec_of_mulVec hhU (D.N_mulVec hu)
  obtain ⟨M', hM', hE⟩ := D.commute_C hu.norm_le hMt hfix
  have e1 : EquivK D.k N₁ (D.N u ++ Mt) := D.IH _ _ hN (hNs.1.append hMt) (by
    rw [List.prod_append, hMtp, ← mul_assoc, unitary_mul_ct hhU, one_mul])
  refine ⟨M', hM', ?_⟩
  have s1 := e1.append_right (D.C (u D.t))
  have s2 := hE.append_left (D.N u)
  simp only [col, List.append_assoc] at s1 s2 ⊢
  exact s1.trans s2

theorem flex' {u : Fin n → GaussRat} (hu : D.UnitOn u) {N₁ : List (Mat n)} (hN : OnW D.Lo N₁)
    (hNV : N₁.prod *ᵥ D.V (u D.t) = u) :
    ∃ L, OnW D.Lo L ∧ EquivK D.k (D.col u) (N₁ ++ D.C (u D.t) ++ L) := by
  obtain ⟨L, hL, hE⟩ := D.flex hu hN hNV
  refine ⟨inv L, hL.inv, ?_⟩
  have h1 : EquivK D.k (D.col u) (D.col u ++ L ++ inv L) := by
    have := (EquivK.mul_inv (k := D.k) (by have := D.hk; omega) (w := L) fun G hG => (hL G hG).1).append_left
      (D.col u)
    simp only [List.append_nil, List.append_assoc] at this ⊢
    exact this.symm
  exact h1.trans (hE.symm.append_right (inv L))

theorem classify {s : Mat n} (hs : OnW D.S [s]) :
    SupportedOn s D.Lo ∨ ∃ p ∈ D.Lo, SupportedOn s {D.t, p} := by
  rw [onW_singleton] at hs
  obtain ⟨S₀, hc, h₀⟩ := hs.1.2
  have hX := h₀.inter hs.2
  have hXc : (S₀ ∩ D.S).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans hc
  have hXS : S₀ ∩ D.S ⊆ D.S := Finset.inter_subset_right
  by_cases ht : D.t ∈ S₀ ∩ D.S
  · right
    by_cases hp : ∃ p ∈ S₀ ∩ D.S, p ≠ D.t
    · obtain ⟨p, hpX, hpt⟩ := hp
      refine ⟨p, D.mem_Lo.mpr ⟨hpt, hXS hpX⟩, hX.mono ?_⟩
      intro k hk
      by_cases hkt : k = D.t
      · simp [hkt]
      · have h1 : ((S₀ ∩ D.S).erase D.t).card ≤ 1 := by
          rw [Finset.card_erase_of_mem ht]; omega
        have := Finset.card_le_one.mp h1 k (Finset.mem_erase.mpr ⟨hkt, hk⟩) p
          (Finset.mem_erase.mpr ⟨hpt, hpX⟩)
        simp [this]
    · push Not at hp
      refine ⟨D.q, D.hq, hX.mono ?_⟩
      intro k hk
      simp [hp k hk]
  · left
    refine hX.mono ?_
    intro k hk
    exact D.mem_Lo.mpr ⟨fun h => ht (h ▸ hk), hXS hk⟩

theorem local_fix {Z : Finset (Fin n)} (hZ : Z.card ≤ D.k) {A B : List (Mat n)} (hA : OnW Z A)
    (hB : OnW Z B) (h : A.prod *ᵥ e D.t = B.prod *ᵥ e D.t) :
    ∃ L, OnW (Z.erase D.t) L ∧ EquivK D.k B (A ++ L) := by
  have hAU := hA.prod_mem
  have hYU : A.prodᴴ * B.prod ∈ unitaryGroup (Fin n) GaussRat :=
    Submonoid.mul_mem _ (unitary_ct_mem hAU) hB.prod_mem
  have hYe : (A.prodᴴ * B.prod) *ᵥ e D.t = e D.t := by
    rw [← mulVec_mulVec, ← h]; exact ct_mulVec_of_mulVec hAU rfl
  obtain ⟨L, hL, hLp⟩ := exists_word_on D.hL hYU
    ((hA.prod_supportedOn.conjTranspose.mul hB.prod_supportedOn).erase_of_fixes hYU hYe)
  refine ⟨L, hL, EquivK.of_few hZ hB (hA.append (hL.mono (Finset.erase_subset _ _))) ?_⟩
  rw [List.prod_append, hLp, ← mul_assoc, unitary_mul_ct hAU, one_mul]

theorem exists_N {Z : Finset (Fin n)} (htqr : ({D.t, D.q, D.r} : Finset (Fin n)) ⊆ Z)
    {x : Fin n → GaussRat} (hx : IsUnitVec x) (hsx : supp x ⊆ Z) :
    ∃ N, OnW (Z.erase D.t) N ∧ N.prod *ᵥ D.V (x D.t) = x := by
  have hnV : nrmSq (D.V (x D.t)) = nrmSq x := by
    rw [show nrmSq x = 1 from hx]; exact D.unit_V (norm_le_one hx _)
  have hdV : diffSet (D.V (x D.t)) x ⊆ Z.erase D.t := by
    rw [← Finset.sdiff_singleton_eq_erase]
    exact diffSet_subset ((D.supp_V _).trans htqr) hsx fun k hk => by
      rw [Finset.mem_singleton.mp hk, V_apply_t]
  obtain ⟨N, hN, hNp⟩ := exists_word_of_gate D.hL hnV hdV
  exact ⟨N, hN, by rw [hNp, gate_mulVec' hnV]⟩

theorem exists_pair (p : Fin n) : ∃ a b, a ∈ D.Lo ∧ b ∈ D.Lo ∧ a ≠ b ∧ a ≠ p ∧ b ≠ p ∧
    (D.q = p ∨ D.q = a ∨ D.q = b) ∧ (D.r = p ∨ D.r = a ∨ D.r = b) := by
  obtain ⟨x, hx⟩ := D.exists_Lo2
  have hx' := D.mem_Lo2.mp hx
  by_cases hpq : p = D.q
  · exact ⟨D.r, x, D.hr, hx'.1, fun h => hx'.2.2 h.symm, fun h => D.hqr (h.trans hpq).symm,
      fun h => hx'.2.1 (h.trans hpq), Or.inl hpq.symm, Or.inr (Or.inl rfl)⟩
  by_cases hpr : p = D.r
  · exact ⟨D.q, x, D.hq, hx'.1, fun h => hx'.2.1 h.symm, fun h => D.hqr (h.trans hpr),
      fun h => hx'.2.2 (h.trans hpr), Or.inr (Or.inl rfl), Or.inl hpr.symm⟩
  · exact ⟨D.q, D.r, D.hq, D.hr, D.hqr, fun h => hpq h.symm, fun h => hpr h.symm,
      Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩

theorem exists_flat {u : Fin n → GaussRat} (hu : D.UnitOn u) {p a b : Fin n} (hpt : p ≠ D.t)
    (haL : a ∈ D.Lo) (hbL : b ∈ D.Lo) (hab : a ≠ b) (hap : a ≠ p) (hbp : b ≠ p) :
    ∃ u₀, IsUnitVec u₀ ∧ nrmSq u₀ = nrmSq u ∧ u₀ D.t = u D.t ∧
      supp u₀ ⊆ {D.t, p, a, b} ∧ ∀ k ∉ D.Lo.erase p, u₀ k = u k := by
  set R : Finset (Fin n) := D.Lo.erase p with hR
  have hat : a ≠ D.t := (D.mem_Lo.mp haL).1
  have hbt : b ≠ D.t := (D.mem_Lo.mp hbL).1
  have haS : a ∈ D.S := (D.mem_Lo.mp haL).2
  have hbS : b ∈ D.S := (D.mem_Lo.mp hbL).2
  have haR : a ∈ R := Finset.mem_erase.mpr ⟨hap, haL⟩
  have hbR : b ∈ R := Finset.mem_erase.mpr ⟨hbp, hbL⟩
  have hRLo : R ⊆ D.Lo := Finset.erase_subset p D.Lo
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Fin n → GaussRat,
      u₀ = Pi.single D.t (u D.t) + Pi.single p (u p) + pack a b (mass u R) := ⟨_, rfl⟩
  have hu₀t : u₀ D.t = u D.t := by
    rw [hu₀]; simp [hpt.symm, pack_apply_of_ne hat.symm hbt.symm]
  have hu₀p : u₀ p = u p := by
    rw [hu₀]; simp [hpt, pack_apply_of_ne hap.symm hbp.symm]
  have hu₀R : ∀ k ∈ R, u₀ k = pack a b (mass u R) k := by
    intro k hk
    have hkp : k ≠ p := Finset.ne_of_mem_erase hk
    have hkt : k ≠ D.t := (D.mem_Lo.mp (hRLo hk)).1
    rw [hu₀]; simp [hkp, hkt]
  have hu₀0 : ∀ k, k ≠ D.t → k ≠ p → k ≠ a → k ≠ b → u₀ k = 0 := by
    intro k h1 h2 h3 h4
    rw [hu₀]; simp [h1, h2, pack_apply_of_ne h3 h4]
  have hagree : ∀ k ∉ R, u₀ k = u k := by
    intro k hk
    by_cases hkp : k = p
    · rw [hkp]; exact hu₀p
    by_cases hkt : k = D.t
    · rw [hkt]; exact hu₀t
    have hkS : k ∉ D.S := fun h => hk (Finset.mem_erase.mpr ⟨hkp, D.mem_Lo.mpr ⟨hkt, h⟩⟩)
    rw [eq_zero_of_not_mem_supp hu.2 hkS]
    exact hu₀0 k hkt hkp (fun h => hkS (h ▸ haS)) (fun h => hkS (h ▸ hbS))
  have hn : nrmSq u₀ = nrmSq u := by
    unfold nrmSq
    rw [← Finset.sum_compl_add_sum R (fun k => (u₀ k).norm),
      ← Finset.sum_compl_add_sum R (fun k => (u k).norm)]
    congr 1
    · exact Finset.sum_congr rfl fun k hk => by rw [hagree k (Finset.mem_compl.mp hk)]
    · calc ∑ k ∈ R, (u₀ k).norm = ∑ k ∈ R, (pack a b (mass u R) k).norm :=
            Finset.sum_congr rfl fun k hk => by rw [hu₀R k hk]
        _ = nrmSq (pack a b (mass u R)) :=
            Finset.sum_subset (Finset.subset_univ R) fun k _ hk => by
              rw [pack_apply_of_ne (fun (h : k = a) => hk (h ▸ haR))
                (fun (h : k = b) => hk (h ▸ hbR)), norm_zero]
        _ = mass u R := nrmSq_pack hab mass_nonneg
        _ = ∑ k ∈ R, (u k).norm := rfl
  have hu₀unit : IsUnitVec u₀ := by unfold IsUnitVec; rw [hn]; exact hu.1
  have hsu₀ : supp u₀ ⊆ {D.t, p, a, b} := supp_subset_of fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hu₀0 k hk.1 hk.2.1 hk.2.2.1 hk.2.2.2
  exact ⟨u₀, hu₀unit, hn, hu₀t, hsu₀, hagree⟩

theorem pass {s : Mat n} (hs : OnW D.S [s]) {u : Fin n → GaussRat} (hu : D.UnitOn u) :
    ∃ L, OnW D.Lo L ∧ EquivK D.k (s :: D.col u) (D.col (s *ᵥ u) ++ L) := by
  have hs' := onW_singleton.mp hs
  have hsU := hs'.1.1
  have hsuU : D.UnitOn (s *ᵥ u) := D.unitOn_mulVec hu hsU hs'.2
  rcases D.classify hs with hlow | ⟨p, hp, hsp⟩
  · have hst : (s *ᵥ u) D.t = u D.t := hlow.mulVec_apply_of_not_mem D.t_not_Lo u
    have hNs := D.N_spec hu
    obtain ⟨L, hL, hE⟩ := D.flex hsuU (N₁ := s :: D.N u)
      (onW_cons.mpr ⟨⟨hs'.1, hlow⟩, hNs.1⟩) (by
        rw [hst, List.prod_cons, ← mulVec_mulVec, D.N_mulVec hu])
    rw [hst] at hE
    exact ⟨L, hL, hE⟩
  have hpt : p ≠ D.t := (D.mem_Lo.mp hp).1
  have hpS : p ∈ D.S := (D.mem_Lo.mp hp).2
  obtain ⟨a, b, haL, hbL, hab, hap, hbp, hqZ, hrZ⟩ := D.exists_pair p
  set Z : Finset (Fin n) := {D.t, p, a, b} with hZ
  set R : Finset (Fin n) := D.Lo.erase p with hR
  have hRLo : R ⊆ D.Lo := Finset.erase_subset p D.Lo
  have htR : D.t ∉ R := fun h => D.t_not_Lo (hRLo h)
  have hpR : p ∉ R := Finset.notMem_erase p D.Lo
  have hZS : Z ⊆ D.S := by
    intro k hk
    simp only [hZ, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact D.ht
    · exact hpS
    · exact (D.mem_Lo.mp haL).2
    · exact (D.mem_Lo.mp hbL).2
  have htqrZ : ({D.t, D.q, D.r} : Finset (Fin n)) ⊆ Z := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · simp [hZ]
    · rcases hqZ with h | h | h <;> simp [hZ, h]
    · rcases hrZ with h | h | h <;> simp [hZ, h]
  have htpZ : ({D.t, p} : Finset (Fin n)) ⊆ Z := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [hZ]
  have hZc : Z.card ≤ D.k := by
    refine le_trans ?_ D.hk
    simp only [hZ]
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
    simp
  have hZt : Z.erase D.t ⊆ D.Lo := Finset.erase_subset_erase D.t hZS
  have hZe : Z.erase D.t ⊆ Z := Finset.erase_subset _ _
  have hdisj : Disjoint ({D.t, p} : Finset (Fin n)) R := by
    rw [Finset.disjoint_left]
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact htR
    · exact hpR
  obtain ⟨u₀, hu₀unit, hn, hu₀t, hsu₀, hagree⟩ := D.exists_flat hu hpt haL hbL hab hap hbp
  obtain ⟨ℓ₁, hℓ⟩ : ∃ ℓ₁, ℓ₁ = gate u₀ u := ⟨_, rfl⟩
  have hdR := diffSet_subset_of_agree hagree
  have hℓS : SupportedOn ℓ₁ R := hℓ ▸ (gate_supportedOn u₀ u).mono hdR
  have hℓu₀ : ℓ₁ *ᵥ u₀ = u := hℓ ▸ gate_mulVec' hn
  obtain ⟨L₁, hL₁, hL₁p⟩ := exists_word_of_gate D.hL hn hdR
  rw [← hℓ] at hL₁p
  obtain ⟨N₀, hN₀, hN₀V⟩ := D.exists_N htqrZ hu₀unit hsu₀
  rw [hu₀t] at hN₀V
  obtain ⟨La, hLa, hEa⟩ := D.flex' hu (N₁ := L₁ ++ N₀) ((hL₁.mono hRLo).append (hN₀.mono hZt))
    (by rw [List.prod_append, ← mulVec_mulVec, hN₀V, hL₁p, hℓu₀])
  have hsZ : SupportedOn s Z := hsp.mono htpZ
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, u₁ = s *ᵥ u₀ := ⟨_, rfl⟩
  have hu₁unit : IsUnitVec u₁ := hu₁ ▸ isUnitVec_unitary hsU hu₀unit
  have hsu₁ : supp u₁ ⊆ Z := hu₁ ▸ supp_mulVec_subset hsZ hsu₀
  have hc' : (u₁ D.t).norm ≤ 1 := norm_le_one hu₁unit _
  obtain ⟨N₁', hN₁', hN₁'V⟩ := D.exists_N htqrZ hu₁unit hsu₁
  have hC₀ := D.C_on hu.norm_le
  have hC₁ := D.C_on hc'
  obtain ⟨L₂, hL₂, eZ⟩ := D.local_fix hZc (A := N₁' ++ D.C (u₁ D.t))
    (B := s :: (N₀ ++ D.C (u D.t))) ((hN₁'.mono hZe).append (hC₁.mono htqrZ))
    (onW_cons.mpr ⟨⟨hs'.1, hsZ⟩, (hN₀.mono hZe).append (hC₀.mono htqrZ)⟩)
    (by rw [List.prod_append, List.prod_cons, List.prod_append, ← mulVec_mulVec, D.C_mulVec hc',
          hN₁'V, ← mulVec_mulVec, ← mulVec_mulVec, D.C_mulVec hu.norm_le, hN₀V, hu₁])
  have hcomm : s * ℓ₁ = ℓ₁ * s := hsp.commute hℓS hdisj
  have hsu : s *ᵥ u = ℓ₁ *ᵥ u₁ := by
    rw [← hℓu₀, mulVec_mulVec, hcomm, ← mulVec_mulVec, hu₁]
  have hsu_t : (s *ᵥ u) D.t = u₁ D.t := by
    rw [hsu]; exact hℓS.mulVec_apply_of_not_mem htR u₁
  obtain ⟨Lb, hLb, hEb⟩ := D.flex hsuU (N₁ := L₁ ++ N₁')
    ((hL₁.mono hRLo).append (hN₁'.mono hZt))
    (by rw [hsu_t, List.prod_append, ← mulVec_mulVec, hN₁'V, hL₁p, hsu])
  rw [hsu_t] at hEb
  refine ⟨Lb ++ L₂ ++ La, (hLb.append (hL₂.mono hZt)).append hLa, ?_⟩
  have t1 := hEa.cons s
  have t2 := (EquivK.swap D.hk (onW_singleton.mpr ⟨hs'.1, hsp⟩) hL₁ hdisj).append_right
    (N₀ ++ D.C (u D.t) ++ La)
  have t3 := eZ.congr L₁ La
  have t4 := hEb.append_right (L₂ ++ La)
  simp only [List.append_assoc, List.cons_append] at t1 t2 t3 t4 ⊢
  exact t1.trans (t2.trans (t3.trans t4))

theorem good {w : List (Mat n)} (hw : OnW D.S w) :
    ∃ L, OnW D.Lo L ∧ EquivK D.k w (D.col (w.prod *ᵥ e D.t) ++ L) := by
  induction w with
  | nil =>
    refine ⟨[], OnW.nil, ?_⟩
    have het : (e D.t : Fin n → GaussRat) D.t = 1 := by simp
    have hN := D.N_spec D.unitOn_e
    rw [het, D.V_one, gate_self] at hN
    rw [List.prod_nil, one_mulVec, col, het, D.C_one, List.append_nil, List.append_nil]
    exact D.IH _ _ OnW.nil hN.1 (by rw [List.prod_nil, hN.2])
  | cons s w ih =>
    rw [onW_cons] at hw
    have hs : OnW D.S [s] := onW_singleton.mpr hw.1
    obtain ⟨L', hL', hE'⟩ := ih hw.2
    have hu : D.UnitOn (w.prod *ᵥ e D.t) :=
      D.unitOn_mulVec D.unitOn_e hw.2.prod_mem hw.2.prod_supportedOn
    obtain ⟨Lb, hLb, hEb⟩ := D.pass hs hu
    refine ⟨Lb ++ L', hLb.append hL', ?_⟩
    rw [List.prod_cons, ← mulVec_mulVec]
    have s1 := hE'.cons s
    have s2 := hEb.append_right L'
    simp only [List.cons_append, List.append_assoc] at s1 s2 ⊢
    exact s1.trans s2

theorem eqOn : EqOn D.k D.S := by
  intro w w' hw hw' hp
  obtain ⟨L, hL, hE⟩ := D.good hw
  obtain ⟨L', hL', hE'⟩ := D.good hw'
  rw [hp] at hE
  have hu : D.UnitOn (w'.prod *ᵥ e D.t) :=
    D.unitOn_mulVec D.unitOn_e hw'.prod_mem hw'.prod_supportedOn
  have hcU := (D.col_on hu).prod_mem
  have h1 := hE.prod_eq
  have h2 := hE'.prod_eq
  rw [List.prod_append] at h1 h2
  have hLL : L.prod = L'.prod := by
    have h3 : (D.col (w'.prod *ᵥ e D.t)).prod * L.prod =
        (D.col (w'.prod *ᵥ e D.t)).prod * L'.prod := by
      rw [← h1, ← h2]; exact hp
    have := congrArg (fun X => (D.col (w'.prod *ᵥ e D.t)).prodᴴ * X) h3
    simpa only [← mul_assoc, unitary_ct_mul hcU, one_mul] using this
  exact hE.trans (((D.IH _ _ hL hL' hLL).append_left _).trans hE'.symm)

end Setup

end GaussRat
