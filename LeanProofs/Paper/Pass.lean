import LeanProofs.Paper.Push

/-!
# §8 Passing a gate

* Lemma 8.1 (changing the second factor) `Ind.flex`, `Ind.flex'`;
* Lemma 8.2 (passing a gate) `Ind.pass`.

Circuits read left to right, so the paper's `col(u) s ≡ L col(su)` is
`D.col u ++ [s] ≡ L ++ D.col (s.mat *ᵥ u)`.
-/

namespace Paper

open GaussRat Matrix

variable {n : ℕ}

namespace Ind

variable (D : Ind n)

/-! ## Changing the second factor (Lemma 8.1) -/

/-- **Lemma 8.1 (changing the second factor).**  If a circuit `N` on `S'` sends `v(u_t)` to `u`,
then `C_{u_t} N ≡ L col(u)` for a circuit `L` on `S'`.

Proof: `X = N N_u⁻¹` is on `S'` and fixes `v(u_t)`; `N ≡ X N_u` by `P(S')`, and `C X ≡ X' C` by
push. -/
theorem flex {u : Fin n → K} (hu : D.UnitOn u) {N : Circuit n} (hN : N.On D.S')
    (hNv : ⟦N⟧ *ᵥ D.v (u D.t) = u) :
    ∃ L : Circuit n, L.On D.S' ∧ D.C (u D.t) ++ N ≡ L ++ D.col u := by
  obtain ⟨hNu, -⟩ := D.N_spec hu
  set X := N ++ Circuit.inv (D.N u)
  have hX : X.On D.S' := hN.append hNu.inv
  have hXv : ⟦X⟧ *ᵥ D.v (u D.t) = D.v (u D.t) := by
    rw [Circuit.mat_append, Circuit.mat_inv, ← mulVec_mulVec, hNv,
      ct_mulVec_of_mulVec (Circuit.mat_mem _) (D.N_mulVec hu)]
  have h1 : N ≡ X ++ D.N u := D.IH _ _ hN (hX.append hNu) (by
    rw [Circuit.mat_append, Circuit.mat_append, Circuit.mat_inv, ← mul_assoc,
      unitary_mul_ct (Circuit.mat_mem _), one_mul])
  obtain ⟨X', hX', hpush⟩ := D.push hu.norm_le hX hXv
  refine ⟨X', hX', (h1.append_left _).trans ?_⟩
  simpa [col, List.append_assoc] using hpush.append_right (D.N u)

/-- **Lemma 8.1**, converse: `col(u) ≡ L' C_{u_t} N` with `L' = L⁻¹` (cancel). -/
theorem flex' {u : Fin n → K} (hu : D.UnitOn u) {N : Circuit n} (hN : N.On D.S')
    (hNv : ⟦N⟧ *ᵥ D.v (u D.t) = u) :
    ∃ L' : Circuit n, L'.On D.S' ∧ D.col u ≡ L' ++ D.C (u D.t) ++ N := by
  obtain ⟨L, hL, h⟩ := D.flex hu hN hNv
  refine ⟨L.inv, hL.inv, ?_⟩
  have h1 : L.inv ++ (L ++ D.col u) ≡ D.col u := by
    simpa [List.append_assoc] using (Congr.cancel' L).append_right (D.col u)
  have h2 : L.inv ++ (D.C (u D.t) ++ N) ≡ L.inv ++ (L ++ D.col u) := h.append_left L.inv
  simpa [List.append_assoc] using (h2.trans h1).symm

/-! ## Passing a gate (Lemma 8.2) -/

/-- A gate on `S` touching `t` is on `{t, p}` for some `p ∈ S'`. -/
theorem exists_p {s : Gate n} (hs : s.wires ⊆ D.S) (hst : D.t ∈ s.wires) :
    ∃ p ∈ D.S', s.wires ⊆ {D.t, p} := by
  by_cases hW : s.wires.erase D.t = ∅
  · refine ⟨D.q, D.hq, fun x hx => ?_⟩
    by_cases hxt : x = D.t
    · simp [hxt]
    · exact absurd (Finset.mem_erase.mpr ⟨hxt, hx⟩) (by rw [hW]; exact Finset.notMem_empty _)
  · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hW
    have hcard : (s.wires.erase D.t).card ≤ 1 := by
      have := s.card_wires_le
      rw [Finset.card_erase_of_mem hst]; omega
    refine ⟨p, ?_, fun x hx => ?_⟩
    · have := Finset.mem_erase.mp hp
      exact Finset.mem_erase.mpr ⟨this.1, hs this.2⟩
    · by_cases hxt : x = D.t
      · simp [hxt]
      · have := Finset.card_le_one.mp hcard x (Finset.mem_erase.mpr ⟨hxt, hx⟩) p hp
        simp [this]

/-- The four wires `Y = {t, p, i, j}` of the paper: `{i, j} = {q, r}` if `p ∉ {q, r}`, and
`{p, i, j} = {q, r, r₁}` otherwise. -/
theorem exists_ij {p : Fin n} (hp : p ∈ D.S') :
    ∃ i j : Fin n, i ∈ D.S' ∧ j ∈ D.S' ∧ i ≠ j ∧ i ≠ p ∧ j ≠ p ∧
      ({D.t, D.q, D.r} : Finset (Fin n)) ⊆ {D.t, p, i, j} := by
  have h₁ := D.r₁_S''
  by_cases hpq : p = D.q
  · subst hpq
    refine ⟨D.r, D.r₁, D.hr, h₁.1, fun h => h₁.2.2 h.symm, D.hqr.symm, h₁.2.1, ?_⟩
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  · by_cases hpr : p = D.r
    · subst hpr
      refine ⟨D.q, D.r₁, D.hq, h₁.1, fun h => h₁.2.1 h.symm, D.hqr, h₁.2.2, ?_⟩
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    · refine ⟨D.q, D.r, D.hq, D.hr, D.hqr, Ne.symm hpq, Ne.symm hpr, ?_⟩
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto

theorem norm_two_le {u : Fin n → K} (hu : IsUnitVec u) {a b : Fin n} (hab : a ≠ b) :
    (u a).norm + (u b).norm ≤ 1 := by
  rw [← hu, nrmSq]
  have h2 := Finset.sum_pair (f := fun k => (u k).norm) hab
  rw [← h2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun k _ _ => GaussRat.norm_nonneg (u k)

/-- **Lemma 8.2 (passing a gate).**  For a gate `s` on `S` there is a circuit `L` on `S'` with
`col(u) s ≡ L col(su)`. -/
theorem pass {u : Fin n → K} (hu : D.UnitOn u) {s : Gate n} (hs : s.wires ⊆ D.S) :
    ∃ L : Circuit n, L.On D.S' ∧ D.col u ++ [s] ≡ L ++ D.col (s.mat *ᵥ u) := by
  have hsU := s.mat_mem
  have hsu : D.UnitOn (s.mat *ᵥ u) := by
    simpa [Circuit.mat_singleton] using D.unitOn_mulVec hu (w := [s]) (Circuit.on_singleton.mpr hs)
  obtain ⟨hNu, -⟩ := D.N_spec hu
  by_cases hst : D.t ∈ s.wires
  swap
  · /- `s` on `S'`: Lemma 8.1 with `N = N_u s`. -/
    have hsS' : s.wires ⊆ D.S' := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hst (h ▸ hx), hs hx⟩
    have hst' : (s.mat *ᵥ u) D.t = u D.t :=
      s.supportedOn.mulVec_apply_of_not_mem hst u
    obtain ⟨L, hL, h⟩ := D.flex hsu (N := D.N u ++ [s])
      (hNu.append (Circuit.on_singleton.mpr hsS')) (by
        rw [hst', Circuit.mat_append, Circuit.mat_singleton, ← mulVec_mulVec, D.N_mulVec hu])
    refine ⟨L, hL, ?_⟩
    rw [hst'] at h
    simpa [col, List.append_assoc] using h
  /- `s` touches `t`: the work happens on `Y = {t, p, i, j}`. -/
  obtain ⟨p, hp, hsp⟩ := D.exists_p hs hst
  obtain ⟨i, j, hi, hj, hij, hip, hjp, hY⟩ := D.exists_ij hp
  set Y : Finset (Fin n) := {D.t, p, i, j} with hYdef
  have hpt : p ≠ D.t := (D.mem_S'.mp hp).1
  have hit : i ≠ D.t := (D.mem_S'.mp hi).1
  have hjt : j ≠ D.t := (D.mem_S'.mp hj).1
  have hYS : Y ⊆ D.S := by
    intro x hx; simp only [hYdef, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact D.ht
    · exact D.S'_sub hp
    · exact D.S'_sub hi
    · exact D.S'_sub hj
  have hYc : Y.card ≤ 4 := Finset.card_le_four
  have hYt : Y.erase D.t ⊆ D.S' := fun x hx =>
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hYS (Finset.mem_erase.mp hx).2⟩
  have hsY : s.wires ⊆ Y := hsp.trans (by
    intro x hx; simp only [hYdef, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
  set c := u D.t
  have hc : c.norm ≤ 1 := hu.norm_le
  /- `u°`: a unit on `Y` that agrees with `u` on `t, p` (Theorem A.1). -/
  obtain ⟨α, β, hαβ⟩ := lagrange (m := 1 - (u D.t).norm - (u p).norm)
    (by linarith [norm_two_le hu.1 hpt.symm])
  set u0 : Fin n → K := Pi.single D.t (u D.t) + Pi.single p (u p) + vd i j α β with hu0
  have hvd_t : vd i j α β D.t = 0 := vd_apply_of_ne hit.symm hjt.symm
  have hvd_p : vd i j α β p = 0 := vd_apply_of_ne hip.symm hjp.symm
  have hu0t : u0 D.t = u D.t := by simp [hu0, hvd_t, hpt.symm]
  have hu0p : u0 p = u p := by simp [hu0, hvd_p, hpt]
  have hu0Y : supp u0 ⊆ Y := supp_subset_of fun k hk => by
    simp only [hYdef, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hu0, Pi.single_apply, hk.1, hk.2.1, vd_apply_of_ne hk.2.2.1 hk.2.2.2]
  have hu0n : nrmSq u0 = 1 := by
    have hvdn : nrmSq (vd i j α β) = α.norm + β.norm := by
      have := inner_vd_vd (α := α) (β := β) hij
      rwa [inner_self, Rat.cast_inj] at this
    rw [hu0, nrmSq_add_of_disjoint fun k => ?_, nrmSq_add_of_disjoint fun k => ?_,
      nrmSq_single, nrmSq_single, hvdn, hαβ]
    · ring
    · by_cases hk : k = D.t
      · right; simp [hk, hpt.symm]
      · left; simp [hk]
    · by_cases hk : k = D.t ∨ k = p
      · right; rcases hk with rfl | rfl
        · exact hvd_t
        · exact hvd_p
      · left; push_neg at hk; simp [Pi.single_apply, hk.1, hk.2]
  have hu0U : D.UnitOn u0 := ⟨hu0n, hu0Y.trans hYS⟩
  /- `u¹ = s u°`, `C' = C_{u¹_t}`. -/
  set u1 := s.mat *ᵥ u0 with hu1
  have hu1U : D.UnitOn u1 := by
    simpa [Circuit.mat_singleton] using
      D.unitOn_mulVec hu0U (w := [s]) (Circuit.on_singleton.mpr hs)
  have hu1Y : supp u1 ⊆ Y := supp_mulVec_subset (s.supportedOn.mono hsY) hu0Y
  set c' := u1 D.t
  have hc' : c'.norm ≤ 1 := hu1U.norm_le
  /- `N₀`, `N₁` on `Y ∖ t`, and `L₁` on `R = S' ∖ p`. -/
  have hvY : ∀ c, supp (D.v c) ⊆ Y := fun c => (D.supp_v c).trans hY
  obtain ⟨N₀, hN₀, hN₀m⟩ := exists_circuit_h (x := D.v c) (y := u0) (A := Y.erase D.t)
    (by rw [D.nrmSq_v hc, hu0n])
    (by rw [← Finset.sdiff_singleton_eq_erase]
        exact diffSet_subset (hvY c) hu0Y fun k hk => by
          rw [Finset.mem_singleton.mp hk, D.v_apply_t, hu0t])
  obtain ⟨N₁, hN₁, hN₁m⟩ := exists_circuit_h (x := D.v c') (y := u1) (A := Y.erase D.t)
    (by rw [D.nrmSq_v hc', hu1U.1])
    (by rw [← Finset.sdiff_singleton_eq_erase]
        exact diffSet_subset (hvY c') hu1Y fun k hk => by
          rw [Finset.mem_singleton.mp hk, D.v_apply_t])
  have hR : D.S \ {D.t, p} ⊆ D.S'.erase p := fun x hx => by
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact Finset.mem_erase.mpr ⟨hx.2.2, Finset.mem_erase.mpr ⟨hx.2.1, hx.1⟩⟩
  obtain ⟨L₁, hL₁, hL₁m⟩ := exists_circuit_h (x := u0) (y := u) (A := D.S'.erase p)
    (by rw [hu0n, hu.1])
    ((diffSet_subset (hu0Y.trans hYS) hu.2 fun k hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hu0t
      · exact hu0p).trans hR)
  have hL₁S' : L₁.On D.S' := hL₁.mono (Finset.erase_subset _ _)
  have hN₀S' : N₀.On D.S' := hN₀.mono hYt
  have hN₁S' : N₁.On D.S' := hN₁.mono hYt
  have hN₀v : ⟦N₀⟧ *ᵥ D.v c = u0 := by rw [hN₀m]; exact reflect_mulVec (by rw [D.nrmSq_v hc, hu0n])
  have hN₁v : ⟦N₁⟧ *ᵥ D.v c' = u1 := by
    rw [hN₁m]; exact reflect_mulVec (by rw [D.nrmSq_v hc', hu1U.1])
  have hL₁v : ⟦L₁⟧ *ᵥ u0 = u := by rw [hL₁m]; exact reflect_mulVec (by rw [hu0n, hu.1])
  /- `L₁` misses `t` and `p`, so it slides past `s`. -/
  have hdisj : Disjoint (D.S'.erase p) ({D.t, p} : Finset (Fin n)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl
    · exact D.t_not_S' (Finset.mem_erase.mp hx).2
    · exact (Finset.mem_erase.mp hx).1 rfl
  have hslide : L₁ ++ [s] ≡ [s] ++ L₁ := Congr.slide hdisj hL₁ (Circuit.on_singleton.mpr hsp)
  have hcomm : s.mat * ⟦L₁⟧ = ⟦L₁⟧ * s.mat := by
    simpa [Circuit.mat_append, Circuit.mat_singleton] using hslide.mat_eq
  have hsu_eq : s.mat *ᵥ u = ⟦L₁⟧ *ᵥ u1 := by
    rw [← hL₁v, mulVec_mulVec, hcomm, ← mulVec_mulVec]
  have hc'_eq : (s.mat *ᵥ u) D.t = c' := by
    rw [hsu_eq]
    exact hL₁.supportedOn.mulVec_apply_of_not_mem
      (fun h => D.t_not_S' (Finset.mem_erase.mp h).2) u1
  /- Step 1, Lemma 8.1 with `N = N₀ L₁`. -/
  obtain ⟨La, hLa, h1⟩ := D.flex' hu (N := N₀ ++ L₁) (hN₀S'.append hL₁S') (by
    rw [Circuit.mat_append, ← mulVec_mulVec, hN₀v, hL₁v])
  /- Step 3, strip and one window on `Y`: `C N₀ s ≡ L₂ C' N₁`. -/
  have hCY : ∀ c, c.norm ≤ 1 → Circuit.On (D.C c) Y := fun c hc => (D.C_on hc).mono hY
  set W := D.C c ++ N₀ ++ [s]
  have hWY : W.On Y :=
    ((hCY c hc).append (hN₀.mono (Finset.erase_subset _ _))).append
      (Circuit.on_singleton.mpr hsY)
  have hW'Y : Circuit.On (D.C c' ++ N₁) Y := (hCY c' hc').append (hN₁.mono (Finset.erase_subset _ _))
  have hWe : ⟦W⟧ *ᵥ e D.t = u1 := by
    simp only [W, Circuit.mat_append, Circuit.mat_singleton, ← mulVec_mulVec]
    rw [D.C_mulVec hc, hN₀v]
  have hW'e : ⟦D.C c' ++ N₁⟧ *ᵥ e D.t = u1 := by
    rw [Circuit.mat_append, ← mulVec_mulVec, D.C_mulVec hc', hN₁v]
  have hfix : ⟦W ++ Circuit.inv (D.C c' ++ N₁)⟧ *ᵥ e D.t = e D.t := by
    rw [Circuit.mat_append, Circuit.mat_inv, ← mulVec_mulVec, hWe,
      ct_mulVec_of_mulVec (Circuit.mat_mem _) hW'e]
  obtain ⟨L₂, hL₂, hL₂m⟩ := strip (hWY.append hW'Y.inv) hfix
  have h3 : W ≡ L₂ ++ (D.C c' ++ N₁) := Congr.window hYc hWY
    ((hL₂.mono (Finset.erase_subset _ _)).append hW'Y) (by
      rw [Circuit.mat_append L₂, hL₂m, Circuit.mat_append W, Circuit.mat_inv, ← mul_assoc,
        unitary_mul_ct (Circuit.mat_mem _), one_mul])
  /- Step 4, Lemma 8.1 with `N = N₁ L₁`. -/
  obtain ⟨Lb, hLb, h4⟩ := D.flex hsu (N := N₁ ++ L₁) (hN₁S'.append hL₁S') (by
    rw [hc'_eq, Circuit.mat_append, ← mulVec_mulVec, hN₁v, hsu_eq])
  rw [hc'_eq] at h4
  refine ⟨La ++ L₂ ++ Lb, (hLa.append (hL₂.mono hYt)).append hLb, ?_⟩
  -- `col(u) s ≡ L_a C N₀ L₁ s ≡ L_a C N₀ s L₁ ≡ L_a L₂ C' N₁ L₁ ≡ L_a L₂ L_b col(su)`
  have e1 : D.col u ++ [s] ≡ La ++ D.C c ++ N₀ ++ (L₁ ++ [s]) := by
    simpa [List.append_assoc] using h1.append_right [s]
  have e2 : La ++ D.C c ++ N₀ ++ (L₁ ++ [s]) ≡ La ++ W ++ L₁ := by
    simpa [W, List.append_assoc] using hslide.append_left (La ++ D.C c ++ N₀)
  have e3 : La ++ W ++ L₁ ≡ La ++ (L₂ ++ (D.C c' ++ N₁)) ++ L₁ := h3.congr La L₁
  have e4 : La ++ (L₂ ++ (D.C c' ++ N₁)) ++ L₁ ≡ La ++ L₂ ++ (Lb ++ D.col (s.mat *ᵥ u)) := by
    simpa [List.append_assoc] using h4.append_left (La ++ L₂)
  simpa [List.append_assoc] using ((e1.trans e2).trans e3).trans e4

end Ind

end Paper
