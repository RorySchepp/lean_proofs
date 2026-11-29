import LeanProofs.Relations.Commute

/-!
# Pushing past the column word with four wires, using KEY

`commute_C`: a word `M` on `S.erase t` that fixes `V c` can be pushed through `C c` up to
`EquivK k`, i.e. `M ++ C c ≡ C c ++ M'` with `M'` again on `S.erase t`.

When `|c| = 1` the word `C c` lives on wire `t` alone and commutes directly.  Otherwise
`straighten` writes the product of `M` as `g₁⁻¹ g₂⁻¹ m'` with `g₁`, `m'` supported away from
`t, q, r` and `g₂` on the four wires `q, r, r₁, r₂`, fixing `V c`.

* For `k ≥ 5`, `g₂` is pushed through `C c` by one rewrite on five wires (`commute_C_small`).
* For `k = 4`, `g₂` is a unitary of `span {Zv, e r₁, e r₂} ≅ ⟨N, 1, 1⟩` (`N = 1 - |c|²`)
  extended by the identity.  The isometry `B : ⟨N,1,1⟩ → ℚ(i)ⁿ` with columns `Zv, e r₁, e r₂`
  turns `⟨N,1,1⟩`-unitaries `M` into unitaries `phi M = 1 + B (M - 1) N⁻¹ Bᴴ` fixing `V c`
  (`phi` is multiplicative), and every such `g₂` is of this form.  By KEY, `g₂` is a product of
  images of unitaries supported on two of the three coordinates, i.e. of unitaries fixing `V c`
  on the wires `{r₁, r₂}`, `{q, r, r₂}` or `{q, r, r₁}`.  The first kind commutes with `C c`;
  the others are pushed through it by rewrites on four wires.
-/

namespace GaussRat

open Matrix

variable {n m : ℕ}

/-! ## The transport map `phi` -/

section Phi

variable (B : Matrix (Fin n) (Fin m) GaussRat) (K : Matrix (Fin m) (Fin m) GaussRat)

/-- `phi B K M = 1 + B (M - 1) K Bᴴ`. -/
def phi (M : Matrix (Fin m) (Fin m) GaussRat) : Mat n := 1 + B * (M - 1) * K * Bᴴ

variable {B K} {G : Matrix (Fin m) (Fin m) GaussRat}

theorem phi_one : phi B K 1 = 1 := by simp [phi]

theorem phi_mul (hBB : Bᴴ * B = G) (hKG : K * G = 1) (M M' : Matrix (Fin m) (Fin m) GaussRat) :
    phi B K (M * M') = phi B K M * phi B K M' := by
  have hXY : B * (M - 1) * K * Bᴴ * (B * (M' - 1) * K * Bᴴ) =
      B * ((M - 1) * (M' - 1)) * K * Bᴴ := by
    calc _ = B * (M - 1) * (K * (Bᴴ * B)) * (M' - 1) * K * Bᴴ := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [hBB, hKG, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hMM : M * M' - 1 = (M - 1) + (M' - 1) + (M - 1) * (M' - 1) := by noncomm_ring
  have hL : phi B K (M * M') = 1 + B * (M - 1) * K * Bᴴ + B * (M' - 1) * K * Bᴴ +
      B * ((M - 1) * (M' - 1)) * K * Bᴴ := by
    rw [phi, hMM, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.add_mul, Matrix.add_mul]
    abel
  rw [hL, phi, phi, ← hXY]
  set X := B * (M - 1) * K * Bᴴ
  set Y := B * (M' - 1) * K * Bᴴ
  noncomm_ring

theorem phi_ct (hGK : G * K = 1) (hK : Kᴴ = K) (M : Matrix (Fin m) (Fin m) GaussRat) :
    (phi B K M)ᴴ = phi B K (K * Mᴴ * G) := by
  have h1 : (K * Mᴴ * G - 1) * K = K * (Mᴴ - 1) := by
    rw [Matrix.sub_mul, Matrix.mul_assoc (K * Mᴴ), hGK, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one]
  simp only [phi, conjTranspose_add, conjTranspose_one, conjTranspose_mul,
    conjTranspose_conjTranspose, hK, conjTranspose_sub]
  congr 1
  rw [Matrix.mul_assoc B (K * Mᴴ * G - 1) K, h1]
  simp only [Matrix.mul_assoc]

theorem phi_mem (hBB : Bᴴ * B = G) (hKG : K * G = 1) (hGK : G * K = 1) (hK : Kᴴ = K)
    {M : Matrix (Fin m) (Fin m) GaussRat} (hM : Mᴴ * G * M = G) :
    phi B K M ∈ unitaryGroup (Fin n) GaussRat := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, phi_ct hGK hK, ← phi_mul hBB hKG,
    show K * Mᴴ * G * M = K * (Mᴴ * G * M) by simp only [Matrix.mul_assoc], hM, hKG, phi_one]

theorem phi_mulVec {v : Fin n → GaussRat} (hv : Bᴴ *ᵥ v = 0)
    (M : Matrix (Fin m) (Fin m) GaussRat) : phi B K M *ᵥ v = v := by
  rw [phi, add_mulVec, one_mulVec, ← mulVec_mulVec, hv, mulVec_zero, add_zero]

theorem phi_supportedOn {d : Fin m → GaussRat} (hKd : K = diagonal d)
    {M : Matrix (Fin m) (Fin m) GaussRat} {T' : Finset (Fin m)} {T : Finset (Fin n)}
    (hM : ∀ i j, (i ∉ T' ∨ j ∉ T') → M i j = (1 : Matrix (Fin m) (Fin m) GaussRat) i j)
    (hB : ∀ a ∉ T, ∀ j ∈ T', B a j = 0) : SupportedOn (phi B K M) T := by
  have hX : ∀ i j, (i ∉ T' ∨ j ∉ T') → (M - 1) i j = 0 := fun i j h => by
    rw [Matrix.sub_apply, hM i j h, sub_self]
  intro a b hab
  rw [phi, Matrix.add_apply, add_eq_left]
  rcases hab with ha | hb
  · have hrow : ∀ j, (B * (M - 1) : Matrix (Fin n) (Fin m) GaussRat) a j = 0 := fun j => by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l ∈ T'
      · rw [hB a ha l hl, zero_mul]
      · rw [hX l j (Or.inl hl), mul_zero]
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun l _ => by rw [hrow l, zero_mul], zero_mul]
  · have hcol : ∀ j, ((M - 1) * (K * Bᴴ) : Matrix (Fin m) (Fin n) GaussRat) j b = 0 := fun j => by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l ∈ T'
      · rw [hKd, diagonal_mul, conjTranspose_apply, hB b hb l hl, star_zero, mul_zero, mul_zero]
      · rw [hX j l (Or.inr hl), zero_mul]
    rw [show B * (M - 1) * K * Bᴴ = B * ((M - 1) * (K * Bᴴ)) by simp only [Matrix.mul_assoc],
      Matrix.mul_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [hcol j, mul_zero]

end Phi

/-! ## Words that can be pushed through `C c` -/

namespace Setup

variable {D : Setup n}

/-- `g` is the product of a word on `S.erase t` that can be pushed through `C c`. -/
def Pushable (D : Setup n) (c : GaussRat) (g : Mat n) : Prop :=
  ∃ G G', OnW D.Lo G ∧ G.prod = g ∧ OnW D.Lo G' ∧ EquivK D.k (G ++ D.C c) (D.C c ++ G')

theorem Pushable.one (c : GaussRat) : D.Pushable c 1 :=
  ⟨[], [], OnW.nil, rfl, OnW.nil, by simpa using (WordEquiv.refl : EquivK D.k (D.C c) _)⟩

theorem Pushable.mul {c : GaussRat} {g h : Mat n} (hg : D.Pushable c g) (hh : D.Pushable c h) :
    D.Pushable c (g * h) := by
  obtain ⟨G, G', hG, hGp, hG', e1⟩ := hg
  obtain ⟨H, H', hH, hHp, hH', e2⟩ := hh
  refine ⟨G ++ H, G' ++ H', hG.append hH, by rw [List.prod_append, hGp, hHp], hG'.append hH', ?_⟩
  have s1 := e2.append_left G
  have s2 := e1.append_right H'
  simp only [List.append_assoc] at s1 s2 ⊢
  exact s1.trans s2

theorem pushable_low {c : GaussRat} (hc : c.norm ≤ 1) {g : Mat n}
    (hgU : g ∈ unitaryGroup (Fin n) GaussRat) (hgS : SupportedOn g D.Lo2) : D.Pushable c g := by
  obtain ⟨G, hG, hGp⟩ := exists_word_on D.hL hgU hgS
  exact ⟨G, G, hG.mono D.Lo2_sub, hGp, hG.mono D.Lo2_sub,
    EquivK.swap D.hk hG (D.C_on hc) D.disj_Lo2_tqr⟩

theorem pushable_small {c : GaussRat} (hc : c.norm ≤ 1) {W : Finset (Fin n)} (hW : W.card ≤ 3)
    (hq : D.q ∈ W) (hr : D.r ∈ W) (hWLo : W ⊆ D.Lo) {g : Mat n}
    (hgU : g ∈ unitaryGroup (Fin n) GaussRat) (hgS : SupportedOn g W)
    (hfix : g *ᵥ D.V c = D.V c) : D.Pushable c g := by
  obtain ⟨G, hG, hGp⟩ := exists_word_on D.hL hgU hgS
  obtain ⟨G', hG', hE⟩ := commute_C_small hc (by have := D.hk; omega) hq hr hWLo hG
    (by rw [hGp]; exact hfix)
  exact ⟨G, G', hG.mono hWLo, hGp, hG'.mono hWLo, hE⟩

/-! ## The isometry `⟨N, 1, 1⟩ → ℚ(i)ⁿ` -/

variable (D) in
/-- The basis `Zv c, e r₁, e r₂`. -/
noncomputable def bas (c : GaussRat) (r₁ r₂ : Fin n) : Fin 3 → Fin n → GaussRat :=
  ![D.Zv c, e r₁, e r₂]

variable (D) in
/-- The matrix with columns `Zv c, e r₁, e r₂`. -/
noncomputable def Bm (c : GaussRat) (r₁ r₂ : Fin n) : Matrix (Fin n) (Fin 3) GaussRat :=
  Matrix.of fun i j => D.bas c r₁ r₂ j i

/-- The inverse of the Gram matrix `gram (1 - |c|²)`. -/
noncomputable def Km (c : GaussRat) : Mat 3 := diagonal ![(((1 - c.norm : ℚ)) : GaussRat)⁻¹, 1, 1]

section Iso

variable {c : GaussRat} {r₁ r₂ : Fin n}

theorem Bm_ct_mul_apply (i j : Fin 3) :
    ((D.Bm c r₁ r₂)ᴴ * D.Bm c r₁ r₂) i j = inner (D.bas c r₁ r₂ i) (D.bas c r₁ r₂ j) := by
  simp [Matrix.mul_apply, inner, Bm]

theorem Bm_ct_mulVec_apply (v : Fin n → GaussRat) (j : Fin 3) :
    ((D.Bm c r₁ r₂)ᴴ *ᵥ v) j = inner (D.bas c r₁ r₂ j) v := by
  simp [mulVec, dotProduct, inner, Bm]

theorem norm_N (hc : c.norm < 1) : (0 : ℚ) < 1 - c.norm := sub_pos.mpr hc

theorem Bm_ct_mul (hc : c.norm < 1) (hr₁ : r₁ ∈ D.Lo2) (hr₂ : r₂ ∈ D.Lo2) (h12 : r₁ ≠ r₂) :
    (D.Bm c r₁ r₂)ᴴ * D.Bm c r₁ r₂ = Key.gram (1 - c.norm) := by
  have hZZ : inner (D.Zv c) (D.Zv c) = (((1 - c.norm : ℚ)) : GaussRat) := by
    rw [inner_Zv_Zv, star_mul_eq, star_mul_eq, ← Rat.cast_add, fillA_norm_add hc.le]
  have hZ1 : inner (D.Zv c) (e r₁) = 0 := by
    rw [← star_inner, inner_single_one_left, Zv_Lo2 r₁ hr₁, star_zero]
  have hZ2 : inner (D.Zv c) (e r₂) = 0 := by
    rw [← star_inner, inner_single_one_left, Zv_Lo2 r₂ hr₂, star_zero]
  have h1Z : inner (e r₁) (D.Zv c) = 0 := by rw [inner_single_one_left, Zv_Lo2 r₁ hr₁]
  have h2Z : inner (e r₂) (D.Zv c) = 0 := by rw [inner_single_one_left, Zv_Lo2 r₂ hr₂]
  ext i j : 1
  rw [Bm_ct_mul_apply, Key.gram_apply]
  fin_cases i <;> fin_cases j <;>
    simp [bas, hZZ, hZ1, hZ2, h1Z, h2Z, inner_single_one_left, h12, Ne.symm h12]

theorem Km_gram (hc : c.norm < 1) : Km c * Key.gram (1 - c.norm) = 1 := by
  have h : (((1 - c.norm : ℚ)) : GaussRat) ≠ 0 := Rat.cast_ne_zero.mpr (norm_N hc).ne'
  push_cast at h
  rw [Km, Key.gram, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [h]

theorem gram_Km (hc : c.norm < 1) : Key.gram (1 - c.norm) * Km c = 1 := by
  have h : (((1 - c.norm : ℚ)) : GaussRat) ≠ 0 := Rat.cast_ne_zero.mpr (norm_N hc).ne'
  push_cast at h
  rw [Km, Key.gram, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [h]

theorem Km_ct : (Km c)ᴴ = Km c := by
  rw [Km, diagonal_conjTranspose]
  congr 1
  funext i
  fin_cases i <;> simp

theorem Bm_ct_V (hr₁ : r₁ ∈ D.Lo2) (hr₂ : r₂ ∈ D.Lo2) : (D.Bm c r₁ r₂)ᴴ *ᵥ D.V c = 0 := by
  have hV : ∀ {r}, r ∈ D.Lo2 → D.V c r = 0 := fun hr =>
    eq_zero_of_not_mem_supp (D.supp_V c) (Finset.disjoint_left.mp D.disj_Lo2_tqr hr)
  funext j
  rw [Bm_ct_mulVec_apply]
  fin_cases j
  · exact inner_Zv_V c
  · simp [bas, inner_single_one_left, hV hr₁]
  · simp [bas, inner_single_one_left, hV hr₂]

theorem W2_sub (hr₁ : r₁ ∈ D.Lo2) (hr₂ : r₂ ∈ D.Lo2) :
    ({D.q, D.r, r₁, r₂} : Finset (Fin n)) ⊆ D.Lo := by
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact D.hq
  · exact D.hr
  · exact D.Lo2_sub hr₁
  · exact D.Lo2_sub hr₂

/-- A matrix on `q, r, r₁, r₂` fixing `Wv c` fixes every vector orthogonal to `Zv c, e r₁, e r₂`. -/
theorem fix_of_perp (hc : c.norm < 1) (hr₁ : r₁ ∈ D.Lo2) (hr₂ : r₂ ∈ D.Lo2) {g : Mat n}
    (hgS : SupportedOn g {D.q, D.r, r₁, r₂}) (hW : g *ᵥ D.Wv c = D.Wv c)
    {v : Fin n → GaussRat} (hv : (D.Bm c r₁ r₂)ᴴ *ᵥ v = 0) : g *ᵥ v = v := by
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  have h2 := congrFun hv 2
  rw [Bm_ct_mulVec_apply] at h0 h1 h2
  simp only [bas, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply, inner_single_one_left] at h0 h1 h2
  rw [Zv, inner_pair_left, star_neg, star_star, star_star] at h0
  have hr₁' := D.mem_Lo2.mp hr₁
  have hr₂' := D.mem_Lo2.mp hr₂
  set a := fillA c
  set b := fillB c
  set Nn := star a * a + star b * b with hNn
  have hN0 : Nn ≠ 0 := fill_ne_zero hc
  set vo : Fin n → GaussRat := v - Pi.single D.q (v D.q) - Pi.single D.r (v D.r) with hvo
  have hdec : Nn • v = (star a * v D.q + star b * v D.r) • D.Wv c + Nn • vo := by
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Wv, hvo, Pi.sub_apply]
    by_cases hkq : k = D.q
    · subst hkq
      simp [D.hqr]
      linear_combination (-star b) * h0
    by_cases hkr : k = D.r
    · subst hkr
      simp [hkq]
      linear_combination star a * h0
    · simp [hkq, hkr]
  have hvo0 : ∀ k ∈ ({D.q, D.r, r₁, r₂} : Finset (Fin n)), vo k = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · simp [hvo, D.hqr]
    · simp [hvo, Ne.symm D.hqr]
    · simp [hvo, h1, hr₁'.2.1, hr₁'.2.2]
    · simp [hvo, h2, hr₂'.2.1, hr₂'.2.2]
  have hgo : g *ᵥ vo = vo := hgS.mulVec_of_vanish hvo0
  have : Nn • (g *ᵥ v) = Nn • v := by
    rw [← mulVec_smul, hdec, mulVec_add, mulVec_smul, mulVec_smul, hW, hgo]
  funext k
  exact mul_left_cancel₀ hN0 (by simpa using congrFun this k)

/-- Every unitary on `q, r, r₁, r₂` fixing `V c` is `phi M` for an `⟨N,1,1⟩`-unitary `M`. -/
theorem exists_phi (hc : c.norm < 1) (hr₁ : r₁ ∈ D.Lo2) (hr₂ : r₂ ∈ D.Lo2) (h12 : r₁ ≠ r₂)
    {g : Mat n} (hgU : g ∈ unitaryGroup (Fin n) GaussRat)
    (hgS : SupportedOn g {D.q, D.r, r₁, r₂}) (hfix : g *ᵥ D.V c = D.V c) :
    ∃ M, Key.IsGUnitary (1 - c.norm) M ∧ phi (D.Bm c r₁ r₂) (Km c) M = g := by
  set B := D.Bm c r₁ r₂
  set K := Km c
  have hBB : Bᴴ * B = Key.gram (1 - c.norm) := Bm_ct_mul hc hr₁ hr₂ h12
  have hKG : K * Key.gram (1 - c.norm) = 1 := Km_gram hc
  have hGK : Key.gram (1 - c.norm) * K = 1 := gram_Km hc
  have hK : Kᴴ = K := Km_ct
  have hW := fixes_Wv (hgS.mono (W2_sub hr₁ hr₂)) hfix
  set P : Mat n := B * K * Bᴴ with hP_def
  have hBP : Bᴴ * (1 - P) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hP_def,
      show Bᴴ * (B * K * Bᴴ) = (Bᴴ * B) * K * Bᴴ by simp only [Matrix.mul_assoc], hBB, hGK,
      Matrix.one_mul, sub_self]
  have hP : g * (1 - P) = 1 - P := mat_ext_mulVec fun v => by
    rw [← mulVec_mulVec]
    exact fix_of_perp hc hr₁ hr₂ hgS hW (by rw [mulVec_mulVec, hBP, zero_mulVec])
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
  refine ⟨K * Bᴴ * g * B, ?_, ?_⟩
  · have hPB : P * B = B := by
      rw [hP_def, show B * K * Bᴴ * B = B * (K * (Bᴴ * B)) by simp only [Matrix.mul_assoc], hBB,
        hKG, Matrix.mul_one]
    have hPg : P * g = g - 1 + P := by
      have := h5
      rw [mul_sub, mul_one, eq_sub_iff_add_eq] at this
      exact this.symm
    have hPgB : P * g * B = g * B := by
      rw [hPg, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, hPB, sub_add_cancel]
    unfold Key.IsGUnitary
    have e1 : (K * Bᴴ * g * B)ᴴ * Key.gram (1 - c.norm) * (K * Bᴴ * g * B) =
        Bᴴ * gᴴ * B * (K * Key.gram (1 - c.norm)) * K * Bᴴ * g * B := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hK, Matrix.mul_assoc]
    rw [e1, hKG, Matrix.mul_one,
      show Bᴴ * gᴴ * B * K * Bᴴ * g * B = Bᴴ * gᴴ * (P * g * B) by
        simp only [hP_def, Matrix.mul_assoc],
      hPgB, show Bᴴ * gᴴ * (g * B) = Bᴴ * (gᴴ * g) * B by simp only [Matrix.mul_assoc],
      unitary_ct_mul hgU, Matrix.mul_one, hBB]
  · have e1 : K * Bᴴ * g * B - 1 = K * Bᴴ * (g - 1) * B := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        show K * Bᴴ * B = K * (Bᴴ * B) by simp only [Matrix.mul_assoc], hBB, hKG]
    have e2 : B * (K * Bᴴ * g * B - 1) * K * Bᴴ = P * (g - 1) * P := by
      rw [e1]; simp only [hP_def, Matrix.mul_assoc]
    rw [phi, e2, ← hkey]
    abel

/-- The images of the KEY generators can be pushed through `C c`. -/
theorem pushable_gen (hc : c.norm < 1) (hr₁ : r₁ ∈ D.Lo2) (hr₂ : r₂ ∈ D.Lo2) (h12 : r₁ ≠ r₂)
    {M : Mat 3} (hM : M ∈ Key.keyGens (1 - c.norm)) :
    D.Pushable c (phi (D.Bm c r₁ r₂) (Km c) M) := by
  have hU := phi_mem (Bm_ct_mul hc hr₁ hr₂ h12) (Km_gram hc) (gram_Km hc) Km_ct hM.1
  have hfix := phi_mulVec (K := Km c) (Bm_ct_V (c := c) hr₁ hr₂) M
  have hr₁' := D.mem_Lo2.mp hr₁
  have hr₂' := D.mem_Lo2.mp hr₂
  have hsub : ∀ {s : Fin n}, s ∈ D.Lo2 →
      ({D.q, D.r, s} : Finset (Fin n)) ⊆ D.Lo := fun hs => by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact D.hq
    · exact D.hr
    · exact D.Lo2_sub hs
  rcases hM.2 with hS | hS | hS
  · refine pushable_low hc.le hU (phi_supportedOn rfl hS (T := {r₁, r₂}) ?_ |>.mono ?_)
    · intro a ha j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hj
      rcases hj with rfl | rfl <;> simp [Bm, bas, Pi.single_apply, ha.1, ha.2]
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hr₁
      · exact hr₂
  · refine pushable_small hc.le (Finset.card_le_three) (by simp) (by simp) (hsub hr₂) hU
      (phi_supportedOn rfl hS ?_) hfix
    intro a ha j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hj
    rcases hj with rfl | rfl
    · simp [Bm, bas, Zv_apply_of_ne ha.1 ha.2.1]
    · simp [Bm, bas, Pi.single_apply, ha.2.2]
  · refine pushable_small hc.le (Finset.card_le_three) (by simp) (by simp) (hsub hr₁) hU
      (phi_supportedOn rfl hS ?_) hfix
    intro a ha j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hj
    rcases hj with rfl | rfl
    · simp [Bm, bas, Zv_apply_of_ne ha.1 ha.2.1]
    · simp [Bm, bas, Pi.single_apply, ha.2.2]

theorem pushable_closure (hc : c.norm < 1) (hr₁ : r₁ ∈ D.Lo2) (hr₂ : r₂ ∈ D.Lo2)
    (h12 : r₁ ≠ r₂) {M : Mat 3} (hM : M ∈ Submonoid.closure (Key.keyGens (1 - c.norm))) :
    D.Pushable c (phi (D.Bm c r₁ r₂) (Km c) M) := by
  induction hM using Submonoid.closure_induction with
  | mem x hx => exact pushable_gen hc hr₁ hr₂ h12 hx
  | one => rw [phi_one]; exact Pushable.one c
  | mul x y _ _ hx hy =>
    rw [phi_mul (Bm_ct_mul hc hr₁ hr₂ h12) (Km_gram hc)]; exact hx.mul hy

/-- **Case 2 of straightening with four wires**, from KEY. -/
theorem pushable_of_key (hK : KeyAll) (hc : c.norm < 1) (hr₁ : r₁ ∈ D.Lo2) (hr₂ : r₂ ∈ D.Lo2)
    (h12 : r₁ ≠ r₂) {g : Mat n} (hgU : g ∈ unitaryGroup (Fin n) GaussRat)
    (hgS : SupportedOn g {D.q, D.r, r₁, r₂}) (hfix : g *ᵥ D.V c = D.V c) : D.Pushable c g := by
  obtain ⟨M, hM, rfl⟩ := exists_phi hc hr₁ hr₂ h12 hgU hgS hfix
  exact pushable_closure hc hr₁ hr₂ h12 (hK _ (norm_N hc) M hM)


end Iso

/-! ## Pushing a word through `C c` -/

theorem commute_C {c : GaussRat} (hc : c.norm ≤ 1) {M : List (Mat n)} (hM : OnW D.Lo M)
    (hfix : M.prod *ᵥ D.V c = D.V c) :
    ∃ M', OnW D.Lo M' ∧ EquivK D.k (M ++ D.C c) (D.C c ++ M') := by
  by_cases hc1 : c.norm = 1
  · exact ⟨M, hM, EquivK.swap D.hk hM (D.C_on_t hc1) D.disj_Lo_t⟩
  have hmU := hM.prod_mem
  obtain ⟨g₁, g₂, W₂, hg1U, hg1S, hg2U, hg2S, hW, hq, hr, hWLo, hg2V, hm'S, r₁, r₂, hr₁, hr₂,
    h12, hW₂⟩ := straighten (lt_of_le_of_ne hc hc1) hmU hM.prod_supportedOn hfix
  have hm'U : g₂ * g₁ * M.prod ∈ unitaryGroup (Fin n) GaussRat :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hg2U hg1U) hmU
  obtain ⟨G₁, hG₁, hG₁p⟩ := exists_word_on D.hL (unitary_ct_mem hg1U) hg1S.conjTranspose
  obtain ⟨M'', hM'', hM''p⟩ := exists_word_on D.hL hm'U hm'S
  have hCon := D.C_on hc
  have hg2V' : g₂ᴴ *ᵥ D.V c = D.V c := ct_mulVec_of_mulVec hg2U hg2V
  obtain ⟨G₂, G₂', hG₂, hG₂p, hG₂', e3⟩ : D.Pushable c g₂ᴴ := by
    rcases D.hK with h5 | hK
    · obtain ⟨G₂, hG₂, hG₂p⟩ := exists_word_on D.hL (unitary_ct_mem hg2U) hg2S.conjTranspose
      obtain ⟨G₂', hG₂', e3⟩ := commute_C_small hc (by omega) hq hr hWLo hG₂
        (by rw [hG₂p]; exact hg2V')
      exact ⟨G₂, G₂', hG₂.mono hWLo, hG₂p, hG₂'.mono hWLo, e3⟩
    · subst hW₂
      exact pushable_of_key hK (lt_of_le_of_ne hc hc1) hr₁ hr₂ h12 (unitary_ct_mem hg2U)
        hg2S.conjTranspose hg2V'
  have e1 : EquivK D.k M (G₁ ++ G₂ ++ M'') := by
    refine D.IH _ _ hM (((hG₁.mono D.Lo2_sub).append hG₂).append (hM''.mono D.Lo2_sub)) ?_
    rw [List.prod_append, List.prod_append, hG₁p, hG₂p, hM''p,
      show g₁ᴴ * g₂ᴴ * (g₂ * g₁ * M.prod) = g₁ᴴ * ((g₂ᴴ * g₂) * g₁) * M.prod by
        simp only [mul_assoc],
      unitary_ct_mul hg2U, one_mul, unitary_ct_mul hg1U, one_mul]
  have e2 : EquivK D.k (M'' ++ D.C c) (D.C c ++ M'') :=
    EquivK.swap D.hk hM'' hCon D.disj_Lo2_tqr
  have e4 : EquivK D.k (G₁ ++ D.C c) (D.C c ++ G₁) := EquivK.swap D.hk hG₁ hCon D.disj_Lo2_tqr
  refine ⟨G₁ ++ G₂' ++ M'', ((hG₁.mono D.Lo2_sub).append hG₂').append (hM''.mono D.Lo2_sub), ?_⟩
  have s1 := e1.append_right (D.C c)
  have s2 := e2.append_left (G₁ ++ G₂)
  have s3 := e3.congr G₁ M''
  have s4 := e4.append_right (G₂' ++ M'')
  simp only [List.append_assoc] at s1 s2 s3 s4 ⊢
  exact s1.trans (s2.trans (s3.trans s4))

end Setup

end GaussRat
