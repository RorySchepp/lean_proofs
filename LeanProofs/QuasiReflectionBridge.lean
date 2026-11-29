import LeanProofs.Bridge
import LeanProofs.Archive.QuasiReflection.Main

/-!
# Bridge for quasi-reflections

The archive (`LeanProofs/Archive/QuasiReflection/`) proves over `GaussRat` that the
quasi-reflections generate `U_n(ℚ(i))` (`exists_qr_word`) and that any two words in them
with the same product are related by the length-2 relations `Table1`
(`tequiv_of_prod_eq`).  As for Theorems A and B, we transfer these to an abstract system
of quasi-reflection gates `QSys`, whose shape matches `QGate` in `MainTheorems`.
-/

open Matrix

namespace TwoLevel.Bridge

open GaussRat (Mat toComplex QRData IsQuasiReflection quasiRefl)

local notation "toC" => GaussRat.toComplex

variable {n : ℕ}

/-! ## Facts over `GaussRat` -/

/-- A quasi-reflection determines its eigenvalue and its line. -/
theorem qr_data_unique {a b : Fin n → GaussRat} {ℓ μ : GaussRat} (ha : QRData a ℓ)
    (hb : QRData b μ) (h : quasiRefl a ℓ = quasiRefl b μ) : μ = ℓ ∧ ∃ c : GaussRat, b = c • a := by
  have hμ1 : μ - 1 ≠ 0 := sub_ne_zero.mpr hb.ne_one
  have e1 : quasiRefl a ℓ *ᵥ b = μ • b := by rw [h]; exact GaussRat.quasiRefl_scales hb.ne_zero μ
  rw [GaussRat.quasiRefl_mulVec] at e1
  set k := (ℓ - 1) / GaussRat.inner a a * GaussRat.inner a b
  have hb' : b = (k / (μ - 1)) • a := by
    have : (μ - 1) • b = k • a := by rw [sub_smul, one_smul, ← e1]; abel
    rw [div_eq_mul_inv, mul_comm, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hμ1, one_smul]
  refine ⟨?_, _, hb'⟩
  have hc : k / (μ - 1) ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hb'; exact hb.ne_zero hb'
  have e2 : quasiRefl a ℓ *ᵥ b = ℓ • b := by
    rw [hb', mulVec_smul, GaussRat.quasiRefl_scales ha.ne_zero, smul_comm]
  have e3 : quasiRefl a ℓ *ᵥ b = μ • b := by rw [h]; exact GaussRat.quasiRefl_scales hb.ne_zero μ
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra hcon; push_neg at hcon; exact hb.ne_zero (funext hcon)
  have := congrFun (e2.symm.trans e3) i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  exact (mul_right_cancel₀ hi this).symm

/-- Linear independence of two Gaussian-rational vectors survives passing to `ℂ`. -/
theorem linIndep_toC {x y : Fin n → GaussRat} (h : LinearIndependent GaussRat ![x, y]) :
    LinearIndependent ℂ ![fun i => toC (x i), fun i => toC (y i)] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  -- some 2×2 minor is nonzero
  obtain ⟨i, j, hij⟩ : ∃ i j, x i * y j - x j * y i ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hx : x ≠ 0 := by
      intro hx0
      have := (h 1 0 (by simp [hx0])).1
      exact one_ne_zero this
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h'; push_neg at h'; exact hx (funext h')
    have := (h (y i) (-(x i)) (by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination -(hcon i j))).2
    exact hi (neg_eq_zero.mp this)
  intro s t hst
  have e1 := congrFun hst i
  have e2 := congrFun hst j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2
  have hD : toC (x i * y j - x j * y i) ≠ 0 :=
    (map_ne_zero_iff _ GaussRat.toComplex_injective).mpr hij
  simp only [map_sub, map_mul] at hD
  constructor
  · have : s * (toC (x i) * toC (y j) - toC (x j) * toC (y i)) = 0 := by
      linear_combination toC (y j) * e1 - toC (y i) * e2
    exact (mul_eq_zero.mp this).resolve_right hD
  · have : t * (toC (x i) * toC (y j) - toC (x j) * toC (y i)) = 0 := by
      linear_combination toC (x i) * e2 - toC (x j) * e1
    exact (mul_eq_zero.mp this).resolve_right hD

/-- Independence of `a, b` gives independence of `d • b, c • a` for `c, d ≠ 0`. -/
theorem linIndep_swap_smul {a b : Fin n → GaussRat} (h : LinearIndependent GaussRat ![a, b])
    {c d : GaussRat} (hc : c ≠ 0) (hd : d ≠ 0) : LinearIndependent GaussRat ![d • b, c • a] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  have := h (t * c) (s * d) (by rw [← hst, mul_smul, mul_smul]; abel)
  exact ⟨(mul_eq_zero.mp this.2).resolve_right hd, (mul_eq_zero.mp this.1).resolve_right hc⟩

theorem isGR_star {z : ℂ} (h : IsGR z) : IsGR (star z) := by
  obtain ⟨a, b, rfl⟩ := h
  refine ⟨a, -b, ?_⟩
  apply Complex.ext <;> simp

/-! ## Abstract quasi-reflection gates -/

/-- The shape of `QGate` in `MainTheorems`. -/
structure QSys (n : ℕ) (γ : Type) where
  v : γ → Fin n → ℂ
  μ : γ → ℂ
  hv : ∀ g, v g ≠ 0
  hvG : ∀ g i, IsGR (v g i)
  hμ : ∀ g, IsGR (μ g)
  hμ1 : ∀ g, ‖μ g‖ = 1
  hμne : ∀ g, μ g ≠ 1
  mkG : ∀ (w : Fin n → ℂ), w ≠ 0 → (∀ i, IsGR (w i)) → ∀ m : ℂ, IsGR m → ‖m‖ = 1 → m ≠ 1 → γ
  v_mkG : ∀ w hw hwG m hm hm1 hmne, v (mkG w hw hwG m hm hm1 hmne) = w
  μ_mkG : ∀ w hw hwG m hm hm1 hmne, μ (mkG w hw hwG m hm hm1 hmne) = m

namespace QSys

variable {γ : Type} (S : QSys n γ)

/-- The gate with Gaussian-rational data `(a, ℓ)`. -/
noncomputable def ofData {a : Fin n → GaussRat} {ℓ : GaussRat} (h : QRData a ℓ) : γ :=
  S.mkG (fun i => toC (a i))
    (fun h0 => h.ne_zero (funext fun i => (map_eq_zero_iff _ GaussRat.toComplex_injective).mp
      (congrFun h0 i)))
    (fun i => isGR_toC _) (toC ℓ) (isGR_toC _) (norm_toC_eq_one h.unit)
    (fun h1 => h.ne_one (GaussRat.toComplex_injective (by rw [h1, map_one])))

theorem v_ofData {a : Fin n → GaussRat} {ℓ : GaussRat} (h : QRData a ℓ) :
    S.v (S.ofData h) = fun i => toC (a i) := S.v_mkG ..

theorem μ_ofData {a : Fin n → GaussRat} {ℓ : GaussRat} (h : QRData a ℓ) :
    S.μ (S.ofData h) = toC ℓ := S.μ_mkG ..

/-- Every gate has Gaussian-rational data. -/
theorem data (g : γ) : ∃ (a : Fin n → GaussRat) (ℓ : GaussRat), QRData a ℓ ∧
    (fun i => toC (a i)) = S.v g ∧ toC ℓ = S.μ g := by
  choose a ha using fun i => exists_of_isGR (S.hvG g i)
  obtain ⟨ℓ, hℓ⟩ := exists_of_isGR (S.hμ g)
  refine ⟨a, ℓ, ⟨fun h0 => S.hv g ?_, ?_, fun h1 => S.hμne g ?_⟩, funext ha, hℓ⟩
  · funext i; rw [← ha i, h0]; simp
  · exact star_mul_self_of_norm (by rw [hℓ]; exact S.hμ1 g)
  · rw [← hℓ, h1, map_one]

/-- The gate chosen for a quasi-reflection matrix (as a list, empty for other matrices). -/
noncomputable def tr1 (G : Mat n) : List γ := by
  classical
  exact if h : IsQuasiReflection G then
    [S.ofData (Classical.choose_spec (Classical.choose_spec h)).1] else []

theorem tr1_spec {G : Mat n} (h : IsQuasiReflection G) :
    ∃ (a : Fin n → GaussRat) (ℓ : GaussRat) (hd : QRData a ℓ), G = quasiRefl a ℓ ∧
      S.tr1 G = [S.ofData hd] := by
  classical
  refine ⟨_, _, (Classical.choose_spec (Classical.choose_spec h)).1,
    (Classical.choose_spec (Classical.choose_spec h)).2, ?_⟩
  simp only [tr1, dif_pos h]

/-- Translate a list of quasi-reflection matrices (product left to right) into a word. -/
noncomputable def tr : List (Mat n) → List γ
  | [] => []
  | G :: l => tr l ++ S.tr1 G

theorem tr_append (l l' : List (Mat n)) : S.tr (l ++ l') = S.tr l' ++ S.tr l := by
  induction l with
  | nil => simp [tr]
  | cons G l ih => simp [tr, ih]

/-- The translated gate of `quasiRefl a ℓ` has eigenvalue `ℓ` and a line through `a`. -/
theorem tr1_qr {a : Fin n → GaussRat} {ℓ : GaussRat} (hd : QRData a ℓ) :
    ∃ g c, S.tr1 (quasiRefl a ℓ) = [g] ∧ S.μ g = toC ℓ ∧
      S.v g = (fun i => toC (c * a i)) ∧ c ≠ 0 := by
  obtain ⟨a', ℓ', hd', he, ht⟩ := S.tr1_spec ⟨a, ℓ, hd, rfl⟩
  obtain ⟨hℓ, c, hc⟩ := qr_data_unique hd hd' he
  refine ⟨_, c, ht, by rw [S.μ_ofData, hℓ], by rw [S.v_ofData, hc]; rfl, ?_⟩
  rintro rfl; rw [zero_smul] at hc; exact hd'.ne_zero hc

theorem parallel {a : Fin n → GaussRat} {c d : GaussRat} (hd : d ≠ 0) :
    ∃ e : ℂ, (fun i => toC (c * a i)) = e • fun i => toC (d * a i) := by
  refine ⟨toC (c / d), funext fun i => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← map_mul]
  congr 1; field_simp

section Words

variable (wm : List γ → Matrix (Fin n) (Fin n) ℂ) (hnil : wm [] = 1)
  (hcons : ∀ g w, wm (g :: w) = wm w * qr (S.v g) (S.μ g))
include hnil hcons

theorem wm_append (u w : List γ) : wm (u ++ w) = wm w * wm u := by
  induction u with
  | nil => rw [List.nil_append, hnil, mul_one]
  | cons g u ih => rw [List.cons_append, hcons, ih, hcons, mul_assoc]

theorem wm_single (g : γ) : wm [g] = qr (S.v g) (S.μ g) := by rw [hcons, hnil, one_mul]

theorem wm_ofData {a : Fin n → GaussRat} {ℓ : GaussRat} (h : QRData a ℓ) :
    wm [S.ofData h] = (quasiRefl a ℓ).map toC := by
  rw [S.wm_single wm hnil hcons, S.v_ofData, S.μ_ofData, map_quasiRefl]

/-- **Generation** for an abstract system of quasi-reflection gates. -/
theorem generation (M : Matrix (Fin n) (Fin n) ℂ) (hU : M ∈ unitaryGroup (Fin n) ℂ)
    (hG : ∀ i j, IsGR (M i j)) : ∃ w : List γ, wm w = M := by
  choose M' hM' using fun i j => exists_of_isGR (hG i j)
  have hmap : (Matrix.of M').map toC = M := by ext i j; exact hM' i j
  have hU' : Matrix.of M' ∈ unitaryGroup (Fin n) GaussRat :=
    GaussRat.map_toComplex_mem_unitaryGroup_iff.mp (by rw [hmap]; exact hU)
  obtain ⟨l, hl, hp⟩ := GaussRat.exists_qr_word hU'
  suffices H : ∀ l : List (Mat n), (∀ G ∈ l, IsQuasiReflection G) →
      ∃ w : List γ, wm w = l.prod.map toC by
    obtain ⟨w, hw⟩ := H l hl
    exact ⟨w, by rw [hw, hp, hmap]⟩
  intro l hl
  induction l with
  | nil => exact ⟨[], by rw [hnil, List.prod_nil, Matrix.map_one _ (map_zero _) (map_one _)]⟩
  | cons G l ih =>
    obtain ⟨w, hw⟩ := ih fun H hH => hl H (List.mem_cons_of_mem _ hH)
    obtain ⟨a, ℓ, hd, rfl⟩ := hl G List.mem_cons_self
    refine ⟨w ++ [S.ofData hd], ?_⟩
    rw [S.wm_append wm hnil hcons, S.wm_ofData wm hnil hcons, hw, List.prod_cons, Matrix.map_mul]

theorem wm_tr {l : List (Mat n)} (hl : ∀ G ∈ l, IsQuasiReflection G) :
    wm (S.tr l) = l.prod.map toC := by
  induction l with
  | nil => rw [tr, hnil, List.prod_nil, Matrix.map_one _ (map_zero _) (map_one _)]
  | cons G l ih =>
    obtain ⟨a, ℓ, hd, rfl, ht⟩ := S.tr1_spec (hl G List.mem_cons_self)
    rw [tr, ht, S.wm_append wm hnil hcons, S.wm_ofData wm hnil hcons,
      ih fun H hH => hl H (List.mem_cons_of_mem _ hH), List.prod_cons, Matrix.map_mul]

/-- **Relations** for an abstract system of quasi-reflection gates and any relation with
the closure properties of `QEquiv`. -/
theorem relations (R : List γ → List γ → Prop)
    (hmul : ∀ g h k, (∃ c : ℂ, S.v h = c • S.v g) → (∃ c : ℂ, S.v k = c • S.v g) →
      S.μ k = S.μ g * S.μ h → R [g, h] [k])
    (hinv : ∀ g h, (∃ c : ℂ, S.v h = c • S.v g) → S.μ h = star (S.μ g) → R [g, h] [])
    (hex : ∀ g h g' h', LinearIndependent ℂ ![S.v g, S.v h] → wm [g, h] = wm [g', h'] →
      R [g, h] [g', h'])
    (hrefl : ∀ w, R w w) (hsymm : ∀ {w w'}, R w w' → R w' w)
    (htrans : ∀ {w w' w''}, R w w' → R w' w'' → R w w'')
    (hleft : ∀ (p : List γ) {w w'}, R w w' → R (p ++ w) (p ++ w'))
    (hright : ∀ (q : List γ) {w w'}, R w w' → R (w ++ q) (w' ++ q))
    (w w' : List γ) (h : wm w = wm w') : R w w' := by
  -- two gates with parallel lines and the same eigenvalue are related
  have same : ∀ g g'', (∃ c : ℂ, S.v g'' = c • S.v g) → S.μ g'' = S.μ g → R [g] [g''] := by
    intro g g'' hpar hμ
    set k := S.mkG (S.v g'') (S.hv g'') (S.hvG g'') (star (S.μ g)) (isGR_star (S.hμ g))
      (by rw [norm_star]; exact S.hμ1 g) (fun h1 => S.hμne g (by
        rw [← star_star (S.μ g), h1, star_one]))
    have hkv : S.v k = S.v g'' := S.v_mkG ..
    have hkμ : S.μ k = star (S.μ g) := S.μ_mkG ..
    have r1 : R [k, g''] [] := hinv k g'' ⟨1, by rw [hkv, one_smul]⟩ (by rw [hkμ, star_star, hμ])
    have r2 : R [g, k] [] := hinv g k (by rw [hkv]; exact hpar) hkμ
    have := htrans (hleft [g] (hsymm r1)) (hright [g''] r2)
    simpa using this
  -- each archive relation step translates to related words
  have fwd : ∀ x y, GaussRat.TEquiv x y → R (S.tr x) (S.tr y) := by
    intro x y hxy
    induction hxy with
    | rel hr =>
      cases hr with
      | @mul a ℓ μ hℓ hμ hne =>
        obtain ⟨g1, c1, e1, m1, v1, -⟩ := S.tr1_qr hℓ
        obtain ⟨g2, c2, e2, m2, v2, hc2⟩ := S.tr1_qr hμ
        obtain ⟨g3, c3, e3, m3, v3, -⟩ := S.tr1_qr (hℓ.mul hμ hne)
        simp only [tr, e1, e2, e3, List.nil_append, List.singleton_append]
        refine hmul g2 g1 g3 (by rw [v1, v2]; exact QSys.parallel hc2)
          (by rw [v3, v2]; exact QSys.parallel hc2) ?_
        rw [m1, m2, m3, map_mul, mul_comm]
      | @inv a ℓ hℓ =>
        obtain ⟨g1, c1, e1, m1, v1, -⟩ := S.tr1_qr hℓ
        obtain ⟨g2, c2, e2, m2, v2, hc2⟩ := S.tr1_qr hℓ.conj
        simp only [tr, e1, e2, List.nil_append, List.singleton_append]
        refine hinv g2 g1 (by rw [v1, v2]; exact QSys.parallel hc2) ?_
        rw [m1, m2, GaussRat.toComplex_star, Complex.star_def, Complex.conj_conj]
      | @exchange a b c d ℓ μ ν ρ ha hb hc hd ind hprod =>
        obtain ⟨ga, ca, ea, ma, va, hca⟩ := S.tr1_qr ha
        obtain ⟨gb, cb, eb, mb, vb, hcb⟩ := S.tr1_qr hb
        obtain ⟨gc, cc, ec, mc, vc, -⟩ := S.tr1_qr hc
        obtain ⟨gd, cd, ed, md, vd, -⟩ := S.tr1_qr hd
        simp only [tr, ea, eb, ec, ed, List.nil_append, List.singleton_append]
        refine hex gb ga gd gc ?_ ?_
        · rw [va, vb]
          exact linIndep_toC (x := cb • b) (y := ca • a) (linIndep_swap_smul ind hca hcb)
        · have hl1 : ∀ G ∈ [quasiRefl a ℓ, quasiRefl b μ], IsQuasiReflection G := by
            simp [ha.isQuasiReflection, hb.isQuasiReflection]
          have hl2 : ∀ G ∈ [quasiRefl c ν, quasiRefl d ρ], IsQuasiReflection G := by
            simp [hc.isQuasiReflection, hd.isQuasiReflection]
          have w1 := S.wm_tr wm hnil hcons hl1
          have w2 := S.wm_tr wm hnil hcons hl2
          simp only [tr, ea, eb, ec, ed, List.nil_append, List.singleton_append,
            List.prod_cons, List.prod_nil, mul_one] at w1 w2
          rw [w1, w2, hprod]
    | refl => exact hrefl _
    | symm _ ih => exact hsymm ih
    | trans _ _ ih₁ ih₂ => exact htrans ih₁ ih₂
    | append _ _ ih₁ ih₂ =>
      rw [S.tr_append, S.tr_append]
      exact htrans (hright _ ih₂) (hleft _ ih₁)
  -- lift words to the archive
  choose A L hL hA hLμ using S.data
  let lift : List γ → List (Mat n) := fun w => (w.map fun g => quasiRefl (A g) (L g)).reverse
  have lift_cons : ∀ g w, lift (g :: w) = lift w ++ [quasiRefl (A g) (L g)] := by
    intro g w; simp [lift]
  have lift_qr : ∀ w, ∀ G ∈ lift w, IsQuasiReflection G := by
    intro w G hG
    simp only [lift, List.mem_reverse, List.mem_map] at hG
    obtain ⟨g, -, rfl⟩ := hG
    exact (hL g).isQuasiReflection
  have lift_prod : ∀ w, (lift w).prod.map toC = wm w := by
    intro w
    induction w with
    | nil => simp [lift, hnil, Matrix.map_one _ (map_zero _) (map_one _)]
    | cons g w ih =>
      rw [lift_cons, List.prod_append, Matrix.map_mul, ih, List.prod_singleton, map_quasiRefl,
        hA, hLμ, hcons]
  have back : ∀ w, R w (S.tr (lift w)) := by
    intro w
    induction w with
    | nil => simpa [lift, tr] using hrefl []
    | cons g w ih =>
      obtain ⟨g'', c, e, m, v, -⟩ := S.tr1_qr (hL g)
      have e1 : S.tr (lift (g :: w)) = [g''] ++ S.tr (lift w) := by
        rw [lift_cons, S.tr_append]; simp [tr, e]
      have hg : R [g] [g''] := same g g'' ⟨toC c, by
          rw [v, ← hA]; funext i; simp [map_mul]⟩ (by rw [m, hLμ])
      rw [e1, show g :: w = [g] ++ w from rfl]
      exact htrans (hright w hg) (hleft _ ih)
  have hprod : (lift w).prod = (lift w').prod :=
    Matrix.map_injective GaussRat.toComplex_injective
      (show (lift w).prod.map toC = (lift w').prod.map toC by rw [lift_prod, lift_prod, h])
  have hT := GaussRat.tequiv_of_prod_eq (lift_qr w) (lift_qr w') hprod
  exact htrans (back w) (htrans (fwd _ _ hT) (hsymm (back w')))

end Words

end QSys

end TwoLevel.Bridge
