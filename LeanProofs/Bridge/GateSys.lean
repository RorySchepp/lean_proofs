import LeanProofs.GaussRat.Complex
import LeanProofs.Relations.Main
import LeanProofs.Generation.Weight

/-!
# Bridge from the `GaussRat` development to the statements in `MainTheorems`

The files under `LeanProofs/GaussRat/`, `Words/`, `Generation/` and `Relations/` prove,
over the explicit field `GaussRat` (a model of `ℚ(i)`):

* `GaussRat.main_list`: every unitary is a product of two-level unitaries;
* `GaussRat.equiv5_of_prod_eq`: two words in two-level unitaries with the same
  product are related by rewrites on at most five wires.

`MainTheorems.lean` works instead with complex matrices with Gaussian-rational
entries, with a specific gate set (two-wire quasi-reflections and one-wire
phases, each with declared wires) and its own relation `≡₅`.

Since `MainTheorems.lean` imports this file, this file cannot import
it.  So we prove the two theorems here for an *abstract* gate
system `GateSys`, whose fields are exactly the shape of the gate data in
`MainTheorems`; the proofs there just instantiate it.
-/

open Matrix

namespace TwoLevel.Bridge

open GaussRat (Mat SupportedOn TwoLevelUnitary toComplex)

variable {n : ℕ}

/-! ## Gaussian rationals in `ℂ` -/

/-- Same as `TwoLevel.IsGaussianRat`. -/
def IsGR (z : ℂ) : Prop :=
  ∃ a b : ℚ, z = (a : ℂ) + (b : ℂ) * Complex.I

/-- Same as `TwoLevel.Gate.quasiReflection`. -/
noncomputable def qr (v : Fin n → ℂ) (μ : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  1 + ((μ - 1) / (star v ⬝ᵥ v)) • vecMulVec v (star v)

/-- Same as `TwoLevel.Gate.mapVector`. -/
def mv (j k : Fin n) (a b : ℂ) : Fin n → ℂ :=
  Pi.single j a + Pi.single k b

/-- Same as the matrix of `TwoLevel.Gate.phase`. -/
noncomputable def ph (j : Fin n) (c : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal (Function.update (fun _ => (1 : ℂ)) j c)

local notation "toC" => GaussRat.toComplex

theorem isGR_toC (z : GaussRat) : IsGR (toC z) :=
  ⟨z.re, z.im, by apply Complex.ext <;> simp⟩

theorem exists_of_isGR {z : ℂ} (h : IsGR z) : ∃ z' : GaussRat, toC z' = z := by
  obtain ⟨a, b, rfl⟩ := h
  exact ⟨⟨a, b⟩, by apply Complex.ext <;> simp⟩

theorem normSq_toC (z : GaussRat) : Complex.normSq (toC z) = ((z.norm : ℚ) : ℝ) :=
  (GaussRat.toComplex_norm z).symm

theorem norm_toC_eq_one {μ : GaussRat} (h : star μ * μ = 1) : ‖toC μ‖ = 1 := by
  rw [GaussRat.star_mul_eq, ← Rat.cast_one, GaussRat.ratCast_inj] at h
  have h1 : Complex.normSq (toC μ) = 1 := by rw [normSq_toC, h]; simp
  rw [Complex.normSq_eq_norm_sq] at h1
  have h2 := norm_nonneg (toC μ)
  nlinarith

theorem star_mul_self_of_norm {μ : GaussRat} (h : ‖toC μ‖ = 1) : star μ * μ = 1 := by
  have h1 : Complex.normSq (toC μ) = 1 := by rw [Complex.normSq_eq_norm_sq, h]; norm_num
  rw [normSq_toC] at h1
  have h2 : μ.norm = 1 := by exact_mod_cast h1
  rw [GaussRat.star_mul_eq, h2, Rat.cast_one]

theorem toC_inner (d : Fin n → GaussRat) :
    toC (GaussRat.inner d d) = star (fun i => toC (d i)) ⬝ᵥ (fun i => toC (d i)) := by
  simp [GaussRat.inner, dotProduct, map_sum, GaussRat.toComplex_star, Complex.star_def]

theorem map_quasiRefl (d : Fin n → GaussRat) (μ : GaussRat) :
    (GaussRat.quasiRefl d μ).map toC = qr (fun i => toC (d i)) (toC μ) := by
  ext a b
  rw [Matrix.map_apply, GaussRat.quasiRefl_apply, qr]
  simp only [add_apply, smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul, map_add,
    map_mul, map_div₀, map_sub, map_one, ← toC_inner, GaussRat.toComplex_star, Complex.star_def]
  congr 1
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem map_diag_update (j : Fin n) (c : GaussRat) :
    (diagonal (Function.update (fun _ => (1 : GaussRat)) j c)).map toC = ph j (toC c) := by
  rw [ph, diagonal_map (map_zero _)]
  congr 1
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-! ## Facts about two-level unitaries over `GaussRat` -/

theorem mulVec_e_apply (H : Mat n) (a b : Fin n) : (H *ᵥ GaussRat.e b) a = H a b := by
  rw [mulVec_single_one]; rfl

/-- A unitary supported on `T` that fixes `e k` is supported on `T.erase k`. -/
theorem supportedOn_erase {H : Mat n} (hU : H ∈ unitaryGroup (Fin n) GaussRat)
    {T : Finset (Fin n)} (hS : SupportedOn H T) {k : Fin n}
    (hfix : H *ᵥ GaussRat.e k = GaussRat.e k) : SupportedOn H (T.erase k) := by
  intro a b hab
  rcases hab with ha | hb
  · by_cases haT : a ∈ T
    · have hak : a = k := by
        by_contra h; exact ha (Finset.mem_erase.mpr ⟨h, haT⟩)
      subst hak
      by_cases hbk : b = a
      · subst hbk
        have := congrFun hfix b
        rw [mulVec_e_apply] at this
        rw [this]; simp
      · have := GaussRat.unitary_mulVec_single_apply hU (Ne.symm hbk) hfix
        rw [mulVec_e_apply] at this
        rw [this, Matrix.one_apply, if_neg (Ne.symm hbk)]
    · exact hS a b (Or.inl haT)
  · by_cases hbT : b ∈ T
    · have hbk : b = k := by
        by_contra h; exact hb (Finset.mem_erase.mpr ⟨h, hbT⟩)
      subst hbk
      have := congrFun hfix a
      rw [mulVec_e_apply] at this
      rw [this, Matrix.one_apply]; simp [GaussRat.e, Pi.single_apply]
    · exact hS a b (Or.inr hbT)

/-- The actual support of a matrix: the wires where it differs from the identity. -/
noncomputable def asupp (G : Mat n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun a => ∃ b, G a b ≠ (1 : Mat n) a b ∨ G b a ≠ (1 : Mat n) b a

theorem supportedOn_asupp (G : Mat n) : SupportedOn G (asupp G) := by
  classical
  intro a b hab
  by_contra hne
  rcases hab with ha | hb
  · exact ha (by simp only [asupp, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨b, Or.inl hne⟩)
  · exact hb (by simp only [asupp, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨a, Or.inr hne⟩)

theorem asupp_subset {G : Mat n} {W : Finset (Fin n)} (h : SupportedOn G W) : asupp G ⊆ W := by
  classical
  intro a ha
  simp only [asupp, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  obtain ⟨b, hb⟩ := ha
  by_contra haW
  rcases hb with hb | hb
  · exact hb (h a b (Or.inl haW))
  · exact hb (h b a (Or.inr haW))

/-- A quasi-reflection along a vector on at most two wires is supported on that vector's
support. -/
theorem quasiRefl_supportedOn_supp (d : Fin n → GaussRat) (μ : GaussRat) :
    SupportedOn (GaussRat.quasiRefl d μ) (GaussRat.supp d) := by
  intro a b hab
  rw [GaussRat.quasiRefl_apply]
  rcases hab with ha | hb
  · rw [GaussRat.not_mem_supp.mp ha]; simp
  · rw [GaussRat.not_mem_supp.mp hb]; simp

/-- A nontrivial quasi-reflection moves every coordinate of its vector. -/
theorem supp_subset_asupp {d : Fin n → GaussRat} {μ : GaussRat}
    (h1 : GaussRat.quasiRefl d μ ≠ 1) : GaussRat.supp d ⊆ asupp (GaussRat.quasiRefl d μ) := by
  intro i hi
  by_contra hia
  have hii := supportedOn_asupp (GaussRat.quasiRefl d μ) i i (Or.inl hia)
  rw [GaussRat.quasiRefl_apply, add_eq_left] at hii
  have hdi : d i ≠ 0 := GaussRat.mem_supp.mp hi
  have hd0 : d ≠ 0 := fun h => hdi (by rw [h]; rfl)
  have hD := GaussRat.inner_self_ne_zero hd0
  have hsd : star (d i) ≠ 0 := by rwa [ne_eq, star_eq_zero]
  rcases mul_eq_zero.mp hii with h | h
  · rcases div_eq_zero_iff.mp h with h | h
    · apply h1
      rw [sub_eq_zero.mp h]
      simp [GaussRat.quasiRefl]
    · exact hD h
  · exact mul_ne_zero hdi hsd h

theorem card_asupp {G : Mat n} (h : TwoLevelUnitary G) : (asupp G).card ≤ 2 := by
  obtain ⟨-, S, hS, hG⟩ := h
  exact (Finset.card_le_card (asupp_subset hG)).trans hS

theorem diag_mem_unitaryGroup (j : Fin n) {c : GaussRat} (hc : star c * c = 1) :
    diagonal (Function.update (fun _ => (1 : GaussRat)) j c) ∈ unitaryGroup (Fin n) GaussRat := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one]
  congr 1
  funext i
  by_cases h : i = j
  · subst h; simp only [Function.update_self, Pi.star_apply, Pi.mul_apply]; rw [mul_comm]; exact hc
  · simp [h]

theorem diag_supportedOn (j : Fin n) (c : GaussRat) :
    SupportedOn (diagonal (Function.update (fun _ => (1 : GaussRat)) j c)) {j} := by
  intro a b hab
  rw [diagonal_apply, Matrix.one_apply]
  by_cases hab' : a = b
  · subst hab'
    have : a ≠ j := by rcases hab with h | h <;> simpa using h
    simp [this]
  · simp [hab']

/-- A unitary supported on `{j}` is diagonal with one entry `G j j` of norm one. -/
theorem eq_diag_of_supportedOn_single {G : Mat n} (hU : G ∈ unitaryGroup (Fin n) GaussRat)
    {j : Fin n} (hS : SupportedOn G {j}) :
    G = diagonal (Function.update (fun _ => (1 : GaussRat)) j (G j j)) ∧ star (G j j) * G j j = 1 := by
  have hG : G = diagonal (Function.update (fun _ => (1 : GaussRat)) j (G j j)) := by
    refine Matrix.ext fun a b => ?_
    rw [diagonal_apply]
    by_cases ha : a = j
    · by_cases hb : b = j
      · subst ha hb; simp
      · rw [hS a b (Or.inr (by simpa using hb)), Matrix.one_apply]
        have : a ≠ b := fun h => hb (h ▸ ha)
        simp [this]
    · rw [hS a b (Or.inl (by simpa using ha)), Matrix.one_apply]
      split_ifs with h
      · subst h; simp [ha]
      · rfl
  refine ⟨hG, ?_⟩
  have h1 := GaussRat.unitary_ct_mul hU
  rw [hG, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one] at h1
  have := congrFun (diagonal_injective h1) j
  simpa using this

/-! ## Abstract gate systems -/

/-- The shape of the gate data in `MainTheorems`: maps on two wires and phases on one
wire, with their matrices and declared wires. -/
structure GateSys (n : ℕ) (γ : Type) where
  mat : γ → Matrix (Fin n) (Fin n) ℂ
  wires : γ → Finset (Fin n)
  mkMap : ∀ (j k : Fin n), j ≠ k → ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) → IsGR a → IsGR b →
    ∀ μ : ℂ, IsGR μ → ‖μ‖ = 1 → γ
  mat_map : ∀ j k hjk a b hab ha hb μ hμ hμ1,
    mat (mkMap j k hjk a b hab ha hb μ hμ hμ1) = qr (mv j k a b) μ
  wires_map : ∀ j k hjk a b hab ha hb μ hμ hμ1,
    wires (mkMap j k hjk a b hab ha hb μ hμ hμ1) = {j, k}
  mkPhase : ∀ (j : Fin n) (c : ℂ), IsGR c → ‖c‖ = 1 → γ
  mat_phase : ∀ j c hc hc1, mat (mkPhase j c hc hc1) = ph j c
  wires_phase : ∀ j c hc hc1, wires (mkPhase j c hc hc1) = {j}

namespace GateSys

variable {γ : Type} (S : GateSys n γ)

theorem exists_map_gate {j k : Fin n} (hjk : j ≠ k) {d : Fin n → GaussRat}
    (hd : GaussRat.supp d ⊆ {j, k}) (hd0 : d ≠ 0) {μ : GaussRat} (hμ : star μ * μ = 1) :
    ∃ g : γ, S.mat g = (GaussRat.quasiRefl d μ).map toC ∧ S.wires g = {j, k} := by
  have hout : ∀ i, i ≠ j → i ≠ k → d i = 0 := fun i hij hik =>
    GaussRat.eq_zero_of_not_mem_supp hd (by simp [hij, hik])
  have hab : toC (d j) ≠ 0 ∨ toC (d k) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hd0
    funext i
    by_cases hij : i = j
    · subst hij; exact (map_eq_zero_iff _ GaussRat.toComplex_injective).mp h.1
    by_cases hik : i = k
    · subst hik; exact (map_eq_zero_iff _ GaussRat.toComplex_injective).mp h.2
    exact hout i hij hik
  refine ⟨S.mkMap j k hjk (toC (d j)) (toC (d k)) hab (isGR_toC _) (isGR_toC _) (toC μ)
    (isGR_toC _) (norm_toC_eq_one hμ), ?_, S.wires_map ..⟩
  rw [S.mat_map, map_quasiRefl]
  congr 1
  funext i
  simp only [mv, Pi.add_apply, Pi.single_apply]
  by_cases hij : i = j
  · subst hij; simp [hjk]
  by_cases hik : i = k
  · subst hik; simp [hij]
  simp [hij, hik, hout i hij hik]

theorem exists_phase_gate (j : Fin n) {c : GaussRat} (hc : star c * c = 1) :
    ∃ g : γ, S.mat g = (diagonal (Function.update (fun _ => (1 : GaussRat)) j c)).map toC ∧
      S.wires g = {j} :=
  ⟨S.mkPhase j (toC c) (isGR_toC c) (norm_toC_eq_one hc), by rw [S.mat_phase, map_diag_update],
    S.wires_phase ..⟩

/-- Every gate is the image of a two-level unitary over `GaussRat` supported on its
declared wires. -/
theorem lift_gate
    (hcases : ∀ g : γ, (∃ j k hjk a b hab ha hb μ hμ hμ1, g = S.mkMap j k hjk a b hab ha hb μ hμ hμ1) ∨
      (∃ j c hc hc1, g = S.mkPhase j c hc hc1)) (g : γ) :
    ∃ G : Mat n, TwoLevelUnitary G ∧ SupportedOn G (S.wires g) ∧ G.map toC = S.mat g := by
  rcases hcases g with ⟨j, k, hjk, a, b, hab, ha, hb, μ, hμ, hμ1, rfl⟩ | ⟨j, c, hc, hc1, rfl⟩
  · obtain ⟨a', rfl⟩ := exists_of_isGR ha
    obtain ⟨b', rfl⟩ := exists_of_isGR hb
    obtain ⟨μ', rfl⟩ := exists_of_isGR hμ
    have hμ' := star_mul_self_of_norm hμ1
    set d : Fin n → GaussRat := Pi.single j a' + Pi.single k b'
    have hsupp : GaussRat.supp d ⊆ {j, k} := by
      apply GaussRat.supp_subset_of
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [d, hi.1, hi.2]
    have hS : SupportedOn (GaussRat.quasiRefl d μ') {j, k} :=
      (GaussRat.quasiRefl_supportedOn d μ').mono hsupp
    refine ⟨GaussRat.quasiRefl d μ', ⟨GaussRat.quasiRefl_mem_unitaryGroup d hμ', {j, k},
      Finset.card_le_two, hS⟩, by rw [S.wires_map]; exact hS, ?_⟩
    rw [S.mat_map, map_quasiRefl]
    congr 1
    funext i
    simp only [d, mv, Pi.add_apply, Pi.single_apply, map_add]
    split_ifs <;> simp
  · obtain ⟨c', rfl⟩ := exists_of_isGR hc
    have hc' := star_mul_self_of_norm hc1
    refine ⟨_, ⟨diag_mem_unitaryGroup j hc', {j}, by simp, diag_supportedOn j c'⟩,
      by rw [S.wires_phase]; exact diag_supportedOn j c', ?_⟩
    rw [S.mat_phase, map_diag_update]

theorem card_wires
    (hcases : ∀ g : γ, (∃ j k hjk a b hab ha hb μ hμ hμ1, g = S.mkMap j k hjk a b hab ha hb μ hμ hμ1) ∨
      (∃ j c hc hc1, g = S.mkPhase j c hc hc1)) (g : γ) : (S.wires g).card ≤ 2 := by
  rcases hcases g with ⟨j, k, hjk, a, b, hab, ha, hb, μ, hμ, hμ1, rfl⟩ | ⟨j, c, hc, hc1, rfl⟩
  · rw [S.wires_map]; exact Finset.card_le_two
  · rw [S.wires_phase]; simp

section Words

variable (wm : List γ → Matrix (Fin n) (Fin n) ℂ) (hnil : wm [] = 1)
  (hcons : ∀ g w, wm (g :: w) = wm w * S.mat g)
include hnil hcons

theorem wm_append (u v : List γ) : wm (u ++ v) = wm v * wm u := by
  induction u with
  | nil => rw [List.nil_append, hnil, mul_one]
  | cons g u ih => rw [List.cons_append, hcons, ih, hcons, mul_assoc]

theorem wm_single (g : γ) : wm [g] = S.mat g := by
  rw [hcons, hnil, one_mul]

/-- A unitary supported on at most one wire `j` is a word on `{j}`. -/
theorem dec_one {G : Mat n} (hU : G ∈ unitaryGroup (Fin n) GaussRat) {T : Finset (Fin n)}
    (hT : T.card ≤ 1) (hS : SupportedOn G T) :
    ∃ u : List γ, wm u = G.map toC ∧ (∀ g ∈ u, S.wires g ⊆ T) ∧ u.length ≤ 1 := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · refine ⟨[], ?_, by simp, by simp⟩
    have : G = 1 := Matrix.ext fun a b => by exact hS a b (Or.inl (Finset.notMem_empty a))
    rw [hnil, this, Matrix.map_one _ (map_zero _) (map_one _)]
  · have hTj : T = {j} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hj, fun x hx => Finset.card_le_one.mp hT x hx j hj⟩
    subst hTj
    obtain ⟨hG, hc⟩ := eq_diag_of_supportedOn_single hU hS
    obtain ⟨g, hg, hw⟩ := S.exists_phase_gate j hc
    refine ⟨[g], ?_, by simp [hw], by simp⟩
    rw [S.wm_single wm hnil hcons, hg, ← hG]

/-- A unitary supported on at most two wires is a word on those wires. -/
theorem dec_two {G : Mat n} (hU : G ∈ unitaryGroup (Fin n) GaussRat) {T : Finset (Fin n)}
    (hT : T.card ≤ 2) (hS : SupportedOn G T) :
    ∃ u : List γ, wm u = G.map toC ∧ (∀ g ∈ u, S.wires g ⊆ T) ∧ u.length ≤ 2 := by
  rcases Nat.lt_or_ge T.card 2 with hlt | hge
  · obtain ⟨u, hu, hw, hl⟩ := S.dec_one wm hnil hcons hU (by omega) hS
    exact ⟨u, hu, hw, by omega⟩
  obtain ⟨j, k, hjk, rfl⟩ := Finset.card_eq_two.mp (le_antisymm hT hge)
  have hk : k ∈ ({j, k} : Finset (Fin n)) := by simp
  set x := G *ᵥ GaussRat.e k with hx
  have hxsupp : GaussRat.supp x ⊆ {j, k} := by
    apply GaussRat.supp_subset_of
    intro i hi
    rw [hx, mulVec_e_apply, hS i k (Or.inl hi), Matrix.one_apply]
    have : i ≠ k := fun h => hi (h ▸ hk)
    simp [this]
  have hxunit : GaussRat.IsUnitVec x :=
    GaussRat.isUnitVec_unitary hU (GaussRat.isUnitVec_single k)
  -- reduce to the case of a unitary fixing `e k`
  have hfinish : ∀ H : Mat n, H ∈ unitaryGroup (Fin n) GaussRat → SupportedOn H {j, k} →
      H *ᵥ GaussRat.e k = GaussRat.e k →
      ∃ u : List γ, wm u = H.map toC ∧ (∀ g ∈ u, S.wires g ⊆ {j, k}) ∧ u.length ≤ 1 := by
    intro H hHU hHS hHfix
    obtain ⟨u, hu, hw, hl⟩ := S.dec_one wm hnil hcons hHU
      (by rw [Finset.card_erase_of_mem hk, Finset.card_pair hjk]) (supportedOn_erase hHU hHS hHfix)
    exact ⟨u, hu, fun g hg => (hw g hg).trans (Finset.erase_subset _ _), hl⟩
  by_cases hxe : x = GaussRat.e k
  · obtain ⟨u, hu, hw, hl⟩ := hfinish G hU hS hxe
    exact ⟨u, hu, hw, by omega⟩
  have hne : x ≠ GaussRat.e k := hxe
  have hxy : GaussRat.inner x x = GaussRat.inner (GaussRat.e k) (GaussRat.e k) := by
    rw [GaussRat.inner_self, GaussRat.inner_self, hxunit, GaussRat.isUnitVec_single k]
  set Q := GaussRat.gate x (GaussRat.e k)
  have hQU : Q ∈ unitaryGroup (Fin n) GaussRat := GaussRat.gate_mem_unitaryGroup hne hxy
  have hesupp : GaussRat.supp (GaussRat.e k) ⊆ {j, k} :=
    (GaussRat.supp_single_subset k 1).trans (by simp)
  have hdiff : GaussRat.diffSet x (GaussRat.e k) ⊆ {j, k} := by
    intro i hi
    simp only [GaussRat.diffSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra hiT
    exact hi (by rw [GaussRat.eq_zero_of_not_mem_supp hxsupp hiT,
      GaussRat.eq_zero_of_not_mem_supp hesupp hiT])
  have hQS : SupportedOn Q {j, k} := (GaussRat.gate_supportedOn _ _).mono hdiff
  obtain ⟨u, hu, hw, hl⟩ := hfinish (Q * G) (Submonoid.mul_mem _ hQU hU) (hQS.mul hS)
    (by rw [← mulVec_mulVec, ← hx]; exact GaussRat.gate_mulVec hne hxy)
  -- the inverse of `Q` is a map
  have hd0 : GaussRat.e k - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hdsupp : GaussRat.supp (GaussRat.e k - x) ⊆ {j, k} := by
    apply GaussRat.supp_subset_of
    intro i hi
    simp [GaussRat.eq_zero_of_not_mem_supp hxsupp hi, GaussRat.eq_zero_of_not_mem_supp hesupp hi]
  have hμ : star (star (GaussRat.gateMu x (GaussRat.e k))) * star (GaussRat.gateMu x (GaussRat.e k))
      = 1 := by
    rw [star_star, mul_comm]; exact GaussRat.star_gateMu_mul_self hne hxy
  obtain ⟨g, hg, hgw⟩ := S.exists_map_gate hjk hdsupp hd0 hμ
  refine ⟨u ++ [g], ?_, ?_, by simp; omega⟩
  · have hQinv : Qᴴ = GaussRat.quasiRefl (GaussRat.e k - x)
        (star (GaussRat.gateMu x (GaussRat.e k))) := GaussRat.quasiRefl_conjTranspose _ _
    rw [S.wm_append wm hnil hcons, S.wm_single wm hnil hcons, hu, hg, ← hQinv,
      ← Matrix.map_mul, ← mul_assoc, GaussRat.unitary_ct_mul hQU, one_mul]
  · intro g' hg'
    rcases List.mem_append.mp hg' with h | h
    · exact hw g' h
    · rw [List.mem_singleton.mp h, hgw]

/-- A two-level unitary is a word of at most `wt G` gates (one when it is a gate) on its actual
support. -/
theorem dec_wt {G : Mat n} (h : TwoLevelUnitary G) :
    ∃ u : List γ, wm u = G.map toC ∧ (∀ g ∈ u, S.wires g ⊆ asupp G) ∧ u.length ≤ GaussRat.wt G := by
  classical
  by_cases hG : GaussRat.IsGt G
  · rw [GaussRat.wt_of_isGt hG]
    by_cases hc : (asupp G).card ≤ 1
    · exact S.dec_one wm hnil hcons h.1 hc (supportedOn_asupp G)
    obtain ⟨d, μ, hμ, hd, rfl⟩ := hG
    have h1 : GaussRat.quasiRefl d μ ≠ 1 := by
      rintro h1; rw [h1] at hc
      apply hc
      have : asupp (1 : Mat n) = ∅ := Finset.subset_empty.mp
        (asupp_subset (fun a b _ => rfl))
      simp [this]
    have hsub := supp_subset_asupp h1
    have hsub' := asupp_subset (quasiRefl_supportedOn_supp d μ)
    have heq : GaussRat.supp d = asupp (GaussRat.quasiRefl d μ) := le_antisymm hsub hsub'
    have h2 : (GaussRat.supp d).card = 2 := by rw [heq] at hd ⊢; omega
    obtain ⟨j, k, hjk, hjk'⟩ := Finset.card_eq_two.mp h2
    have hd0 : d ≠ 0 := by
      intro h0; rw [h0] at h2; simp [GaussRat.supp] at h2
    obtain ⟨g, hg, hgw⟩ := S.exists_map_gate hjk hjk'.le hd0 hμ
    refine ⟨[g], by rw [S.wm_single wm hnil hcons, hg], ?_, by simp⟩
    intro g' hg'
    rw [List.mem_singleton.mp hg', hgw, ← hjk', heq]
  · obtain ⟨u, hu, hw, hl⟩ := S.dec_two wm hnil hcons h.1 (card_asupp h) (supportedOn_asupp G)
    refine ⟨u, hu, hw, ?_⟩
    simp only [GaussRat.wt, hG, ↓reduceIte]; exact hl

/-- Decomposition of a two-level unitary into gates on its actual support. -/
noncomputable def dec (G : Mat n) : List γ := by
  classical
  exact if h : TwoLevelUnitary G then Classical.choose (S.dec_wt wm hnil hcons h) else []

theorem dec_spec {G : Mat n} (h : TwoLevelUnitary G) :
    wm (S.dec wm hnil hcons G) = G.map toC ∧
      ∀ W, SupportedOn G W → ∀ g ∈ S.dec wm hnil hcons G, S.wires g ⊆ W := by
  classical
  have hs := Classical.choose_spec (S.dec_wt wm hnil hcons h)
  simp only [dec, dif_pos h]
  exact ⟨hs.1, fun W hW g hg => (hs.2.1 g hg).trans (asupp_subset hW)⟩

theorem dec_length_wt {G : Mat n} (h : TwoLevelUnitary G) :
    (S.dec wm hnil hcons G).length ≤ GaussRat.wt G := by
  classical
  have hs := Classical.choose_spec (S.dec_wt wm hnil hcons h)
  simp only [dec, dif_pos h]
  exact hs.2.2

/-- Translate a list of two-level unitaries (product taken left to right) into a word. -/
noncomputable def tr : List (Mat n) → List γ
  | [] => []
  | G :: l => tr l ++ S.dec wm hnil hcons G

theorem tr_append (l l' : List (Mat n)) :
    S.tr wm hnil hcons (l ++ l') = S.tr wm hnil hcons l' ++ S.tr wm hnil hcons l := by
  induction l with
  | nil => simp [tr]
  | cons G l ih => simp [tr, ih]

theorem wm_tr {l : List (Mat n)} (hl : ∀ G ∈ l, TwoLevelUnitary G) :
    wm (S.tr wm hnil hcons l) = l.prod.map toC := by
  induction l with
  | nil => rw [tr, hnil, List.prod_nil, Matrix.map_one _ (map_zero _) (map_one _)]
  | cons G l ih =>
    rw [tr, S.wm_append wm hnil hcons, (S.dec_spec wm hnil hcons (hl G List.mem_cons_self)).1,
      ih fun H hH => hl H (List.mem_cons_of_mem _ hH), List.prod_cons, Matrix.map_mul]

theorem wires_tr {l : List (Mat n)} {W : Finset (Fin n)}
    (hl : ∀ G ∈ l, TwoLevelUnitary G ∧ SupportedOn G W) :
    ∀ g ∈ S.tr wm hnil hcons l, S.wires g ⊆ W := by
  induction l with
  | nil => simp [tr]
  | cons G l ih =>
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact ih (fun H hH => hl H (List.mem_cons_of_mem _ hH)) g h
    · exact (S.dec_spec wm hnil hcons (hl G List.mem_cons_self).1).2 W
        (hl G List.mem_cons_self).2 g h

/-! ## The two theorems for an abstract gate system -/

/-- **Theorem A** for an abstract gate system. -/
theorem generation (hL : GaussRat.Legendre) (M : Matrix (Fin n) (Fin n) ℂ)
    (hU : M ∈ unitaryGroup (Fin n) ℂ) (hG : ∀ i j, IsGR (M i j)) : ∃ w : List γ, wm w = M := by
  choose M' hM' using fun i j => exists_of_isGR (hG i j)
  have hmap : (Matrix.of M').map toC = M := by ext i j; exact hM' i j
  have hU' : Matrix.of M' ∈ unitaryGroup (Fin n) GaussRat :=
    GaussRat.map_toComplex_mem_unitaryGroup_iff.mp (by rw [hmap]; exact hU)
  obtain ⟨l, hl, hp⟩ := GaussRat.main_list hL hU'
  exact ⟨S.tr wm hnil hcons l, by rw [S.wm_tr wm hnil hcons hl, hp, hmap]⟩

/-- **Theorem B** with `k` wires for an abstract gate system and any relation with the
closure properties of `≡₅` (with `k` in place of `5`), given Theorem B with `k` wires over
`GaussRat` (`hE`). -/
theorem relationsK (k : ℕ) (hk : 2 ≤ k)
    (hE : ∀ {x y : List (Mat n)}, (∀ G ∈ x, TwoLevelUnitary G) → (∀ G ∈ y, TwoLevelUnitary G) →
      x.prod = y.prod → GaussRat.EquivK k x y)
    (hcases : ∀ g : γ, (∃ j k hjk a b hab ha hb μ hμ hμ1, g = S.mkMap j k hjk a b hab ha hb μ hμ hμ1) ∨
      (∃ j c hc hc1, g = S.mkPhase j c hc hc1))
    (R : List γ → List γ → Prop)
    (hrw : ∀ (s s' : List γ) (T : Finset (Fin n)), T.card ≤ k → (∀ g ∈ s, S.wires g ⊆ T) →
      (∀ g ∈ s', S.wires g ⊆ T) → wm s = wm s' → R s s')
    (hrefl : ∀ w, R w w) (hsymm : ∀ {w w'}, R w w' → R w' w)
    (htrans : ∀ {w w' w''}, R w w' → R w' w'' → R w w'')
    (hleft : ∀ (p : List γ) {w w'}, R w w' → R (p ++ w) (p ++ w'))
    (hright : ∀ (q : List γ) {w w'}, R w w' → R (w ++ q) (w' ++ q))
    (w w' : List γ) (h : wm w = wm w') : R w w' := by
  choose L hL2 hLS hLmat using S.lift_gate hcases
  let lift : List γ → List (Mat n) := fun w => (w.map L).reverse
  have lift_cons : ∀ g w, lift (g :: w) = lift w ++ [L g] := by
    intro g w; simp [lift]
  have lift_two : ∀ w, ∀ G ∈ lift w, TwoLevelUnitary G := by
    intro w G hG
    simp only [lift, List.mem_reverse, List.mem_map] at hG
    obtain ⟨g, -, rfl⟩ := hG
    exact hL2 g
  have lift_prod : ∀ w, (lift w).prod.map toC = wm w := by
    intro w
    induction w with
    | nil => simp [lift, hnil, Matrix.map_one _ (map_zero _) (map_one _)]
    | cons g w ih => rw [lift_cons, List.prod_append, Matrix.map_mul, ih, List.prod_singleton,
        hLmat, hcons]
  -- each word is related to the translation of its lift
  have back : ∀ w, R w (S.tr wm hnil hcons (lift w)) := by
    intro w
    induction w with
    | nil => simpa [lift, tr] using hrefl []
    | cons g w ih =>
      have e1 : S.tr wm hnil hcons (lift (g :: w)) =
          S.dec wm hnil hcons (L g) ++ S.tr wm hnil hcons (lift w) := by
        rw [lift_cons, S.tr_append]; simp [tr]
      have hspec := S.dec_spec wm hnil hcons (hL2 g)
      have hg : R [g] (S.dec wm hnil hcons (L g)) :=
        hrw _ _ (S.wires g) ((S.card_wires hcases g).trans hk)
          (by simp) (hspec.2 _ (hLS g))
          (by rw [S.wm_single wm hnil hcons, hspec.1, hLmat])
      rw [e1, show g :: w = [g] ++ w from rfl]
      exact htrans (hright w hg) (hleft _ ih)
  -- words equivalent over `GaussRat` translate to related words
  have fwd : ∀ x y, GaussRat.EquivK k x y →
      R (S.tr wm hnil hcons x) (S.tr wm hnil hcons y) := by
    intro x y hxy
    induction hxy with
    | rel hr =>
      obtain ⟨W, hW, hx, hy, hp⟩ := hr
      exact hrw _ _ W hW (S.wires_tr wm hnil hcons hx) (S.wires_tr wm hnil hcons hy)
        (by rw [S.wm_tr wm hnil hcons (fun G hG => (hx G hG).1),
          S.wm_tr wm hnil hcons (fun G hG => (hy G hG).1), hp])
    | refl => exact hrefl _
    | symm _ ih => exact hsymm ih
    | trans _ _ ih₁ ih₂ => exact htrans ih₁ ih₂
    | append _ _ ih₁ ih₂ =>
      rw [S.tr_append, S.tr_append]
      exact htrans (hright _ ih₂) (hleft _ ih₁)
  have hprod : (lift w).prod = (lift w').prod := by
    exact Matrix.map_injective GaussRat.toComplex_injective
      (show (lift w).prod.map toC = (lift w').prod.map toC by rw [lift_prod, lift_prod, h])
  have h5 := hE (lift_two w) (lift_two w') hprod
  exact htrans (back w) (htrans (fwd _ _ h5) (hsymm (back w')))

/-- **Theorem B** for an abstract gate system and any relation with the closure
properties of `≡₅`. -/
theorem relations (hL : GaussRat.Legendre)
    (hcases : ∀ g : γ, (∃ j k hjk a b hab ha hb μ hμ hμ1, g = S.mkMap j k hjk a b hab ha hb μ hμ hμ1) ∨
      (∃ j c hc hc1, g = S.mkPhase j c hc hc1))
    (R : List γ → List γ → Prop)
    (hrw : ∀ (s s' : List γ) (T : Finset (Fin n)), T.card ≤ 5 → (∀ g ∈ s, S.wires g ⊆ T) →
      (∀ g ∈ s', S.wires g ⊆ T) → wm s = wm s' → R s s')
    (hrefl : ∀ w, R w w) (hsymm : ∀ {w w'}, R w w' → R w' w)
    (htrans : ∀ {w w' w''}, R w w' → R w' w'' → R w w'')
    (hleft : ∀ (p : List γ) {w w'}, R w w' → R (p ++ w) (p ++ w'))
    (hright : ∀ (q : List γ) {w w'}, R w w' → R (w ++ q) (w' ++ q))
    (w w' : List γ) (h : wm w = wm w') : R w w' :=
  S.relationsK wm hnil hcons 5 (by norm_num) (GaussRat.equiv5_of_prod_eq hL) hcases R hrw hrefl
    hsymm htrans hleft hright w w' h

end Words

end GateSys

end TwoLevel.Bridge
