import LeanProofs.Paper.Circuits

/-!
# §3 Three rules for single matrices

* Lemma 3.1 (**absorb**) `absorb`: a circuit applied to an input vector `x` gives `⟦w⟧ x`.
* Lemma 3.2 (**reflect**) `reflect`: `h_{x→y} ∈ Uₙ` sends `x` to `y`, fixes `d^⊥`, is supported
  where `x, y` differ, is the map `h_{x'→y'}` on two wires when they differ on two wires
  (`reflect_restrict`, `exists_map_gate`), and `h_{cx→cy} = h_{x→y}` (`reflect_smul`).
  Also `h_{y→x} = h_{x→y}^†` (`reflect_symm`), used for inverse circuits in §6.
* Definition 3.3 `NN = {‖z‖² : z ∈ K}`, closed under products and quotients.
* Lemma 3.4 (**focus**) `focus`: `x` can be sent to `λ e_k` exactly when `‖x‖² = ‖λ‖² ∈ NN`,
  and then `h_{x→λe_k}` does it.
-/

namespace Paper

open GaussRat Matrix

variable {n : ℕ}

/-- **Lemma 3.1 (absorb).**  Feeding `x` through the gates of `w` one at a time (first gate
first) gives the vector `⟦w⟧ x`. -/
theorem absorb (w : Circuit n) (x : Fin n → K) :
    w.foldl (fun y g => g.mat *ᵥ y) x = ⟦w⟧ *ᵥ x := by
  induction w generalizing x with
  | nil => simp
  | cons g w ih => rw [List.foldl_cons, ih, Circuit.mat_cons, ← mulVec_mulVec]

/-! ## Lemma 3.2 (reflect) -/

section Reflect

variable {x y : Fin n → K}

/-- `ζ = -⟨d|x⟩`. -/
theorem zeta_eq (x y : Fin n → K) : gateZ x y = -inner (y - x) x := by
  simp only [gateZ, inner_sub_left]; ring

/-- `|μ| = 1`: `μ̄ μ = 1` (as `ζ + ζ̄ = ‖d‖² > 0`). -/
theorem mu_norm (hne : x ≠ y) (hn : nrmSq x = nrmSq y) : star (gateMu x y) * gateMu x y = 1 :=
  star_gateMu_mul_self hne (by rw [inner_self, inner_self, hn])

/-- **reflect**: `h_{x→y} ∈ Uₙ`. -/
theorem reflect_mem (hn : nrmSq x = nrmSq y) : h x y ∈ unitaryGroup (Fin n) K := gate_mem' hn

/-- **reflect**: `h_{x→y}` sends `x` to `y`. -/
theorem reflect_mulVec (hn : nrmSq x = nrmSq y) : h x y *ᵥ x = y := gate_mulVec' hn

/-- **reflect**: `h_{x→y}` fixes `d^⊥`. -/
theorem reflect_fixes {v : Fin n → K} (hv : inner (y - x) v = 0) : h x y *ᵥ v = v :=
  gate_fixes hv

/-- **reflect**: `h_{x→y}` is supported where `x, y` differ. -/
theorem reflect_supportedOn (x y : Fin n → K) : SupportedOn (h x y) (diffSet x y) :=
  gate_supportedOn x y

/-- `h_{x→y}` depends only on `d = y - x` and `⟨d|x⟩`. -/
theorem h_eq_of {x y x' y' : Fin n → K} (hd : y - x = y' - x')
    (hz : inner (y - x) x = inner (y' - x') x') : h x y = h x' y' := by
  have hZ : gateZ x y = gateZ x' y' := by rw [zeta_eq, zeta_eq, hz]
  simp only [h, gate, gateMu, hZ, hd]

/-- The restriction of `x` to the wires `T`. -/
def restrict (T : Finset (Fin n)) (x : Fin n → K) : Fin n → K :=
  fun k => if k ∈ T then x k else 0

theorem supp_restrict (T : Finset (Fin n)) (x : Fin n → K) : supp (restrict T x) ⊆ T :=
  supp_subset_of fun k hk => by simp [restrict, hk]

theorem restrict_sub (T : Finset (Fin n)) (x y : Fin n → K) :
    restrict T y - restrict T x = restrict T (y - x) := by
  funext k; by_cases hk : k ∈ T <;> simp [restrict, hk]

theorem restrict_eq_self {T : Finset (Fin n)} {x : Fin n → K} (hx : supp x ⊆ T) :
    restrict T x = x := by
  funext k
  by_cases hk : k ∈ T
  · simp [restrict, hk]
  · simp [restrict, hk, eq_zero_of_not_mem_supp hx hk]

theorem inner_restrict_right {T : Finset (Fin n)} {d : Fin n → K} (hd : supp d ⊆ T)
    (x : Fin n → K) : inner d (restrict T x) = inner d x := by
  unfold GaussRat.inner
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ T
  · simp [restrict, hk]
  · simp [restrict, hk, eq_zero_of_not_mem_supp hd hk]

theorem nrmSq_restrict_eq {T : Finset (Fin n)} {x y : Fin n → K}
    (hag : ∀ k ∉ T, x k = y k) (hn : nrmSq x = nrmSq y) :
    nrmSq (restrict T x) = nrmSq (restrict T y) := by
  have split : ∀ z : Fin n → K, nrmSq z = nrmSq (restrict T z) + ∑ k ∈ Tᶜ, (z k).norm := by
    intro z
    unfold nrmSq
    rw [← Finset.sum_add_sum_compl T (fun k => (z k).norm)]
    congr 1
    · rw [← Finset.sum_subset (Finset.subset_univ T) fun k _ hk => by simp [restrict, hk]]
      exact Finset.sum_congr rfl fun k hk => by simp [restrict, hk]
  have hc : ∑ k ∈ Tᶜ, (x k).norm = ∑ k ∈ Tᶜ, (y k).norm :=
    Finset.sum_congr rfl fun k hk => by rw [hag k (Finset.mem_compl.mp hk)]
  have := split x
  have := split y
  linarith

/-- **reflect**: if `x, y` differ only on the wires `T`, then `h_{x→y} = h_{x'→y'}`, where
`x', y'` are `x, y` restricted to `T` (and `‖x'‖ = ‖y'‖`). -/
theorem reflect_restrict {T : Finset (Fin n)} (hT : diffSet x y ⊆ T) :
    h x y = h (restrict T x) (restrict T y) := by
  have hd : supp (y - x) ⊆ T := by rw [supp_sub_eq_diffSet]; exact hT
  have hd' : restrict T y - restrict T x = y - x := by
    rw [restrict_sub, restrict_eq_self hd]
  refine h_eq_of hd'.symm ?_
  rw [hd', inner_restrict_right hd]

theorem agree_of_diffSet {T : Finset (Fin n)} (hT : diffSet x y ⊆ T) : ∀ k ∉ T, x k = y k := by
  intro k hk
  by_contra hne
  exact hk (hT (by simp [diffSet, hne]))

theorem nrmSq_restrict_of_diffSet {T : Finset (Fin n)} (hT : diffSet x y ⊆ T)
    (hn : nrmSq x = nrmSq y) : nrmSq (restrict T x) = nrmSq (restrict T y) :=
  nrmSq_restrict_eq (agree_of_diffSet hT) hn

/-- **reflect**: `h_{cx→cy} = h_{x→y}` for `c ≠ 0`. -/
theorem reflect_smul {c : K} (hc : c ≠ 0) (x y : Fin n → K) : h (c • x) (c • y) = h x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  have hd : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hZ : gateZ (c • x) (c • y) = (c.norm : K) * gateZ x y := by
    rw [zeta_eq, zeta_eq, ← smul_sub, inner_smul_left, inner_smul_right, ← star_mul_eq]; ring
  have hμ : gateMu (c • x) (c • y) = gateMu x y := by
    have hc' : (c.norm : K) ≠ 0 := by
      rw [Ne, Rat.cast_eq_zero]; exact norm_ne_zero.mpr hc
    have hs : star ((c.norm : K)) = c.norm := by
      rw [← star_mul_eq, star_mul, star_star, mul_comm]
    rw [gateMu, gateMu, hZ, star_mul, hs, mul_comm (star _)]
    rw [neg_div, neg_div, mul_div_mul_left _ _ hc']
  simp only [h, gate, hμ, ← smul_sub]
  exact quasiRefl_smul_dir hd hc _

/-- `h_{y→x} = h_{x→y}^† = h_{x→y}^{-1}` when `‖x‖ = ‖y‖`. -/
theorem reflect_symm (hn : nrmSq x = nrmSq y) : h y x = (h x y)ᴴ := by
  by_cases hxy : x = y
  · subst hxy; simp
  have hii : inner x x = inner y y := by rw [inner_self, inner_self, hn]
  have hZ : gateZ y x = star (gateZ x y) := by
    simp only [gateZ, star_sub, star_inner]; rw [hii]
  have hμ : gateMu y x = star (gateMu x y) := by
    simp only [gateMu, hZ, star_div₀, star_neg, star_star]
  rw [h, h, gate, gate, quasiRefl_conjTranspose, hμ, show x - y = (-1 : K) • (y - x) by
    rw [neg_one_smul, neg_sub]]
  exact quasiRefl_smul_dir (sub_ne_zero.mpr (Ne.symm hxy)) (by norm_num) _

/-- **Lemma 3.2 (reflect)**, collected. -/
theorem reflect (hn : nrmSq x = nrmSq y) :
    h x y ∈ unitaryGroup (Fin n) K ∧ h x y *ᵥ x = y ∧
      (∀ v, inner (y - x) v = 0 → h x y *ᵥ v = v) ∧ SupportedOn (h x y) (diffSet x y) :=
  ⟨reflect_mem hn, reflect_mulVec hn, fun _ hv => reflect_fixes hv, reflect_supportedOn x y⟩

/-- **reflect** (the map on two wires): if `x ≠ y` have equal norm and differ only on the wires
`j ≠ k`, then `h_{x→y}` is the matrix of one map gate on `j, k`. -/
theorem exists_map_gate {j k : Fin n} (hjk : j ≠ k) (hne : x ≠ y) (hn : nrmSq x = nrmSq y)
    (hT : diffSet x y ⊆ {j, k}) : ∃ g : Gate n, g.wires = {j, k} ∧ g.mat = h x y := by
  have hne' : restrict {j, k} x ≠ restrict {j, k} y := by
    intro heq
    apply hne
    funext l
    by_cases hl : l ∈ ({j, k} : Finset (Fin n))
    · have := congrFun heq l; simpa [restrict, hl] using this
    · exact agree_of_diffSet hT l hl
  exact ⟨.map j k hjk _ _ (supp_restrict _ _) (supp_restrict _ _) hne'
    (nrmSq_restrict_of_diffSet hT hn), rfl, (reflect_restrict hT).symm⟩

end Reflect

/-! ## Gate matrices, circuits, and the mirror image (D2) -/

section Mirror

theorem phaseMat_apply (j : Fin n) (c : K) (a b : Fin n) :
    phaseMat j c a b = if a = b then Function.update (1 : Fin n → K) j c a else 0 := by
  simp [phaseMat, diagonal_apply]

theorem phaseMat_mulVec (j : Fin n) (c : K) (x : Fin n → K) :
    phaseMat j c *ᵥ x = Function.update x j (c * x j) := by
  funext k
  rw [phaseMat, mulVec_diagonal]
  by_cases hk : k = j
  · subst hk; simp
  · simp [Function.update_of_ne hk]

theorem phaseMat_conjTranspose (j : Fin n) (c : K) : (phaseMat j c)ᴴ = phaseMat j (star c) := by
  rw [phaseMat, phaseMat, diagonal_conjTranspose]
  congr 1
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · simp [Function.update_of_ne hk]

theorem phaseMat_mem {j : Fin n} {c : K} (hc : c.norm = 1) :
    phaseMat j c ∈ unitaryGroup (Fin n) K := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, phaseMat_conjTranspose, phaseMat, phaseMat,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext k
  by_cases hk : k = j
  · subst hk; simp [mul_star_eq, hc]
  · simp [Function.update_of_ne hk]

theorem phaseMat_supportedOn (j : Fin n) (c : K) : SupportedOn (phaseMat j c) {j} := by
  intro a b hab
  rw [phaseMat_apply, Matrix.one_apply]
  split_ifs with h
  · subst h
    have : a ≠ j := by rcases hab with h | h <;> simpa using h
    simp [Function.update_of_ne this]
  · rfl

namespace Gate

theorem mat_mem (g : Gate n) : g.mat ∈ unitaryGroup (Fin n) K := by
  cases g with
  | phase j c hc => exact phaseMat_mem hc
  | map j k hjk x y hx hy hxy hn => exact reflect_mem hn

theorem supportedOn (g : Gate n) : SupportedOn g.mat g.wires := by
  cases g with
  | phase j c hc => exact phaseMat_supportedOn j c
  | map j k hjk x y hx hy hxy hn =>
    refine (reflect_supportedOn x y).mono ?_
    intro l hl
    by_contra hl'
    simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact hl (by rw [eq_zero_of_not_mem_supp hx hl', eq_zero_of_not_mem_supp hy hl'])

/-- The mirror image of a gate: `phase j c̄`, or the map `h_{y→x}`. -/
def inv : Gate n → Gate n
  | phase j c hc => phase j (star c) (by rw [norm_star, hc])
  | map j k hjk x y hx hy hxy hn => map j k hjk y x hy hx hxy.symm hn.symm

theorem mat_inv (g : Gate n) : g.inv.mat = g.matᴴ := by
  cases g with
  | phase j c hc => exact (phaseMat_conjTranspose j c).symm
  | map j k hjk x y hx hy hxy hn => exact reflect_symm hn

theorem wires_inv (g : Gate n) : g.inv.wires = g.wires := by
  cases g <;> rfl

end Gate

namespace Circuit

variable {w w' : Circuit n} {T : Finset (Fin n)}

/-- **(D2) Mirror image.**  The circuit `w⁻¹`: the mirrored gates in reverse order. -/
def inv (w : Circuit n) : Circuit n := (w.map Gate.inv).reverse

@[simp] theorem inv_nil : inv ([] : Circuit n) = [] := rfl

theorem inv_cons (g : Gate n) (w : Circuit n) : inv (g :: w) = inv w ++ [g.inv] := by
  simp [inv]

theorem inv_append (w w' : Circuit n) : inv (w ++ w') = inv w' ++ inv w := by
  simp [inv]

/-- **(D2)** `⟦w⁻¹⟧ = ⟦w⟧^†`. -/
theorem mat_inv (w : Circuit n) : ⟦w.inv⟧ = ⟦w⟧ᴴ := by
  induction w with
  | nil => simp
  | cons g w ih => rw [inv_cons, mat_append, mat_singleton, Gate.mat_inv, ih, mat_cons,
      conjTranspose_mul]

theorem mat_mem (w : Circuit n) : ⟦w⟧ ∈ unitaryGroup (Fin n) K := by
  induction w with
  | nil => exact one_mem _
  | cons g w ih => exact mul_mem ih g.mat_mem

theorem inv_mul (w : Circuit n) : ⟦w.inv⟧ * ⟦w⟧ = 1 := by
  rw [mat_inv]; exact unitary_ct_mul (mat_mem w)

theorem mul_inv (w : Circuit n) : ⟦w⟧ * ⟦w.inv⟧ = 1 := by
  rw [mat_inv]; exact unitary_mul_ct (mat_mem w)

theorem On.inv (h : w.On T) : w.inv.On T := by
  intro g hg
  simp only [Circuit.inv, List.mem_reverse, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  rw [Gate.wires_inv]; exact h g' hg'

/-- A circuit on `T` has its matrix supported on `T`. -/
theorem On.supportedOn (h : w.On T) : SupportedOn ⟦w⟧ T := by
  induction w with
  | nil => exact supportedOn_one T
  | cons g w ih =>
    rw [on_cons] at h
    exact (ih h.2).mul (g.supportedOn.mono h.1)

theorem inv_inv (w : Circuit n) : w.inv.inv = w := by
  simp only [Circuit.inv, List.map_reverse, List.map_map, List.reverse_reverse]
  conv_rhs => rw [← List.map_id w]
  congr 1
  funext g
  cases g <;> simp [Gate.inv]

end Circuit

end Mirror

/-! ## Definition 3.3 and Lemma 3.4 (focus) -/

/-- **Definition 3.3.** `NN = {‖z‖² : z ∈ K}`. -/
def NN : Set ℚ := {q | ∃ z : K, z.norm = q}

theorem norm_mem_NN (z : K) : z.norm ∈ NN := ⟨z, rfl⟩

theorem one_mem_NN : (1 : ℚ) ∈ NN := ⟨1, norm_one⟩

/-- `NN` is closed under products. -/
theorem NN.mul {p q : ℚ} (hp : p ∈ NN) (hq : q ∈ NN) : p * q ∈ NN := by
  obtain ⟨a, rfl⟩ := hp; obtain ⟨b, rfl⟩ := hq; exact ⟨a * b, norm_mul a b⟩

/-- `NN` is closed under quotients. -/
theorem NN.div {p q : ℚ} (hp : p ∈ NN) (hq : q ∈ NN) : p / q ∈ NN := by
  obtain ⟨a, rfl⟩ := hp; obtain ⟨b, rfl⟩ := hq; exact ⟨a / b, norm_div a b⟩

theorem nrmSq_single' (k : Fin n) (lam : K) : nrmSq (Pi.single k lam) = lam.norm :=
  nrmSq_single k lam

/-- **Lemma 3.4 (focus).**  A vector `x` can be sent to `λ e_k` by a unitary exactly when
`‖x‖² = ‖λ‖²`; then `h = h_{x→λ e_k}` does it. -/
theorem focus (x : Fin n → K) (k : Fin n) (lam : K) :
    ((∃ g ∈ unitaryGroup (Fin n) K, g *ᵥ x = Pi.single k lam) ↔ nrmSq x = lam.norm) ∧
      (nrmSq x = lam.norm → h x (Pi.single k lam) *ᵥ x = Pi.single k lam) := by
  refine ⟨⟨fun ⟨g, hg, hgx⟩ => ?_, fun hx => ⟨_, reflect_mem (by rw [hx, nrmSq_single]),
    reflect_mulVec (by rw [hx, nrmSq_single])⟩⟩, fun hx => reflect_mulVec
    (by rw [hx, nrmSq_single])⟩
  rw [← nrmSq_single k lam, ← hgx]
  exact nrmSq_eq_of_inner (inner_unitary hg x x).symm

/-- **focus**, existence form: `x` can be sent to a vector on the single wire `k` exactly when
`‖x‖² ∈ NN`. -/
theorem focus_NN (x : Fin n → K) (k : Fin n) :
    (∃ lam : K, ∃ g ∈ unitaryGroup (Fin n) K, g *ᵥ x = Pi.single k lam) ↔ nrmSq x ∈ NN := by
  constructor
  · rintro ⟨lam, hg⟩; exact ⟨lam, ((focus x k lam).1.mp hg).symm⟩
  · rintro ⟨lam, hlam⟩; exact ⟨lam, (focus x k lam).1.mpr hlam.symm⟩

end Paper
