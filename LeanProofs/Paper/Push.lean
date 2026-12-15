import LeanProofs.Paper.Moves

/-!
# §7 The induction and pushing through the column

* Definition 7.1 (induction) `Paper.P`, `Paper.Ind`: `S`, `t, q, r ∈ S`, `S' = S ∖ t`,
  `S'' = S' ∖ {q, r} ∋ r₁ ≠ r₂`, and `P(S')`;
* Definition 7.2 (column circuit) `Ind.v`, `Ind.C`, `Ind.N`, `Ind.col`;
* Lemma 7.3 (straightening) `Ind.straighten`;
* Lemma 7.4 (what can be pushed) `Ind.Pushable`, `Ind.pushable_a`, `Ind.pushable_b`,
  `Ind.pushable_c`, `Ind.Pushable.append` (o);
* Lemma 7.5 (push) `Ind.push`.
-/

namespace Paper

open GaussRat Matrix

variable {n : ℕ}

/-- `P(S)`: any two circuits on `S` with the same matrix are congruent. -/
def P (S : Finset (Fin n)) : Prop :=
  ∀ w w' : Circuit n, w.On S → w'.On S → ⟦w⟧ = ⟦w'⟧ → w ≡ w'

/-- A circuit on `A` for `h_{x→y}` (Theorem A), when `x, y` have equal norms and differ only on
`A`. -/
theorem exists_circuit_h {A : Finset (Fin n)} {x y : Fin n → K} (hn : nrmSq x = nrmSq y)
    (hA : diffSet x y ⊆ A) : ∃ X : Circuit n, X.On A ∧ ⟦X⟧ = h x y :=
  synthesis (reflect_mem hn) ((reflect_supportedOn x y).mono hA)

/-- **Definition 7.1 (induction).**  `t, q, r ∈ S`, `S' = S ∖ t`, `S'' = S' ∖ {q, r} ∋ r₁ ≠ r₂`,
and `P(S')` holds. -/
structure Ind (n : ℕ) where
  S : Finset (Fin n)
  t : Fin n
  q : Fin n
  r : Fin n
  r₁ : Fin n
  r₂ : Fin n
  ht : t ∈ S
  hq : q ∈ S.erase t
  hr : r ∈ S.erase t
  hqr : q ≠ r
  h₁ : r₁ ∈ S.erase t \ {q, r}
  h₂ : r₂ ∈ S.erase t \ {q, r}
  h₁₂ : r₁ ≠ r₂
  IH : P (S.erase t)

namespace Ind

variable (D : Ind n)

/-- `S' = S ∖ t`. -/
abbrev S' : Finset (Fin n) := D.S.erase D.t
/-- `S'' = S' ∖ {q, r}`. -/
abbrev S'' : Finset (Fin n) := D.S' \ {D.q, D.r}

theorem mem_S' {k : Fin n} : k ∈ D.S' ↔ k ≠ D.t ∧ k ∈ D.S := Finset.mem_erase
theorem mem_S'' {k : Fin n} : k ∈ D.S'' ↔ k ∈ D.S' ∧ k ≠ D.q ∧ k ≠ D.r := by
  simp [S'', Finset.mem_sdiff]

theorem q_ne_t : D.q ≠ D.t := (D.mem_S'.mp D.hq).1
theorem r_ne_t : D.r ≠ D.t := (D.mem_S'.mp D.hr).1
theorem r₁_S'' : D.r₁ ∈ D.S' ∧ D.r₁ ≠ D.q ∧ D.r₁ ≠ D.r := D.mem_S''.mp D.h₁
theorem r₂_S'' : D.r₂ ∈ D.S' ∧ D.r₂ ≠ D.q ∧ D.r₂ ≠ D.r := D.mem_S''.mp D.h₂
theorem r₁_ne_t : D.r₁ ≠ D.t := (D.mem_S'.mp D.r₁_S''.1).1
theorem r₂_ne_t : D.r₂ ≠ D.t := (D.mem_S'.mp D.r₂_S''.1).1
theorem t_not_S' : D.t ∉ D.S' := Finset.notMem_erase _ _
theorem S'_sub : D.S' ⊆ D.S := Finset.erase_subset _ _
theorem S''_sub : D.S'' ⊆ D.S' := Finset.sdiff_subset

theorem tqr_sub : ({D.t, D.q, D.r} : Finset (Fin n)) ⊆ D.S := by
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact D.ht
  · exact D.S'_sub D.hq
  · exact D.S'_sub D.hr

theorem disj_tqr_S'' : Disjoint ({D.t, D.q, D.r} : Finset (Fin n)) D.S'' := by
  rw [Finset.disjoint_left]
  intro k hk hk''
  have := D.mem_S''.mp hk''
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact D.t_not_S' this.1
  · exact this.2.1 rfl
  · exact this.2.2 rfl

/-- A unit vector on `S`. -/
def UnitOn (u : Fin n → K) : Prop := IsUnitVec u ∧ supp u ⊆ D.S

theorem unitOn_e : D.UnitOn (e D.t) :=
  ⟨isUnitVec_single _, (supp_single_subset _ _).trans (by simp [D.ht])⟩

theorem UnitOn.norm_le {D : Ind n} {u : Fin n → K} (hu : D.UnitOn u) : (u D.t).norm ≤ 1 :=
  norm_le_one hu.1 _

theorem unitOn_mulVec {u : Fin n → K} (hu : D.UnitOn u) {w : Circuit n} (hw : w.On D.S) :
    D.UnitOn (⟦w⟧ *ᵥ u) :=
  ⟨isUnitVec_unitary (Circuit.mat_mem w) hu.1, supp_mulVec_subset hw.supportedOn hu.2⟩

/-! ## The column circuit (Definition 7.2) -/

/-- `v(c) = c e_t + a e_q + b e_r` with `‖a‖² + ‖b‖² = 1 - ‖c‖²` (Theorem A.1). -/
noncomputable def v (c : K) : Fin n → K := Pi.single D.t c + vd D.q D.r (fillA c) (fillB c)

theorem vd_t (c : K) : vd D.q D.r (fillA c) (fillB c) D.t = 0 :=
  vd_apply_of_ne D.q_ne_t.symm D.r_ne_t.symm

theorem v_apply_t (c : K) : D.v c D.t = c := by simp [v, D.vd_t]

theorem supp_v (c : K) : supp (D.v c) ⊆ {D.t, D.q, D.r} :=
  supp_subset_of fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [v, Pi.single_apply, hk.1, vd_apply_of_ne hk.2.1 hk.2.2]

theorem supp_v_S (c : K) : supp (D.v c) ⊆ D.S := (D.supp_v c).trans D.tqr_sub

theorem nrmSq_v {c : K} (hc : c.norm ≤ 1) : nrmSq (D.v c) = 1 := by
  rw [v, nrmSq_add_of_disjoint fun k => ?_, nrmSq_single]
  · have h := inner_vd_vd (α := fillA c) (β := fillB c) D.hqr
    rw [inner_self, Rat.cast_inj] at h
    rw [h, fillA_norm_add hc]; ring
  · by_cases hk : k = D.t
    · right; rw [hk]; exact D.vd_t c
    · left; simp [Pi.single_apply, hk]

theorem v_of_norm_one {c : K} (hc : c.norm = 1) : D.v c = Pi.single D.t c := by
  have h := fillA_norm_add hc.le
  rw [hc, sub_self] at h
  have h0a := GaussRat.norm_nonneg (fillA c)
  have h0b := GaussRat.norm_nonneg (fillB c)
  have ha : fillA c = 0 := GaussRat.norm_eq_zero.mp (by linarith)
  have hb : fillB c = 0 := GaussRat.norm_eq_zero.mp (by linarith)
  simp [v, ha, hb, vd]

theorem v_one : D.v 1 = e D.t := D.v_of_norm_one GaussRat.norm_one

/-- The four-wire setup of §5 for `v = v(c)`, `‖c‖ < 1`. -/
noncomputable def vs (c : K) (hc : c.norm < 1) : VSetup n where
  t := D.t
  q := D.q
  r := D.r
  r₁ := D.r₁
  r₂ := D.r₂
  c := c
  a := fillA c
  b := fillB c
  hqr := D.hqr
  hq₁ := fun h => D.r₁_S''.2.1 h.symm
  hq₂ := fun h => D.r₂_S''.2.1 h.symm
  hr₁ := fun h => D.r₁_S''.2.2 h.symm
  hr₂ := fun h => D.r₂_S''.2.2 h.symm
  h₁₂ := D.h₁₂
  htq := D.q_ne_t.symm
  htr := D.r_ne_t.symm
  ht₁ := D.r₁_ne_t.symm
  ht₂ := D.r₂_ne_t.symm
  hunit := by have := fillA_norm_add hc.le; linarith
  hc := hc

theorem vs_v {c : K} (hc : c.norm < 1) : (D.vs c hc).v = D.v c := rfl

theorem vs_Q {c : K} (hc : c.norm < 1) : (D.vs c hc).Q ⊆ D.S' := by
  intro k hk
  simp only [VSetup.Q, vs, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact D.hq
  · exact D.hr
  · exact D.r₁_S''.1
  · exact D.r₂_S''.1

open Classical in
/-- `C_c`: a circuit on `t, q, r` with `⟦C_c⟧ = h_{e_t→v(c)}` (a phase on `t` if `‖c‖ = 1`). -/
noncomputable def C (c : K) : Circuit n :=
  if hX : ∃ X : Circuit n, X.On (diffSet (e D.t) (D.v c)) ∧ ⟦X⟧ = h (e D.t) (D.v c) then
    hX.choose else []

theorem nrmSq_e_v {c : K} (hc : c.norm ≤ 1) : nrmSq (e D.t) = nrmSq (D.v c) := by
  rw [D.nrmSq_v hc]; exact isUnitVec_single _

theorem C_spec {c : K} (hc : c.norm ≤ 1) :
    Circuit.On (D.C c) (diffSet (e D.t) (D.v c)) ∧ ⟦D.C c⟧ = h (e D.t) (D.v c) := by
  have hex := exists_circuit_h (A := diffSet (e D.t) (D.v c)) (D.nrmSq_e_v hc) le_rfl
  simp only [C, hex, ↓reduceDIte]
  exact hex.choose_spec

theorem C_on {c : K} (hc : c.norm ≤ 1) : Circuit.On (D.C c) {D.t, D.q, D.r} :=
  (D.C_spec hc).1.mono (diffSet_subset' ((supp_single_subset _ _).trans (by simp))
    (D.supp_v c))

theorem C_on_t {c : K} (hc : c.norm = 1) : Circuit.On (D.C c) {D.t} := by
  refine (D.C_spec hc.le).1.mono (diffSet_subset' (supp_single_subset _ _) ?_)
  rw [D.v_of_norm_one hc]; exact supp_single_subset _ _

theorem C_mulVec {c : K} (hc : c.norm ≤ 1) : ⟦D.C c⟧ *ᵥ e D.t = D.v c := by
  rw [(D.C_spec hc).2]; exact reflect_mulVec (D.nrmSq_e_v hc)

theorem nrmSq_v_u {u : Fin n → K} (hu : D.UnitOn u) : nrmSq (D.v (u D.t)) = nrmSq u := by
  rw [show nrmSq u = 1 from hu.1]; exact D.nrmSq_v hu.norm_le

theorem diffSet_v_u {u : Fin n → K} (hu : D.UnitOn u) : diffSet (D.v (u D.t)) u ⊆ D.S' := by
  rw [S', ← Finset.sdiff_singleton_eq_erase]
  exact diffSet_subset (D.supp_v_S _) hu.2 fun k hk => by
    rw [Finset.mem_singleton.mp hk, v_apply_t]

open Classical in
/-- `N_u`: a circuit on `S'` with `⟦N_u⟧ = h_{v(u_t)→u}`. -/
noncomputable def N (u : Fin n → K) : Circuit n :=
  if hX : ∃ X : Circuit n, X.On D.S' ∧ ⟦X⟧ = h (D.v (u D.t)) u then hX.choose else []

theorem N_spec {u : Fin n → K} (hu : D.UnitOn u) :
    Circuit.On (D.N u) D.S' ∧ ⟦D.N u⟧ = h (D.v (u D.t)) u := by
  have hex := exists_circuit_h (D.nrmSq_v_u hu) (D.diffSet_v_u hu)
  simp only [N, hex, ↓reduceDIte]
  exact hex.choose_spec

theorem N_mulVec {u : Fin n → K} (hu : D.UnitOn u) : ⟦D.N u⟧ *ᵥ D.v (u D.t) = u := by
  rw [(D.N_spec hu).2]; exact reflect_mulVec (D.nrmSq_v_u hu)

/-- **Definition 7.2 (column circuit).**  `col(u) = C_{u_t} N_u`, sending `e_t → v(u_t) → u`. -/
noncomputable def col (u : Fin n → K) : Circuit n := D.C (u D.t) ++ D.N u

theorem col_on {u : Fin n → K} (hu : D.UnitOn u) : Circuit.On (D.col u) D.S :=
  ((D.C_on hu.norm_le).mono D.tqr_sub).append ((D.N_spec hu).1.mono D.S'_sub)

theorem col_mulVec {u : Fin n → K} (hu : D.UnitOn u) : ⟦D.col u⟧ *ᵥ e D.t = u := by
  rw [col, Circuit.mat_append, ← mulVec_mulVec, D.C_mulVec hu.norm_le, D.N_mulVec hu]

/-! ## Straightening (Lemma 7.3) -/

/-- A circuit on `S'` fixing `v(c)` fixes `d_v`. -/
theorem fix_d_of_S' {c : K} (hc : c.norm < 1) {M : Circuit n} (hM : M.On D.S')
    (hv : ⟦M⟧ *ᵥ D.v c = D.v c) : ⟦M⟧ *ᵥ (D.vs c hc).d = (D.vs c hc).d := by
  have ht : ⟦M⟧ *ᵥ Pi.single D.t c = Pi.single D.t c :=
    hM.supportedOn.mulVec_single D.t_not_S' _
  rw [← D.vs_v hc, VSetup.v, mulVec_add] at hv
  change ⟦M⟧ *ᵥ Pi.single D.t c + ⟦M⟧ *ᵥ (D.vs c hc).d = Pi.single D.t c + (D.vs c hc).d at hv
  rw [ht] at hv
  exact add_left_cancel hv

/-- **Lemma 7.3 (straightening).**  Let `‖c‖ < 1` and `M` a circuit on `S'` that fixes `v`.
Then `⟦M⟧ = ⟦M₁ g₂⁻¹ g₁⁻¹⟧` for circuits `M₁`, `g₁` on `S''` and a `v`-box `g₂`.

Proof: `⟦M⟧ z_v = κ z_v + y` with `y` on `S''`; pick `P` on `{r₁, r₂}` with `‖P‖ = ‖y‖`
(Theorem A.1); `g₁` for `h_{y→P}` on `S''` and `g₂` for `h_{κ z_v + P → z_v}` on
`q, r, r₁, r₂`; `M g₁ g₂` fixes `z_v, d_v`, hence `e_q, e_r`: **strip**. -/
theorem straighten {c : K} (hc : c.norm < 1) {M : Circuit n} (hM : M.On D.S')
    (hv : ⟦M⟧ *ᵥ D.v c = D.v c) :
    ∃ M₁ g₁ g₂ : Circuit n, M₁.On D.S'' ∧ g₁.On D.S'' ∧ g₂.On (D.vs c hc).Q ∧
      ⟦g₂⟧ *ᵥ D.v c = D.v c ∧ ⟦M⟧ = ⟦M₁ ++ g₂.inv ++ g₁.inv⟧ := by
  set E := D.vs c hc
  have hMU := Circuit.mat_mem M
  have hMd := D.fix_d_of_S' hc hM hv
  set x := ⟦M⟧ *ᵥ E.z with hx
  have hxd : inner E.d x = 0 := by
    rw [hx, inner_mulVec_right, ct_mulVec_of_mulVec hMU hMd, E.inner_d_z]
  have hzS' : supp E.z ⊆ D.S' := E.supp_z.trans (D.vs_Q hc)
  have hxS' : supp x ⊆ D.S' := supp_mulVec_subset hM.supportedOn hzS'
  set κ := inner E.z x / E.m
  set y := x - κ • E.z with hy
  have hyd : inner E.d y = 0 := by
    rw [hy, GaussRat.inner_sub_right, hxd, GaussRat.inner_smul_right, E.inner_d_z]; ring
  have hyz : inner E.z y = 0 := by
    rw [hy, GaussRat.inner_sub_right, GaussRat.inner_smul_right, E.inner_z_z, div_mul_cancel₀ _ E.m_ne, sub_self]
  have hyqr := E.apply_qr_of_perp hyd hyz
  have hyS'' : supp y ⊆ D.S'' := supp_subset_of fun k hk => by
    rw [D.mem_S'', not_and_or, not_and_or, not_not, not_not] at hk
    rcases hk with hk | rfl | rfl
    · rw [hy, Pi.sub_apply, eq_zero_of_not_mem_supp hxS' hk, Pi.smul_apply,
        eq_zero_of_not_mem_supp hzS' hk, smul_zero, sub_zero]
    · exact hyqr.1
    · exact hyqr.2
  -- `P` on `r₁, r₂` with `‖P‖ = ‖y‖` (Theorem A.1)
  obtain ⟨α, β, hαβ⟩ := lagrange (nrmSq_nonneg y)
  set Pv : Fin n → K := Pi.single D.r₁ α + Pi.single D.r₂ β with hPv
  have hPv0 : ∀ k, k ≠ D.r₁ → k ≠ D.r₂ → Pv k = 0 := fun k h1 h2 => by
    simp [hPv, Pi.single_apply, h1, h2]
  have hPvn : nrmSq y = nrmSq Pv := by
    rw [hPv, nrmSq_add_of_disjoint fun k => ?_, nrmSq_single, nrmSq_single, hαβ]
    by_cases hk : k = D.r₁
    · right; simp [hk, D.h₁₂]
    · left; simp [hk]
  have hPvS'' : supp Pv ⊆ D.S'' := supp_subset_of fun k hk =>
    hPv0 k (fun h => hk (by rw [h]; exact D.h₁)) (fun h => hk (by rw [h]; exact D.h₂))
  have hPvV : E.OnV Pv := (E.onV_single₁ α).add (E.onV_single₂ β)
  have hzvan : ∀ k ∈ D.S'', E.z k = 0 := fun k hk => by
    have := D.mem_S''.mp hk; exact vz_apply_of_ne this.2.1 this.2.2
  have hdvan : ∀ k ∈ D.S'', E.d k = 0 := fun k hk => by
    have := D.mem_S''.mp hk; exact vd_apply_of_ne this.2.1 this.2.2
  have hκz : ∀ k ∈ D.S'', (κ • E.z) k = 0 := fun k hk => by simp [hzvan k hk]
  have hdisj : ∀ {u : Fin n → K}, supp u ⊆ D.S'' → ∀ k, (κ • E.z) k = 0 ∨ u k = 0 :=
    fun {u} hu k => by
      by_cases hk : k ∈ D.S''
      · exact Or.inl (hκz k hk)
      · exact Or.inr (eq_zero_of_not_mem_supp hu hk)
  have hxsplit : x = κ • E.z + y := by rw [hy]; abel
  have hxn : nrmSq x = nrmSq E.z := nrmSq_eq_of_inner (by rw [hx, inner_unitary hMU])
  have hn2 : nrmSq (κ • E.z + Pv) = nrmSq E.z := by
    rw [nrmSq_add_of_disjoint (hdisj hPvS''), ← hPvn, ← nrmSq_add_of_disjoint (hdisj hyS''),
      ← hxsplit, hxn]
  -- `g₁` for `h_{y→P}` on `S''`, `g₂` for `h_{κ z + P → z}` on `Q`
  obtain ⟨g₁, hg₁, hg₁m⟩ := exists_circuit_h hPvn (diffSet_subset' hyS'' hPvS'')
  obtain ⟨g₂, hg₂, hg₂m⟩ :=
    exists_circuit_h hn2 (diffSet_subset' ((E.onV_z.smul κ).add hPvV).1 E.supp_z)
  have hg₂d : ⟦g₂⟧ *ᵥ E.d = E.d := by
    rw [hg₂m]
    exact reflect_fixes (inner_eq_zero_symm (E.onV_z.sub ((E.onV_z.smul κ).add hPvV)).2)
  have hg₂v : ⟦g₂⟧ *ᵥ D.v c = D.v c := by
    rw [← D.vs_v hc, VSetup.v, mulVec_add, hg₂.supportedOn.mulVec_single E.t_not_Q, hg₂d]
  have hg₁d : ⟦g₁⟧ *ᵥ E.d = E.d := hg₁.supportedOn.mulVec_of_vanish hdvan
  have h1 : ⟦g₁⟧ *ᵥ x = κ • E.z + Pv := by
    rw [hxsplit, mulVec_add, hg₁.supportedOn.mulVec_of_vanish hκz, hg₁m, reflect_mulVec hPvn]
  -- `M g₁ g₂` fixes `z_v` and `d_v`, hence `e_q` and `e_r`
  have hWmat : ⟦M ++ g₁ ++ g₂⟧ = ⟦g₂⟧ * (⟦g₁⟧ * ⟦M⟧) := by
    rw [Circuit.mat_append, Circuit.mat_append]
  have hWz : ⟦M ++ g₁ ++ g₂⟧ *ᵥ E.z = E.z := by
    rw [hWmat, ← mulVec_mulVec, ← mulVec_mulVec, ← hx, h1, hg₂m, reflect_mulVec hn2]
  have hWd : ⟦M ++ g₁ ++ g₂⟧ *ᵥ E.d = E.d := by
    rw [hWmat, ← mulVec_mulVec, ← mulVec_mulVec, hMd, hg₁d, hg₂d]
  have hab : E.a.norm + E.b.norm ≠ 0 := E.m_pos.ne'
  obtain ⟨hWq, hWr⟩ := fixes_basis_of_fixes_plane D.hqr hab hWd hWz
  have hWon : Circuit.On (M ++ g₁ ++ g₂) D.S' :=
    (hM.append (hg₁.mono D.S''_sub)).append (hg₂.mono (D.vs_Q hc))
  -- strip `q`, then `r`
  obtain ⟨W₁, hW₁, hW₁m⟩ := strip hWon hWq
  obtain ⟨M₁, hM₁, hM₁m⟩ := strip hW₁ (by rw [hW₁m]; exact hWr)
  refine ⟨M₁, g₁, g₂, hM₁.mono fun k hk => ?_, hg₁, hg₂, hg₂v, ?_⟩
  · rw [Finset.mem_erase, Finset.mem_erase] at hk
    exact D.mem_S''.mpr ⟨hk.2.2, hk.2.1, hk.1⟩
  · rw [Circuit.mat_append, Circuit.mat_append, Circuit.mat_inv, Circuit.mat_inv, hM₁m, hW₁m,
      hWmat, ← mul_assoc (⟦g₂⟧ᴴ), unitary_ct_mul (Circuit.mat_mem g₂), one_mul, ← mul_assoc,
      unitary_ct_mul (Circuit.mat_mem g₁), one_mul]

/-! ## What can be pushed (Lemma 7.4) -/

/-- `X` can be pushed through `C_c`: `C X ≡ X' C` for some circuit `X'` on `S'`. -/
def Pushable (c : K) (X : Circuit n) : Prop :=
  ∃ X' : Circuit n, X'.On D.S' ∧ D.C c ++ X ≡ X' ++ D.C c

theorem pushable_nil (c : K) : D.Pushable c [] := ⟨[], Circuit.On.nil, by simp [Congr.rfl']⟩

/-- **Lemma 7.4 (o).**  Products of pushable circuits are pushable. -/
theorem Pushable.append {D : Ind n} {c : K} {X Y : Circuit n} (hX : D.Pushable c X) (hY : D.Pushable c Y) :
    D.Pushable c (X ++ Y) := by
  obtain ⟨X', hX', hXc⟩ := hX
  obtain ⟨Y', hY', hYc⟩ := hY
  refine ⟨X' ++ Y', hX'.append hY', ?_⟩
  have h1 : D.C c ++ (X ++ Y) ≡ X' ++ D.C c ++ Y := by
    simpa [List.append_assoc] using hXc.append_right Y
  have h2 : X' ++ D.C c ++ Y ≡ X' ++ (Y' ++ D.C c) := by
    simpa [List.append_assoc] using hYc.append_left X'
  simpa [List.append_assoc] using h1.trans h2

theorem Pushable.of_congr {D : Ind n} {c : K} {X Y : Circuit n} (h : X ≡ Y) (hY : D.Pushable c Y) :
    D.Pushable c X := by
  obtain ⟨Y', hY', hYc⟩ := hY
  exact ⟨Y', hY', (h.append_left _).trans hYc⟩

theorem pushable_flatten {c : K} {ws : List (Circuit n)} (h : ∀ u ∈ ws, D.Pushable c u) :
    D.Pushable c ws.flatten := by
  induction ws with
  | nil => exact D.pushable_nil c
  | cons u ws ih =>
    simp only [List.flatten_cons]
    exact (h u (by simp)).append (ih fun u' hu' => h u' (by simp [hu']))

/-- **Lemma 7.4 (a).**  A circuit on `S''` slides past `C_c`. -/
theorem pushable_a {c : K} (hc : c.norm ≤ 1) {X : Circuit n} (hX : X.On D.S'') :
    D.Pushable c X :=
  ⟨X, hX.mono D.S''_sub, Congr.slide D.disj_tqr_S'' (D.C_on hc) hX⟩

/-- **Lemma 7.4 (b).**  A circuit `X` on `q, r` and at most one more wire `k` of `S'`, with
`⟦X⟧ v = v`: `⟦C⟧⁻¹⟦X⟧⟦C⟧` fixes `e_t`, so strip gives `X'` on `q, r, k`, and `C X ≡ X' C` is
one move on `t, q, r, k`. -/
theorem pushable_b {c : K} (hc : c.norm ≤ 1) {k : Fin n} (hk : k ∈ D.S') {X : Circuit n}
    (hX : X.On {D.q, D.r, k}) (hXv : ⟦X⟧ *ᵥ D.v c = D.v c) : D.Pushable c X := by
  set T : Finset (Fin n) := {D.t, D.q, D.r, k}
  have hT : T.card ≤ 4 := Finset.card_le_four
  have hqrk : ({D.q, D.r, k} : Finset (Fin n)) ⊆ T := by
    intro x hx; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hCT : Circuit.On (D.C c) T := (D.C_on hc).mono (by
    intro x hx; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
  have hCU := Circuit.mat_mem (D.C c)
  have hfix : ⟦D.C c ++ X ++ Circuit.inv (D.C c)⟧ *ᵥ e D.t = e D.t := by
    rw [Circuit.mat_append, Circuit.mat_append, Circuit.mat_inv, ← mulVec_mulVec,
      ← mulVec_mulVec, D.C_mulVec hc, hXv, ct_mulVec_of_mulVec hCU (D.C_mulVec hc)]
  have hon : Circuit.On (D.C c ++ X ++ Circuit.inv (D.C c)) T :=
    (hCT.append (hX.mono hqrk)).append hCT.inv
  obtain ⟨X', hX', hX'm⟩ := strip hon hfix
  have hTt : T.erase D.t ⊆ {D.q, D.r, k} := by
    intro x hx
    simp only [T, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  have hqrkS' : ({D.q, D.r, k} : Finset (Fin n)) ⊆ D.S' := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact D.hq
    · exact D.hr
    · exact hk
  refine ⟨X', (hX'.mono hTt).mono hqrkS', Congr.window hT (hCT.append (hX.mono hqrk))
    ((hX'.mono (Finset.erase_subset _ _)).append hCT) ?_⟩
  simp only [Circuit.mat_append, hX'm, Circuit.mat_inv]
  rw [← mul_assoc, unitary_mul_ct hCU, one_mul]

/-- **Lemma 7.4 (c).**  If `‖c‖ < 1`, every `v`-box on `Q` is pushable: Theorem 5.13 (`gen`)
writes it as pieces of type (a) and (b), up to a window on `Q`. -/
theorem pushable_c {c : K} (hc : c.norm < 1) {X : Circuit n} (hX : X.On (D.vs c hc).Q)
    (hXv : ⟦X⟧ *ᵥ D.v c = D.v c) : D.Pushable c X := by
  set E := D.vs c hc
  obtain ⟨ws, hws, hm⟩ := E.gen hX hXv
  have hQ : E.Q.card ≤ 4 := Finset.card_le_four
  have hflat : Circuit.On ws.flatten E.Q := by
    intro g hg
    obtain ⟨u, hu, hgu⟩ := List.mem_flatten.mp hg
    rcases (hws u hu).2 with h | h | h
    · exact (h g hgu).trans (by intro x hx; simp only [VSetup.Q, Finset.mem_insert,
        Finset.mem_singleton] at hx ⊢; tauto)
    · exact (h g hgu).trans (by intro x hx; simp only [VSetup.Q, Finset.mem_insert,
        Finset.mem_singleton] at hx ⊢; tauto)
    · exact (h g hgu).trans (by intro x hx; simp only [VSetup.Q, Finset.mem_insert,
        Finset.mem_singleton] at hx ⊢; tauto)
  refine Pushable.of_congr (Congr.window hQ hX hflat hm) (D.pushable_flatten fun u hu => ?_)
  obtain ⟨huv, hu'⟩ := hws u hu
  rcases hu' with h | h | h
  · exact D.pushable_a hc.le (h.mono fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact D.h₁
      · exact D.h₂)
  · exact D.pushable_b hc.le D.r₂_S''.1 h huv
  · exact D.pushable_b hc.le D.r₁_S''.1 h huv

/-! ## Push (Lemma 7.5) -/

/-- **Lemma 7.5 (push).**  If `M` is a circuit on `S'` with `⟦M⟧ v(c) = v(c)`, then
`C_c M ≡ M' C_c` for a circuit `M'` on `S'`.  If `‖c‖ = 1`, slide.  Otherwise straighten
(Lemma 7.3), use `P(S')`, and push each piece (Lemma 7.4). -/
theorem push {c : K} (hc : c.norm ≤ 1) {M : Circuit n} (hM : M.On D.S')
    (hv : ⟦M⟧ *ᵥ D.v c = D.v c) : ∃ M' : Circuit n, M'.On D.S' ∧ D.C c ++ M ≡ M' ++ D.C c := by
  rcases hc.lt_or_eq with hc' | hc'
  · obtain ⟨M₁, g₁, g₂, hM₁, hg₁, hg₂, hg₂v, hm⟩ := D.straighten hc' hM hv
    have hon : Circuit.On (M₁ ++ g₂.inv ++ g₁.inv) D.S' :=
      ((hM₁.mono D.S''_sub).append (hg₂.inv.mono (D.vs_Q hc'))).append (hg₁.inv.mono D.S''_sub)
    have hcong : M ≡ M₁ ++ g₂.inv ++ g₁.inv := D.IH M _ hM hon hm
    have hg₂iv : ⟦g₂.inv⟧ *ᵥ D.v c = D.v c := by
      rw [Circuit.mat_inv]; exact ct_mulVec_of_mulVec (Circuit.mat_mem g₂) hg₂v
    exact Pushable.of_congr hcong (((D.pushable_a hc hM₁).append
      (D.pushable_c hc' hg₂.inv hg₂iv)).append (D.pushable_a hc hg₁.inv))
  · have hCt := D.C_on_t hc'
    exact ⟨M, hM, Congr.slide (Finset.disjoint_singleton_left.mpr D.t_not_S') hCt hM⟩

end Ind

end Paper
