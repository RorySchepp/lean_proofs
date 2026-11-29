import LeanProofs.ThreeWire.NormalForm
import LeanProofs.ThreeWire.ShortWords

/-!
# Circuit rewriting: relations among 3-wire circuits have length at most 15

For an abstract gate system on three wires (`GateSys 3 γ`, the shape of the gates of
`Defs`), with circuits read left to right:

* the **normal-form circuit** of `U = t₁ ⋯ t_m · c` is `ω(c)` followed by the layer
  circuits of `t_m, …, t₁`, where `ω(c)` has at most 5 gates and each layer at most 2;
* **push**: an element of `C` is moved through the layers, one rewrite (≤ 14 gates) per
  layer, and merged into `ω` (≤ 15 gates);
* **closure**: a normal-form circuit followed by one gate rewrites to the normal form of
  the new matrix;
* **main theorem** (`relations_three`): any relation with the closure properties of
  `EquivLen 15` relates any two circuits with the same matrix.

Every rewrite used replaces a circuit by one with the same matrix, the two having at
most 15 gates together.
-/

namespace TwoLevel.ThreeWire

open GaussRat Matrix TwoLevel.Bridge

local notation "toC" => GaussRat.toComplex

/-- The closure properties of `EquivLen 15`, for an abstract relation on circuits. -/
structure LenRel {γ : Type} (wm : List γ → Matrix (Fin 3) (Fin 3) ℂ)
    (R : List γ → List γ → Prop) : Prop where
  rw : ∀ s s' : List γ, s.length + s'.length ≤ 15 → wm s = wm s' → R s s'
  refl : ∀ w, R w w
  symm : ∀ {w w'}, R w w' → R w' w
  trans : ∀ {w w' w''}, R w w' → R w' w'' → R w w''
  left : ∀ (p : List γ) {w w'}, R w w' → R (p ++ w) (p ++ w')
  right : ∀ (q : List γ) {w w'}, R w w' → R (w ++ q) (w' ++ q)

/-- A unitary acting on at most two wires. -/
def TwoL (X : Mat 3) : Prop :=
  X ∈ unitaryGroup (Fin 3) GaussRat ∧ ∃ T : Finset (Fin 3), T.card ≤ 2 ∧ SupportedOn X T

theorem supported_P13 : SupportedOn P13 {0, 2} := by
  intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [P13]

theorem supported_P23 : SupportedOn P23 {1, 2} := by
  intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [P23]

theorem IsRep.twoL {x : Bool × Mat 3} (h : IsRep x) : TwoL x.2 := by
  rcases x with ⟨_ | _, t⟩
  · rcases h with rfl | rfl
    · exact ⟨P13_mem, _, by decide, supported_P13⟩
    · exact ⟨P23_mem, _, by decide, supported_P23⟩
  · rcases h with rfl | rfl
    · exact ⟨Hd_mem, _, by decide, Hd_supported⟩
    · exact ⟨Submonoid.mul_mem _ Dd_mem Hd_mem, _, by decide, Dd_supported.mul Hd_supported⟩

/-- Two-wire unitaries on wires `{0, 2}` or `{1, 2}` move to wires `{0, 1}` by a swap. -/
theorem card_two_cases : ∀ T : Finset (Fin 3), T.card ≤ 2 →
    T ⊆ {0, 1} ∨ T ⊆ {0, 2} ∨ T ⊆ {1, 2} := by decide

theorem mul_P23_apply (M : Mat 3) (i : Fin 3) :
    (M * P23) i 0 = M i 0 ∧ (M * P23) i 1 = M i 2 ∧ (M * P23) i 2 = M i 1 := by
  simp [P23, Matrix.mul_apply, Fin.sum_univ_three]

theorem mul_P13_apply (M : Mat 3) (i : Fin 3) :
    (M * P13) i 0 = M i 2 ∧ (M * P13) i 1 = M i 1 ∧ (M * P13) i 2 = M i 0 := by
  simp [P13, Matrix.mul_apply, Fin.sum_univ_three]

theorem conj23_apply (G : Mat 3) (a b : Fin 3) :
    (P23 * G * P23) a b = G (![0, 2, 1] a) (![0, 2, 1] b) := by
  rw [Matrix.mul_assoc]
  have r0 : ∀ M j, (P23 * M) 0 j = M 0 j := fun M j => (P23_mul_apply M j).1
  have r1 : ∀ M j, (P23 * M) 1 j = M 2 j := fun M j => (P23_mul_apply M j).2.1
  have r2 : ∀ M j, (P23 * M) 2 j = M 1 j := fun M j => (P23_mul_apply M j).2.2
  have c0 : ∀ M i, (M * P23) i 0 = M i 0 := fun M i => (mul_P23_apply M i).1
  have c1 : ∀ M i, (M * P23) i 1 = M i 2 := fun M i => (mul_P23_apply M i).2.1
  have c2 : ∀ M i, (M * P23) i 2 = M i 1 := fun M i => (mul_P23_apply M i).2.2
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by fin_cases a <;> simp) with rfl | rfl | rfl <;>
  rcases (show b = 0 ∨ b = 1 ∨ b = 2 by fin_cases b <;> simp) with rfl | rfl | rfl <;>
  simp [r0, r1, r2, c0, c1, c2]

theorem conj13_apply (G : Mat 3) (a b : Fin 3) :
    (P13 * G * P13) a b = G (![2, 1, 0] a) (![2, 1, 0] b) := by
  rw [Matrix.mul_assoc]
  have r0 : ∀ M j, (P13 * M) 0 j = M 2 j := fun M j => (P13_mul_apply M j).1
  have r1 : ∀ M j, (P13 * M) 1 j = M 1 j := fun M j => (P13_mul_apply M j).2.1
  have r2 : ∀ M j, (P13 * M) 2 j = M 0 j := fun M j => (P13_mul_apply M j).2.2
  have c0 : ∀ M i, (M * P13) i 0 = M i 2 := fun M i => (mul_P13_apply M i).1
  have c1 : ∀ M i, (M * P13) i 1 = M i 1 := fun M i => (mul_P13_apply M i).2.1
  have c2 : ∀ M i, (M * P13) i 2 = M i 0 := fun M i => (mul_P13_apply M i).2.2
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by fin_cases a <;> simp) with rfl | rfl | rfl <;>
  rcases (show b = 0 ∨ b = 1 ∨ b = 2 by fin_cases b <;> simp) with rfl | rfl | rfl <;>
  simp [r0, r1, r2, c0, c1, c2]

theorem conj_P23 {G : Mat 3} (hS : SupportedOn G {0, 2}) : SupportedOn (P23 * G * P23) {0, 1} := by
  intro a b hab
  rw [conj23_apply, hS _ _ (by fin_cases a <;> fin_cases b <;> revert hab <;> decide)]
  fin_cases a <;> fin_cases b <;> simp [Matrix.one_apply]

theorem conj_P13 {G : Mat 3} (hS : SupportedOn G {1, 2}) : SupportedOn (P13 * G * P13) {0, 1} := by
  intro a b hab
  rw [conj13_apply, hS _ _ (by fin_cases a <;> fin_cases b <;> revert hab <;> decide)]
  fin_cases a <;> fin_cases b <;> simp [Matrix.one_apply]

theorem P13_sq : P13 * P13 = 1 := by
  have := unitary_mul_ct P13_mem; rwa [P13_ct] at this

theorem P23_sq : P23 * P23 = 1 := by
  have := unitary_mul_ct P23_mem; rwa [P23_ct] at this

section Circuits

variable {γ : Type} (S : GateSys 3 γ) (wm : List γ → Matrix (Fin 3) (Fin 3) ℂ)
  (hnil : wm [] = 1) (hcons : ∀ g w, wm (g :: w) = wm w * S.mat g) (hL : Legendre)

/-- A circuit of at most 2 gates for a unitary on two wires. -/
noncomputable def twoWord (X : Mat 3) : List γ := by
  classical
  exact if h : TwoL X then
    Classical.choose (S.dec_two wm hnil hcons h.1 (Classical.choose_spec h.2).1
      (Classical.choose_spec h.2).2)
  else []

/-- A circuit of at most 5 gates for an integral unitary. -/
noncomputable def omegaW (c : Mat 3) : List γ := by
  classical
  exact if h : c ∈ unitaryGroup (Fin 3) GaussRat ∧ IsIntMat c then
    Classical.choose (short_word S wm hnil hcons hL h.1 h.2)
  else []

/-- The normal-form circuit: `ω(c)`, then the layers from the innermost out. -/
noncomputable def nfW : List (Bool × Mat 3) → Mat 3 → List γ
  | [], c => omegaW S wm hnil hcons hL c
  | x :: l, c => nfW l c ++ twoWord S wm hnil hcons x.2

include hnil hcons

theorem twoWord_spec {X : Mat 3} (h : TwoL X) :
    (twoWord S wm hnil hcons X).length ≤ 2 ∧ wm (twoWord S wm hnil hcons X) = X.map toC := by
  classical
  have hs := Classical.choose_spec (S.dec_two wm hnil hcons h.1 (Classical.choose_spec h.2).1
    (Classical.choose_spec h.2).2)
  simp only [twoWord, dif_pos h]
  exact ⟨hs.2.2, hs.1⟩

theorem omegaW_spec {c : Mat 3} (hU : c ∈ unitaryGroup (Fin 3) GaussRat) (hc : IsIntMat c) :
    (omegaW S wm hnil hcons hL c).length ≤ 5 ∧
      wm (omegaW S wm hnil hcons hL c) = c.map toC := by
  classical
  have hs := Classical.choose_spec (short_word S wm hnil hcons hL hU hc)
  simp only [omegaW, dif_pos (And.intro hU hc)]
  exact hs

theorem wm_nfW {l : List (Bool × Mat 3)} {c : Mat 3} (hn : IsNF l c) :
    wm (nfW S wm hnil hcons hL l c) = (nfMat l c).map toC := by
  induction l with
  | nil =>
    simp only [nfW, nfMat, List.map_nil, List.prod_nil, Matrix.one_mul]
    exact (omegaW_spec S wm hnil hcons hL hn.2.2.1 hn.2.2.2.1).2
  | cons x l ih =>
    have hn' : IsNF l c := ⟨fun z hz => hn.1 z (by simp [hz]), hn.2.1.tail, hn.2.2⟩
    rw [nfW, S.wm_append wm hnil hcons, (twoWord_spec S wm hnil hcons
      (hn.1 x (by simp)).twoL).2, ih hn']
    simp only [nfMat, List.map_cons, List.prod_cons, Matrix.map_mul, Matrix.mul_assoc]

variable {R : List γ → List γ → Prop} (hR : LenRel wm R)
include hR

/-- A rewrite between two short circuits with the same matrix. -/
theorem rw_of {s s' : List γ} {M : Mat 3} (hl : s.length + s'.length ≤ 15)
    (hs : wm s = M.map toC) (hs' : wm s' = M.map toC) : R s s' :=
  hR.rw s s' hl (hs.trans hs'.symm)

/-- **Push** an element of `C` through the layers. -/
theorem push (l : List (Bool × Mat 3)) : ∀ (c c'' : Mat 3), IsNF l c → IsC c'' →
    ∃ l' c', IsNF l' c' ∧ l'.map Prod.fst = l.map Prod.fst ∧
      nfMat l' c' = c'' * nfMat l c ∧
      R (nfW S wm hnil hcons hL l c ++ omegaW S wm hnil hcons hL c'')
        (nfW S wm hnil hcons hL l' c') := by
  induction l with
  | nil =>
    intro c c'' hn hc''
    have hc := hn.2.2
    have hcc := hc''.mul hc
    refine ⟨[], c'' * c, ⟨by simp, List.isChain_nil, hcc⟩, rfl, by simp [nfMat], ?_⟩
    have h1 := omegaW_spec S wm hnil hcons hL hc.1 hc.2.1
    have h2 := omegaW_spec S wm hnil hcons hL hc''.1 hc''.2.1
    have h3 := omegaW_spec S wm hnil hcons hL hcc.1 hcc.2.1
    refine rw_of S wm hnil hcons hR (M := c'' * c) (by simp only [nfW, List.length_append]; omega)
      ?_ h3.2
    rw [S.wm_append wm hnil hcons, nfW, h2.2, h1.2, ← Matrix.map_mul]
  | cons x l ih =>
    intro c c'' hn hc''
    obtain ⟨hr, ha, hc⟩ := hn
    have hx := (hr x (by simp)).letter
    obtain ⟨t, ht, hc3⟩ := dec_letter (letter_mul_left (τ := x.1) hx hc'')
    obtain ⟨l', c', hn', hfst, hmat, hR'⟩ :=
      ih c (tᴴ * (c'' * x.2)) ⟨fun z hz => hr z (by simp [hz]), ha.tail, hc⟩ hc3
    have htU : t ∈ unitaryGroup (Fin 3) GaussRat := ht.letter.mem
    refine ⟨(x.1, t) :: l', c', ⟨fun z hz => ?_, alt_of_fst_eq (by simp [hfst]) ha, hn'.2.2⟩,
      by simp [hfst], ?_, ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ht
      · exact hn'.1 z hz
    · simp only [nfMat, List.map_cons, List.prod_cons, Matrix.mul_assoc] at hmat ⊢
      rw [hmat, ← Matrix.mul_assoc t, unitary_mul_ct htU, Matrix.one_mul]
    · -- one rewrite at the outer layer, then the induction hypothesis
      have hw1 := twoWord_spec S wm hnil hcons (hr x (by simp)).twoL
      have hw2 := omegaW_spec S wm hnil hcons hL hc''.1 hc''.2.1
      have hw3 := omegaW_spec S wm hnil hcons hL hc3.1 hc3.2.1
      have hw4 := twoWord_spec (X := t) S wm hnil hcons ht.twoL
      have step : R (twoWord S wm hnil hcons x.2 ++ omegaW S wm hnil hcons hL c'')
          (omegaW S wm hnil hcons hL (tᴴ * (c'' * x.2)) ++ twoWord S wm hnil hcons t) := by
        refine rw_of S wm hnil hcons hR (M := c'' * x.2) (by simp only [List.length_append]; omega)
          (by rw [S.wm_append wm hnil hcons, hw1.2, hw2.2, Matrix.map_mul]) ?_
        rw [S.wm_append wm hnil hcons, hw3.2, hw4.2, ← Matrix.map_mul, ← Matrix.mul_assoc,
          unitary_mul_ct htU, Matrix.one_mul]
      have e1 : nfW S wm hnil hcons hL (x :: l) c ++ omegaW S wm hnil hcons hL c'' =
          nfW S wm hnil hcons hL l c ++ (twoWord S wm hnil hcons x.2 ++
            omegaW S wm hnil hcons hL c'') := by simp [nfW]
      have e2 : nfW S wm hnil hcons hL l c ++ (omegaW S wm hnil hcons hL (tᴴ * (c'' * x.2)) ++
          twoWord S wm hnil hcons t) = (nfW S wm hnil hcons hL l c ++
            omegaW S wm hnil hcons hL (tᴴ * (c'' * x.2))) ++ twoWord S wm hnil hcons t := by simp
      rw [e1]
      refine hR.trans (hR.left _ step) ?_
      rw [e2]
      exact hR.right _ hR'

/-- **Closure**: a normal-form circuit followed by the circuit of a two-wire unitary in
`A ∪ B` rewrites to the normal form of the product. -/
theorem closure {l : List (Bool × Mat 3)} {c : Mat 3} (hn : IsNF l c) {X : Mat 3}
    (hX : TwoL X) (hAB : IsIntMat X ∨ InB X) :
    ∃ l' c', IsNF l' c' ∧ nfMat l' c' = X * nfMat l c ∧
      R (nfW S wm hnil hcons hL l c ++ twoWord S wm hnil hcons X)
        (nfW S wm hnil hcons hL l' c') := by
  have hwX := twoWord_spec S wm hnil hcons hX
  obtain ⟨hr, ha, hc⟩ := hn
  have hω : ∀ {d : Mat 3}, IsC d → (omegaW S wm hnil hcons hL d).length ≤ 5 ∧
      wm (omegaW S wm hnil hcons hL d) = d.map toC :=
    fun hd => omegaW_spec S wm hnil hcons hL hd.1 hd.2.1
  have hT : ∀ {x : Bool × Mat 3}, IsRep x → (twoWord S wm hnil hcons x.2).length ≤ 2 ∧
      wm (twoWord S wm hnil hcons x.2) = x.2.map toC :=
    fun h => twoWord_spec S wm hnil hcons h.twoL
  -- a letter `Y` (as the product `X · x`) in front of layers `l0`
  have outer : ∀ (x : Bool × Mat 3) (l0 : List (Bool × Mat 3)), l = x :: l0 →
      ∀ (τ : Bool) (Y : Mat 3), IsLetter (τ, Y) → Y = X * x.2 →
      (τ = x.1) → ∃ l' c', IsNF l' c' ∧ nfMat l' c' = X * nfMat l c ∧
        R (nfW S wm hnil hcons hL l c ++ twoWord S wm hnil hcons X)
          (nfW S wm hnil hcons hL l' c') := by
    intro x l0 hl τ Y hY hYe hτ
    subst hl
    obtain ⟨t, ht, hc''⟩ := dec_letter hY
    have hn0 : IsNF l0 c := ⟨fun z hz => hr z (by simp [hz]), ha.tail, hc⟩
    obtain ⟨l1, c1, hn1, hfst, hmat, hR1⟩ := push S wm hnil hcons hL hR l0 c _ hn0 hc''
    have htU : t ∈ unitaryGroup (Fin 3) GaussRat := ht.letter.mem
    refine ⟨(τ, t) :: l1, c1, ⟨fun z hz => ?_, ?_, hn1.2.2⟩, ?_, ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ht
      · exact hn1.1 z hz
    · exact alt_of_fst_eq (by simp [hfst, hτ]) ha
    · simp only [nfMat, List.map_cons, List.prod_cons, Matrix.mul_assoc] at hmat ⊢
      rw [hmat, ← Matrix.mul_assoc t, unitary_mul_ct htU, Matrix.one_mul, hYe]
      simp only [Matrix.mul_assoc]
    · have hx := hT (hr x (by simp))
      have h3 := hω hc''
      have h4 := twoWord_spec (X := t) S wm hnil hcons ht.twoL
      have step : R (twoWord S wm hnil hcons x.2 ++ twoWord S wm hnil hcons X)
          (omegaW S wm hnil hcons hL (tᴴ * Y) ++ twoWord S wm hnil hcons t) := by
        refine rw_of S wm hnil hcons hR (M := Y) (by simp only [List.length_append]; omega)
          (by rw [S.wm_append wm hnil hcons, hx.2, hwX.2, ← Matrix.map_mul, hYe]) ?_
        rw [S.wm_append wm hnil hcons, h3.2, h4.2, ← Matrix.map_mul, ← Matrix.mul_assoc,
          unitary_mul_ct htU, Matrix.one_mul]
      have e1 : nfW S wm hnil hcons hL (x :: l0) c ++ twoWord S wm hnil hcons X =
          nfW S wm hnil hcons hL l0 c ++ (twoWord S wm hnil hcons x.2 ++
            twoWord S wm hnil hcons X) := by simp [nfW]
      rw [e1]
      refine hR.trans (hR.left _ step) ?_
      rw [← List.append_assoc]
      exact hR.right _ hR1
  rcases classify hX.1 hAB with hXC | hXA | hXB
  · -- `X ∈ C`
    rcases l with _ | ⟨x, l0⟩
    · have hcc := hXC.mul hc
      refine ⟨[], X * c, ⟨by simp, List.isChain_nil, hcc⟩, by simp [nfMat], ?_⟩
      have h1 := hω hc
      have h3 := hω hcc
      refine rw_of S wm hnil hcons hR (M := X * c) (by simp only [nfW, List.length_append]; omega)
        ?_ h3.2
      rw [nfW, S.wm_append wm hnil hcons, h1.2, hwX.2, Matrix.map_mul]
    · exact outer x l0 rfl x.1 _ (letter_mul_left (hr x (by simp)).letter hXC) rfl rfl
  all_goals
    -- `X` is a letter of type `τ`
    obtain ⟨τ, hXτ⟩ : ∃ τ, IsLetter (τ, X) := by
      first | exact ⟨false, hXA⟩ | exact ⟨true, hXB⟩
    obtain ⟨t0, ht0, hc0⟩ := dec_letter hXτ
    have ht0U : t0 ∈ unitaryGroup (Fin 3) GaussRat := ht0.letter.mem
    have h3 := hω hc0
    have h4 := twoWord_spec (X := t0) S wm hnil hcons ht0.twoL
    have newLayer : R (twoWord S wm hnil hcons X)
        (omegaW S wm hnil hcons hL (t0ᴴ * X) ++ twoWord S wm hnil hcons t0) := by
      refine rw_of S wm hnil hcons hR (M := X) (by simp only [List.length_append]; omega) hwX.2 ?_
      rw [S.wm_append wm hnil hcons, h3.2, h4.2, ← Matrix.map_mul, ← Matrix.mul_assoc,
        unitary_mul_ct ht0U, Matrix.one_mul]
    -- a new outer layer `t0`, after pushing `t0ᴴ X ∈ C` inward
    have fresh : (∀ x ∈ l.head?, τ ≠ x.1) → ∃ l' c', IsNF l' c' ∧ nfMat l' c' = X * nfMat l c ∧
        R (nfW S wm hnil hcons hL l c ++ twoWord S wm hnil hcons X)
          (nfW S wm hnil hcons hL l' c') := by
      intro hhead
      obtain ⟨l1, c1, hn1, hfst, hmat, hR1⟩ :=
        push S wm hnil hcons hL hR l c _ ⟨hr, ha, hc⟩ hc0
      refine ⟨(τ, t0) :: l1, c1, ⟨fun z hz => ?_, ?_, hn1.2.2⟩, ?_, ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact ht0
        · exact hn1.1 z hz
      · rw [alt_iff]
        rw [alt_iff] at ha
        simp only [List.map_cons]
        rw [hfst]
        rcases l with _ | ⟨x, l0⟩
        · exact List.isChain_singleton _
        · exact List.isChain_cons_cons.mpr ⟨hhead x (by simp), by simpa using ha⟩
      · simp only [nfMat, List.map_cons, List.prod_cons, Matrix.mul_assoc] at hmat ⊢
        rw [hmat, ← Matrix.mul_assoc t0, unitary_mul_ct ht0U, Matrix.one_mul]
      · refine hR.trans (hR.left _ newLayer) ?_
        rw [← List.append_assoc]
        exact hR.right _ hR1
    rcases l with _ | ⟨x, l0⟩
    · exact fresh (by simp)
    · by_cases hτ : τ = x.1
      · -- same type as the outer layer: merge
        have hx := (hr x (by simp)).letter
        rcases same_type_mul hXτ (by rw [hτ]; exact hx) with hY | hY
        · -- the product is in `C`: the outer layer disappears
          have hn0 : IsNF l0 c := ⟨fun z hz => hr z (by simp [hz]), ha.tail, hc⟩
          obtain ⟨l1, c1, hn1, hfst, hmat, hR1⟩ := push S wm hnil hcons hL hR l0 c _ hn0 hY
          refine ⟨l1, c1, ⟨hn1.1, alt_of_fst_eq hfst.symm ha.tail, hn1.2.2⟩, ?_, ?_⟩
          · rw [hmat]; simp only [nfMat, List.map_cons, List.prod_cons, Matrix.mul_assoc]
          · have hxw := hT (hr x (by simp))
            have hYw := hω hY
            have step : R (twoWord S wm hnil hcons x.2 ++ twoWord S wm hnil hcons X)
                (omegaW S wm hnil hcons hL (X * x.2)) := by
              refine rw_of S wm hnil hcons hR (M := X * x.2)
                (by simp only [List.length_append]; omega)
                (by rw [S.wm_append wm hnil hcons, hxw.2, hwX.2, ← Matrix.map_mul]) hYw.2
            have e1 : nfW S wm hnil hcons hL (x :: l0) c ++ twoWord S wm hnil hcons X =
                nfW S wm hnil hcons hL l0 c ++ (twoWord S wm hnil hcons x.2 ++
                  twoWord S wm hnil hcons X) := by simp [nfW]
            rw [e1]
            exact hR.trans (hR.left _ step) hR1
        · exact outer x l0 rfl τ _ hY rfl hτ
      · exact fresh (by simpa using hτ)

/-- **Absorbing one gate** into a normal-form circuit. -/
theorem absorb {l : List (Bool × Mat 3)} {c : Mat 3} (hn : IsNF l c) {G : Mat 3}
    (hG : TwoLevelUnitary G) (g : γ) (hg : wm [g] = G.map toC) :
    ∃ l' c', IsNF l' c' ∧ nfMat l' c' = G * nfMat l c ∧
      R (nfW S wm hnil hcons hL l c ++ [g]) (nfW S wm hnil hcons hL l' c') := by
  obtain ⟨hU, T, hT, hS⟩ := hG
  have hTL : TwoL G := ⟨hU, T, hT, hS⟩
  have hwG := twoWord_spec S wm hnil hcons hTL
  by_cases hAB : IsIntMat G ∨ InB G
  · obtain ⟨l', c', hn', hmat, hR'⟩ := closure S wm hnil hcons hL hR hn hTL hAB
    refine ⟨l', c', hn', hmat, hR.trans (hR.left _ ?_) hR'⟩
    exact rw_of S wm hnil hcons hR (M := G) (by simp; omega) hg hwG.2
  push_neg at hAB
  -- move `G` to wires `{0, 1}` with a swap `P`
  obtain ⟨P, hP, hPsq, hPS⟩ : ∃ P : Mat 3, (P = P13 ∨ P = P23) ∧ P * P = 1 ∧
      SupportedOn (P * G * P) {0, 1} := by
    rcases card_two_cases T hT with h | h | h
    · exact absurd (inB_of_supported hU (hS.mono h)) hAB.2
    · exact ⟨P23, Or.inr rfl, P23_sq, conj_P23 (hS.mono h)⟩
    · exact ⟨P13, Or.inl rfl, P13_sq, conj_P13 (hS.mono h)⟩
  have hPU : P ∈ unitaryGroup (Fin 3) GaussRat := by rcases hP with rfl | rfl <;>
    [exact P13_mem; exact P23_mem]
  have hPI : IsIntMat P := by rcases hP with rfl | rfl <;> [exact isIntMat_P13; exact isIntMat_P23]
  have hPT : TwoL P := by
    rcases hP with rfl | rfl
    · exact ⟨P13_mem, _, by decide, supported_P13⟩
    · exact ⟨P23_mem, _, by decide, supported_P23⟩
  have hKU : P * G * P ∈ unitaryGroup (Fin 3) GaussRat :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hPU hU) hPU
  have hKT : TwoL (P * G * P) := ⟨hKU, _, by decide, hPS⟩
  have hwP := twoWord_spec S wm hnil hcons hPT
  have hwK := twoWord_spec S wm hnil hcons hKT
  -- `[g]` is the circuit `P, PGP, P`
  have split : R [g] (twoWord S wm hnil hcons P ++ twoWord S wm hnil hcons (P * G * P) ++
      twoWord S wm hnil hcons P) := by
    refine rw_of S wm hnil hcons hR (M := G) (by simp only [List.length_append, List.length_singleton]; omega)
      hg ?_
    rw [S.wm_append wm hnil hcons, S.wm_append wm hnil hcons, hwP.2, hwK.2, ← Matrix.map_mul,
      ← Matrix.map_mul]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [hPsq, Matrix.mul_one, ← Matrix.mul_assoc, hPsq, Matrix.one_mul]
  obtain ⟨l1, c1, hn1, hm1, hR1⟩ := closure S wm hnil hcons hL hR hn hPT (Or.inl hPI)
  obtain ⟨l2, c2, hn2, hm2, hR2⟩ := closure S wm hnil hcons hL hR hn1 hKT
    (Or.inr (inB_of_supported hKU hPS))
  obtain ⟨l3, c3, hn3, hm3, hR3⟩ := closure S wm hnil hcons hL hR hn2 hPT (Or.inl hPI)
  refine ⟨l3, c3, hn3, ?_, ?_⟩
  · rw [hm3, hm2, hm1]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P, hPsq, Matrix.one_mul, ← Matrix.mul_assoc P P, hPsq, Matrix.one_mul]
  · refine hR.trans (hR.left _ split) ?_
    simp only [← List.append_assoc]
    exact hR.trans (hR.right _ (hR.right _ hR1)) (hR.trans (hR.right _ hR2) hR3)

variable
  (hcases : ∀ g : γ, (∃ j k hjk a b hab ha hb μ hμ hμ1 hμne,
        g = S.mkMap j k hjk a b hab ha hb μ hμ hμ1 hμne) ∨
    (∃ j c hc hc1, g = S.mkPhase j c hc hc1))
include hcases hL

/-- Every circuit is related to the normal form of its matrix. -/
theorem to_nf (w : List γ) :
    ∃ l c, IsNF l c ∧ (nfMat l c).map toC = wm w ∧ R w (nfW S wm hnil hcons hL l c) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨[], 1, ⟨by simp, List.isChain_nil, isC_one⟩, ?_, ?_⟩
    · simp [nfMat, hnil, Matrix.map_one _ (map_zero _) (map_one _)]
    · have h1 := omegaW_spec S wm hnil hcons hL isC_one.1 isC_one.2.1
      refine rw_of S wm hnil hcons hR (M := 1) (by simp [nfW]; omega)
        (by rw [hnil, Matrix.map_one _ (map_zero _) (map_one _)]) h1.2
  | append_singleton w g ih =>
    obtain ⟨l, c, hn, hmat, hR'⟩ := ih
    obtain ⟨G, hG, -, hGm⟩ := S.lift_gate hcases g
    have hg : wm [g] = G.map toC := by rw [S.wm_single wm hnil hcons, hGm]
    obtain ⟨l', c', hn', hmat', hR''⟩ := absorb S wm hnil hcons hL hR hn hG g hg
    refine ⟨l', c', hn', ?_, hR.trans (hR.right _ hR') hR''⟩
    rw [hmat', Matrix.map_mul, hmat, S.wm_append wm hnil hcons, hg]

/-- **Main theorem (three wires, length 15)** for an abstract gate system. -/
theorem relations_three (w w' : List γ) (h : wm w = wm w') : R w w' := by
  obtain ⟨l, c, hn, hm, hR1⟩ := to_nf S wm hnil hcons hL hR hcases w
  obtain ⟨l', c', hn', hm', hR2⟩ := to_nf S wm hnil hcons hL hR hcases w'
  have he : nfMat l c = nfMat l' c' :=
    Matrix.map_injective GaussRat.toComplex_injective
      (show (nfMat l c).map toC = (nfMat l' c').map toC by rw [hm, hm', h])
  obtain ⟨rfl, rfl⟩ := nf_unique l l' c c' hn hn' he
  exact hR.trans hR1 (hR.symm hR2)

end Circuits

end TwoLevel.ThreeWire
