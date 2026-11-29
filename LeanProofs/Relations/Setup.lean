import LeanProofs.Relations.Pack
import LeanProofs.Key.Statement

/-!
# The inductive setup for Theorem B

`EqOn k S`: words on `S` with equal products are `EquivK k`-related.  A `Setup` fixes a wire
bound `k ≥ 4`, a set `S` of more than `k` wires, a wire `t ∈ S`, two further wires `q ≠ r`, and
the induction hypothesis `EqOn k (S.erase t)`.  For `k = 4` it also carries KEY (`KeyAll`), which
replaces the one five-wire rewrite of the straightening step.

For a unit vector `u` on `S` we build a canonical word `col u` on `S` with
`col u · e t = u`: first `C c` moves `e t` to the vector `V c = c·e t + pack q r (1 - |c|²)`
using only wires `t, q, r`, then `N u` moves `V (u t)` to `u` without touching `t`.
-/

namespace GaussRat

open Matrix

variable {n : ℕ}

def EqOn (k : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ w w' : List (Mat n), OnW S w → OnW S w' → w.prod = w'.prod → EquivK k w w'

/-- KEY for every positive `N`. -/
def KeyAll : Prop := ∀ N : ℚ, 0 < N → Key.KeyStatement N

structure Setup (n : ℕ) where
  hL : Legendre
  k : ℕ
  hk : 4 ≤ k
  hK : 5 ≤ k ∨ KeyAll
  S : Finset (Fin n)
  t : Fin n
  q : Fin n
  r : Fin n
  ht : t ∈ S
  hq : q ∈ S.erase t
  hr : r ∈ S.erase t
  hqr : q ≠ r
  big : k + 1 ≤ S.card
  IH : EqOn k (S.erase t)

namespace Setup

variable (D : Setup n)

abbrev Lo : Finset (Fin n) := D.S.erase D.t

abbrev Lo2 : Finset (Fin n) := D.Lo \ {D.q, D.r}

def UnitOn (u : Fin n → GaussRat) : Prop := IsUnitVec u ∧ supp u ⊆ D.S

theorem q_ne_t : D.q ≠ D.t := (Finset.mem_erase.mp D.hq).1
theorem r_ne_t : D.r ≠ D.t := (Finset.mem_erase.mp D.hr).1
theorem q_mem : D.q ∈ D.S := (Finset.mem_erase.mp D.hq).2
theorem r_mem : D.r ∈ D.S := (Finset.mem_erase.mp D.hr).2
theorem t_not_Lo : D.t ∉ D.Lo := Finset.notMem_erase _ _
theorem Lo_sub : D.Lo ⊆ D.S := Finset.erase_subset _ _
theorem Lo2_sub : D.Lo2 ⊆ D.Lo := Finset.sdiff_subset

theorem mem_Lo {k : Fin n} : k ∈ D.Lo ↔ k ≠ D.t ∧ k ∈ D.S := Finset.mem_erase

theorem mem_Lo2 {k : Fin n} : k ∈ D.Lo2 ↔ k ∈ D.Lo ∧ k ≠ D.q ∧ k ≠ D.r := by
  simp [Lo2, Finset.mem_sdiff, not_or]

theorem tqr_sub : ({D.t, D.q, D.r} : Finset (Fin n)) ⊆ D.S := by
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact D.ht
  · exact D.q_mem
  · exact D.r_mem

theorem disj_Lo2_tqr : Disjoint D.Lo2 {D.t, D.q, D.r} := by
  rw [Finset.disjoint_left]
  intro k hk hk'
  rw [mem_Lo2, mem_Lo] at hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk'
  rcases hk' with rfl | rfl | rfl
  · exact hk.1.1 rfl
  · exact hk.2.1 rfl
  · exact hk.2.2 rfl

theorem disj_Lo_t : Disjoint D.Lo {D.t} :=
  Finset.disjoint_singleton_right.mpr D.t_not_Lo

theorem one_lt_card_Lo2 : 1 < D.Lo2.card := by
  have h1 : D.Lo.card = D.S.card - 1 := Finset.card_erase_of_mem D.ht
  have h2 : D.Lo2.card = D.Lo.card - ({D.q, D.r} : Finset (Fin n)).card := by
    refine Finset.card_sdiff_of_subset ?_
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact D.hq
    · exact D.hr
  have h3 : ({D.q, D.r} : Finset (Fin n)).card = 2 := Finset.card_pair D.hqr
  have := D.big
  have := D.hk
  omega

theorem exists_Lo2 : ∃ x, x ∈ D.Lo2 := by
  obtain ⟨x, hx, -⟩ := Finset.one_lt_card.mp D.one_lt_card_Lo2
  exact ⟨x, hx⟩

theorem unitOn_e : D.UnitOn (e D.t) :=
  ⟨isUnitVec_single _, (supp_single_subset _ _).trans (Finset.singleton_subset_iff.mpr D.ht)⟩

theorem unitOn_mulVec {u : Fin n → GaussRat} (hu : D.UnitOn u) {M : Mat n}
    (hM : M ∈ unitaryGroup (Fin n) GaussRat) (hS : SupportedOn M D.S) : D.UnitOn (M *ᵥ u) :=
  ⟨isUnitVec_unitary hM hu.1, supp_mulVec_subset hS hu.2⟩

theorem UnitOn.norm_le {u : Fin n → GaussRat} (hu : D.UnitOn u) : (u D.t).norm ≤ 1 :=
  norm_le_one hu.1 D.t

noncomputable def V (c : GaussRat) : Fin n → GaussRat :=
  Pi.single D.t c + pack D.q D.r (1 - c.norm)

theorem pack_t (m : ℚ) : pack D.q D.r m D.t = 0 :=
  pack_apply_of_ne D.q_ne_t.symm D.r_ne_t.symm m

theorem V_apply_t (c : GaussRat) : D.V c D.t = c := by
  simp [V, D.pack_t]

theorem V_disjoint (c : GaussRat) (m : ℚ) :
    ∀ k, (Pi.single D.t c : Fin n → GaussRat) k = 0 ∨ pack D.q D.r m k = 0 := by
  intro k
  by_cases hk : k = D.t
  · subst hk; right; exact D.pack_t _
  · left; simp [hk]

theorem unit_V {c : GaussRat} (hc : c.norm ≤ 1) : IsUnitVec (D.V c) := by
  unfold IsUnitVec V
  rw [nrmSq_add_of_disjoint (D.V_disjoint c _), nrmSq_single, nrmSq_pack D.hqr (by linarith)]
  ring

theorem supp_V (c : GaussRat) : supp (D.V c) ⊆ {D.t, D.q, D.r} := by
  intro k hk
  rw [mem_supp] at hk
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_contra h
  push Not at h
  apply hk
  simp [V, h.1, pack_apply_of_ne h.2.1 h.2.2]

theorem supp_V_S (c : GaussRat) : supp (D.V c) ⊆ D.S := (D.supp_V c).trans D.tqr_sub

theorem V_of_norm_one {c : GaussRat} (hc : c.norm = 1) : D.V c = Pi.single D.t c := by
  simp [V, hc, pack_zero]

theorem V_one : D.V 1 = e D.t := D.V_of_norm_one norm_one

def ColSpec (c : GaussRat) (w : List (Mat n)) : Prop :=
  OnW (insert D.t (supp (D.V c))) w ∧ w.prod *ᵥ e D.t = D.V c ∧ (D.V c = e D.t → w = [])

open Classical in
noncomputable def C (c : GaussRat) : List (Mat n) :=
  if h : ∃ w, D.ColSpec c w then h.choose else []

theorem C_spec {c : GaussRat} (hc : c.norm ≤ 1) : D.ColSpec c (D.C c) := by
  have hex : ∃ w, D.ColSpec c w := by
    by_cases hV : D.V c = e D.t
    · exact ⟨[], OnW.nil, by rw [List.prod_nil, one_mulVec, hV], fun _ => rfl⟩
    · have hn : nrmSq (e D.t) = nrmSq (D.V c) := by
        rw [show nrmSq (D.V c) = 1 from D.unit_V hc]; exact isUnitVec_single _
      obtain ⟨w, hw, hp⟩ := exists_word_of_gate D.hL hn (diffSet_subset'
        ((supp_single_subset _ _).trans (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
        (Finset.subset_insert _ _))
      exact ⟨w, hw, by rw [hp, gate_mulVec' hn], fun h => absurd h hV⟩
  simp only [C, hex, ↓reduceDIte]
  exact hex.choose_spec

theorem C_on {c : GaussRat} (hc : c.norm ≤ 1) : OnW {D.t, D.q, D.r} (D.C c) :=
  (D.C_spec hc).1.mono (Finset.insert_subset (by simp) (D.supp_V c))

theorem C_on_S {c : GaussRat} (hc : c.norm ≤ 1) : OnW D.S (D.C c) :=
  (D.C_on hc).mono D.tqr_sub

theorem C_mulVec {c : GaussRat} (hc : c.norm ≤ 1) : (D.C c).prod *ᵥ e D.t = D.V c :=
  (D.C_spec hc).2.1

theorem C_on_t {c : GaussRat} (hc : c.norm = 1) : OnW {D.t} (D.C c) := by
  refine (D.C_spec hc.le).1.mono (Finset.insert_subset (by simp) ?_)
  rw [D.V_of_norm_one hc]; exact supp_single_subset _ _

theorem C_one : D.C 1 = [] := (D.C_spec norm_one.le).2.2 D.V_one

open Classical in
noncomputable def N (u : Fin n → GaussRat) : List (Mat n) :=
  if h : ∃ w, OnW D.Lo w ∧ w.prod = gate (D.V (u D.t)) u then h.choose else []

theorem nrmSq_V {u : Fin n → GaussRat} (hu : D.UnitOn u) : nrmSq (D.V (u D.t)) = nrmSq u := by
  rw [show nrmSq u = 1 from hu.1]; exact D.unit_V hu.norm_le

theorem diffSet_V_sub {u : Fin n → GaussRat} (hu : D.UnitOn u) :
    diffSet (D.V (u D.t)) u ⊆ D.Lo := by
  rw [Lo, ← Finset.sdiff_singleton_eq_erase]
  exact diffSet_subset (D.supp_V_S _) hu.2 fun k hk => by
    rw [Finset.mem_singleton.mp hk, V_apply_t]

theorem N_spec {u : Fin n → GaussRat} (hu : D.UnitOn u) :
    OnW D.Lo (D.N u) ∧ (D.N u).prod = gate (D.V (u D.t)) u := by
  have hex := exists_word_of_gate D.hL (D.nrmSq_V hu) (D.diffSet_V_sub hu)
  simp only [N, hex, ↓reduceDIte]
  exact hex.choose_spec

theorem N_mulVec {u : Fin n → GaussRat} (hu : D.UnitOn u) :
    (D.N u).prod *ᵥ D.V (u D.t) = u := by
  rw [(D.N_spec hu).2, gate_mulVec' (D.nrmSq_V hu)]

noncomputable def col (u : Fin n → GaussRat) : List (Mat n) := D.N u ++ D.C (u D.t)

theorem col_on {u : Fin n → GaussRat} (hu : D.UnitOn u) : OnW D.S (D.col u) :=
  ((D.N_spec hu).1.mono D.Lo_sub).append (D.C_on_S hu.norm_le)

theorem col_mulVec {u : Fin n → GaussRat} (hu : D.UnitOn u) : (D.col u).prod *ᵥ e D.t = u := by
  rw [col, List.prod_append, ← mulVec_mulVec, D.C_mulVec hu.norm_le, D.N_mulVec hu]

end Setup

end GaussRat
