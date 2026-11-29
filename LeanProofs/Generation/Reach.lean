import LeanProofs.Generation.Gate

/-!
# Reachability between unit vectors by two-level moves

`Step S x y`: `x, y` are unit vectors differing in at most two coordinates, all in `S`;
`Reach S` is its reflexive-transitive closure.  `Reach.exists_word` turns a chain of steps
into a word of two-level unitaries supported on `S` sending `v` to `w`.
-/

namespace GaussRat

open Matrix Function

variable {n : ℕ}

def Step (S : Finset (Fin n)) (x y : Fin n → GaussRat) : Prop :=
  IsUnitVec x ∧ IsUnitVec y ∧ (diffSet x y).card ≤ 2 ∧ diffSet x y ⊆ S

def Reach (S : Finset (Fin n)) := Relation.ReflTransGen (Step S)

theorem inner_self_eq_of_unit {x y : Fin n → GaussRat} (hx : IsUnitVec x) (hy : IsUnitVec y) :
    inner x x = inner y y := by
  unfold IsUnitVec at hx hy
  rw [inner_self, inner_self, hx, hy]

theorem Reach.exists_word {S : Finset (Fin n)} {v w : Fin n → GaussRat} (h : Reach S v w) :
    ∃ l : List (Mat n),
      (∀ G ∈ l, TwoLevelUnitary G ∧ SupportedOn G S) ∧ l.prod *ᵥ v = w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], by simp, by simp⟩
  | @head x y hxy _ ih =>
    obtain ⟨l, hl, hw⟩ := ih
    by_cases he : x = y
    · exact ⟨l, hl, he ▸ hw⟩
    obtain ⟨hx, hy, hc, hS⟩ := hxy
    have hi := inner_self_eq_of_unit hx hy
    refine ⟨l ++ [gate x y], fun G hG => ?_, ?_⟩
    · rcases List.mem_append.mp hG with hG | hG
      · exact hl G hG
      · rw [List.mem_singleton.mp hG]
        exact ⟨⟨gate_mem_unitaryGroup he hi, (gate_isLevel x y).mono hc⟩,
          (gate_supportedOn x y).mono hS⟩
    · rw [List.prod_append, List.prod_singleton, ← mulVec_mulVec, gate_mulVec he hi, hw]

theorem Step.mono {S T : Finset (Fin n)} (hST : S ⊆ T) {x y : Fin n → GaussRat}
    (h : Step S x y) : Step T x y :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hST⟩

theorem Reach.mono {S T : Finset (Fin n)} (hST : S ⊆ T) {x y : Fin n → GaussRat}
    (h : Reach S x y) : Reach T x y :=
  Relation.ReflTransGen.mono (fun _ _ => Step.mono hST) x y h

theorem Step.of_agree {S : Finset (Fin n)} {x y : Fin n → GaussRat} {p q : Fin n}
    (hx : IsUnitVec x) (hy : IsUnitVec y) (h : ∀ k, k ≠ p → k ≠ q → x k = y k) (hp : p ∈ S)
    (hq : q ∈ S) : Step S x y := by
  have hd : diffSet x y ⊆ {p, q} := by
    intro k hk
    simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    by_contra hk'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk'
    exact hk (h k hk'.1 hk'.2)
  refine ⟨hx, hy, (Finset.card_le_card hd).trans ((Finset.card_insert_le _ _).trans (by simp)),
    hd.trans ?_⟩
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact hp
  · exact hq

theorem nrmSq_add_two_eq {u x : Fin n → GaussRat} {p q : Fin n} (hpq : p ≠ q)
    (h : ∀ k, k ≠ p → k ≠ q → x k = u k) :
    nrmSq x + (u p).norm + (u q).norm = nrmSq u + (x p).norm + (x q).norm := by
  have hs : ∑ k, ((x k).norm - (u k).norm) =
      ((x p).norm - (u p).norm) + ((x q).norm - (u q).norm) :=
    Finset.sum_eq_add p q hpq (fun c _ hc => by rw [h c hc.1 hc.2, sub_self]) (by simp) (by simp)
  rw [Finset.sum_sub_distrib] at hs
  unfold nrmSq
  linarith

theorem update_update_ne {u : Fin n → GaussRat} {p q k : Fin n} {a b : GaussRat}
    (hp : k ≠ p) (hq : k ≠ q) : update (update u p a) q b k = u k := by
  rw [update_of_ne hq, update_of_ne hp]

theorem update_update_left {u : Fin n → GaussRat} {p q : Fin n} {a b : GaussRat} (hpq : p ≠ q) :
    update (update u p a) q b p = a := by
  rw [update_of_ne hpq, update_self]

theorem update_update_right {u : Fin n → GaussRat} {p q : Fin n} {a b : GaussRat} :
    update (update u p a) q b q = b := update_self _ _ _

theorem step_update {S : Finset (Fin n)} {u : Fin n → GaussRat} {p q : Fin n} {a b : GaussRat}
    (hu : IsUnitVec u) (hpq : p ≠ q) (hp : p ∈ S) (hq : q ∈ S)
    (h : a.norm + b.norm = (u p).norm + (u q).norm) :
    Step S u (update (update u p a) q b) := by
  refine .of_agree hu ?_ (fun k hp hq => (update_update_ne hp hq).symm) hp hq
  have := nrmSq_add_two_eq (u := u) (x := update (update u p a) q b) hpq
    fun k hp hq => update_update_ne hp hq
  rw [update_update_left hpq, update_update_right] at this
  unfold IsUnitVec at *
  linarith

theorem supp_update_subset {u : Fin n → GaussRat} {T : Finset (Fin n)} {p q : Fin n}
    {a b : GaussRat} (hu : supp u ⊆ T) (hp : p ∈ T) (hq : q ∈ T) :
    supp (update (update u p a) q b) ⊆ T := by
  intro k hk
  by_cases hkp : k = p
  · exact hkp ▸ hp
  by_cases hkq : k = q
  · exact hkq ▸ hq
  rw [mem_supp, update_update_ne hkp hkq] at hk
  exact hu (mem_supp.mpr hk)

theorem card_supp_lt_of_zero {u u' : Fin n → GaussRat} (hs : supp u' ⊆ supp u) {q : Fin n}
    (hq : q ∈ supp u) (hq' : u' q = 0) : (supp u').card < (supp u).card := by
  refine Finset.card_lt_card ⟨hs, fun h => ?_⟩
  exact mem_supp.mp (h hq) hq'

end GaussRat
