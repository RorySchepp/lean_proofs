import LeanProofs.Bridge.GateSys
import LeanProofs.Bounded.Weight
import LeanProofs.ThreeWire.Circuits

/-!
# Bounded four-wire relations for an abstract gate system

`relationsBounded`: if on four wires every relation (over `GaussRat`) follows from relations
of weight at most `L` (`GaussRat.FourW L`, with `L ≥ 15`), then for an abstract gate system on
any number of wires, two words with the same matrix are related by rewrites on at most four
wires of total length at most `L` gates.  (A two-level unitary of weight `w` is a word of at
most `w` gates, `dec_length_wt`.)

* `n ≥ 4`: `GaussRat.equivKW_of_prod_eq`, then each two-level letter becomes at most `wt` gates;
* `n = 3`: the three-wire theorem (length `15 ≤ L`);
* `n ≤ 2`: every word is related to its product (`GaussRat.equivKL_small`).
-/

open Matrix

namespace TwoLevel.Bridge

open GaussRat (Mat SupportedOn TwoLevelUnitary toComplex)

local notation "toC" => GaussRat.toComplex

variable {n : ℕ}

namespace GateSys

variable {γ : Type} (S : GateSys n γ)

section Words

variable (wm : List γ → Matrix (Fin n) (Fin n) ℂ) (hnil : wm [] = 1)
  (hcons : ∀ g w, wm (g :: w) = wm w * S.mat g)
include hnil hcons

theorem dec_length (G : Mat n) : (S.dec wm hnil hcons G).length ≤ 2 := by
  by_cases h : TwoLevelUnitary G
  · exact (S.dec_length_wt wm hnil hcons h).trans (GaussRat.wt_le_two G)
  · simp [dec, h]

theorem tr_length (l : List (Mat n)) : (S.tr wm hnil hcons l).length ≤ 2 * l.length := by
  induction l with
  | nil => simp [tr]
  | cons G l ih =>
    simp only [tr, List.length_append, List.length_cons]
    have := S.dec_length wm hnil hcons G
    omega

theorem tr_length_w {l : List (Mat n)} (hl : ∀ G ∈ l, TwoLevelUnitary G) :
    (S.tr wm hnil hcons l).length ≤ GaussRat.wlen l := by
  induction l with
  | nil => simp [tr]
  | cons G l ih =>
    simp only [tr, List.length_append, GaussRat.wlen_cons]
    have := S.dec_length_wt wm hnil hcons (hl G List.mem_cons_self)
    have := ih fun H hH => hl H (List.mem_cons_of_mem _ hH)
    omega

/-- **Bounded four-wire relations** for an abstract gate system, given the weighted bound `L` on
four wires over `GaussRat`. -/
theorem relationsBounded (hL : GaussRat.Legendre) {L : ℕ} (hF : GaussRat.FourW L) (h15 : 15 ≤ L)
    (hcases : ∀ g : γ, (∃ j k hjk a b hab ha hb μ hμ hμ1, g = S.mkMap j k hjk a b hab ha hb μ hμ hμ1) ∨
      (∃ j c hc hc1, g = S.mkPhase j c hc hc1))
    (R : List γ → List γ → Prop)
    (hrw : ∀ (s s' : List γ) (T : Finset (Fin n)), T.card ≤ 4 → (∀ g ∈ s, S.wires g ⊆ T) →
      (∀ g ∈ s', S.wires g ⊆ T) → s.length + s'.length ≤ L → wm s = wm s' → R s s')
    (hrefl : ∀ w, R w w) (hsymm : ∀ {w w'}, R w w' → R w' w)
    (htrans : ∀ {w w' w''}, R w w' → R w' w'' → R w w'')
    (hleft : ∀ (p : List γ) {w w'}, R w w' → R (p ++ w) (p ++ w'))
    (hright : ∀ (q : List γ) {w w'}, R w w' → R (w ++ q) (w' ++ q))
    (w w' : List γ) (h : wm w = wm w') : R w w' := by
  by_cases hn3 : n = 3
  · subst hn3
    exact ThreeWire.relations_three S wm hnil hcons hL (R := R)
      ⟨fun s s' hl hm => hrw s s' Finset.univ (by simp) (by simp) (by simp) (by omega) hm,
        hrefl, hsymm, htrans, hleft, hright⟩ hcases w w' h
  choose Lg hL2 hLS hLmat using S.lift_gate hcases
  let lift : List γ → List (Mat n) := fun w => (w.map Lg).reverse
  have lift_cons : ∀ g w, lift (g :: w) = lift w ++ [Lg g] := by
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
  have back : ∀ w, R w (S.tr wm hnil hcons (lift w)) := by
    intro w
    induction w with
    | nil => simpa [lift, tr] using hrefl []
    | cons g w ih =>
      have e1 : S.tr wm hnil hcons (lift (g :: w)) =
          S.dec wm hnil hcons (Lg g) ++ S.tr wm hnil hcons (lift w) := by
        rw [lift_cons, S.tr_append]; simp [tr]
      have hspec := S.dec_spec wm hnil hcons (hL2 g)
      have hg : R [g] (S.dec wm hnil hcons (Lg g)) :=
        hrw _ _ (S.wires g) ((S.card_wires hcases g).trans (by norm_num))
          (by simp) (hspec.2 _ (hLS g))
          (by have := S.dec_length wm hnil hcons (Lg g); simp; omega)
          (by rw [S.wm_single wm hnil hcons, hspec.1, hLmat])
      rw [e1, show g :: w = [g] ++ w from rfl]
      exact htrans (hright w hg) (hleft _ ih)
  set L' := max L 6
  have fwd : ∀ x y, GaussRat.EquivKW 4 L' x y →
      R (S.tr wm hnil hcons x) (S.tr wm hnil hcons y) := by
    intro x y hxy
    induction hxy with
    | @rel x y hr =>
      obtain ⟨W, hW, hx, hy, hl, hp⟩ := hr
      refine hrw _ _ W hW (S.wires_tr wm hnil hcons hx) (S.wires_tr wm hnil hcons hy) ?_
        (by rw [S.wm_tr wm hnil hcons (fun G hG => (hx G hG).1),
          S.wm_tr wm hnil hcons (fun G hG => (hy G hG).1), hp])
      have h1 := S.tr_length_w wm hnil hcons (fun G hG => (hx G hG).1)
      have h2 := S.tr_length_w wm hnil hcons (fun G hG => (hy G hG).1)
      have : L' ≤ L := max_le le_rfl (by omega)
      omega
    | refl => exact hrefl _
    | symm _ ih => exact hsymm ih
    | trans _ _ ih₁ ih₂ => exact htrans ih₁ ih₂
    | append _ _ ih₁ ih₂ =>
      rw [S.tr_append, S.tr_append]
      exact htrans (hright _ ih₂) (hleft _ ih₁)
  have hprod : (lift w).prod = (lift w').prod := by
    exact Matrix.map_injective GaussRat.toComplex_injective
      (show (lift w).prod.map toC = (lift w').prod.map toC by rw [lift_prod, lift_prod, h])
  have hE : GaussRat.EquivKW 4 L' (lift w) (lift w') := by
    rcases Nat.lt_or_ge n 4 with hlt | hge
    · have hn2 : n ≤ 2 := by omega
      have e1 := GaussRat.equivKW_small (k := 4) (by omega) hn2 (lift_two w)
      have e2 := GaussRat.equivKW_small (k := 4) (by omega) hn2 (lift_two w')
      rw [hprod] at e1
      exact GaussRat.EquivKW.mono (le_max_right _ _) (e1.trans e2.symm)
    · exact GaussRat.EquivKW.mono (le_max_left _ _)
        (GaussRat.equivKW_of_prod_eq hL hF hge (lift_two w) (lift_two w') hprod)
  exact htrans (back w) (htrans (fwd _ _ hE) (hsymm (back w')))

end Words

end GateSys

end TwoLevel.Bridge
