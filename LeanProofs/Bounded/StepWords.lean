import LeanProofs.Bounded.E0
import LeanProofs.Generation.Weight

/-!
# Cheap realizers of the neighbours of `E0`

Every even self-dual neighbour of `E0` is `w E0` for a word `w` of at most four gates.  For each
of the 46 certificate unitaries `Y` of `NbrCerts*` we give such a word (`goodY*`): the gates are
the quasi-reflections `sg*`, and `eBinv Yᴴ w eB` is integral, so `w E0 ≤ Y E0` (and then equal,
both being self-dual).  The words were found by a breadth-first search over gates; the proofs are
kernel computations.
-/

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix

/-- A word of at most four gates `w` with `w E0 ⊆ Y E0`. -/
def GoodY (Y : Mat 4) : Prop :=
  ∃ l : List (Mat 4), (∀ G ∈ l, IsGt G) ∧ l.length ≤ 4 ∧ IsIntMat4 (eBinv * Yᴴ * l.prod * eB)

theorem card_supp_le_two {d : Fin 4 → GaussRat} (j k : Fin 4) (h : ∀ i, i ≠ j → i ≠ k → d i = 0) :
    (supp d).card ≤ 2 := by
  classical
  refine (Finset.card_le_card (supp_subset_of (A := {j, k}) fun i hi => ?_)).trans
    Finset.card_le_two
  exact h i (fun e => hi (by simp [e])) (fun e => hi (by simp [e]))

def sg0 : Mat 4 :=
  !![⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem isGt_sg0 : IsGt sg0 := by
  refine ⟨![⟨2, 2⟩, ⟨2, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1⟩, by ext <;> simp, card_supp_le_two 0 1 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨2, 2⟩, ⟨2, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩] : Fin 4 → GaussRat) ![⟨2, 2⟩, ⟨2, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩] = ⟨16, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, 1⟩ - 1 : GaussRat) / ⟨16, 0⟩ = ⟨-1/16, 1/16⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [sg0] <;> norm_num

def sg1 : Mat 4 :=
  !![⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem isGt_sg1 : IsGt sg1 := by
  refine ⟨![⟨1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1⟩, by ext <;> simp, card_supp_le_two 0 1 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩] : Fin 4 → GaussRat) ![⟨1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩] = ⟨4, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, 1⟩ - 1 : GaussRat) / ⟨4, 0⟩ = ⟨-1/4, 1/4⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [sg1] <;> norm_num

def sg2 : Mat 4 :=
  !![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem isGt_sg2 : IsGt sg2 := by
  refine ⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1⟩, by ext <;> simp, card_supp_le_two 0 1 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩] : Fin 4 → GaussRat) ![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩] = ⟨1, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, 1⟩ - 1 : GaussRat) / ⟨1, 0⟩ = ⟨-1, 1⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [sg2] <;> norm_num

def sg3 : Mat 4 :=
  !![⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem isGt_sg3 : IsGt sg3 := by
  refine ⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1⟩, by ext <;> simp, card_supp_le_two 0 1 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩] : Fin 4 → GaussRat) ![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩] = ⟨8, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, 1⟩ - 1 : GaussRat) / ⟨8, 0⟩ = ⟨-1/8, 1/8⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [sg3] <;> norm_num

def sg4 : Mat 4 :=
  !![⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem isGt_sg4 : IsGt sg4 := by
  refine ⟨![⟨1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1⟩, by ext <;> simp, card_supp_le_two 0 1 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩] : Fin 4 → GaussRat) ![⟨1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩] = ⟨4, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, 1⟩ - 1 : GaussRat) / ⟨4, 0⟩ = ⟨-1/4, 1/4⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [sg4] <;> norm_num

def sg5 : Mat 4 :=
  !![⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem isGt_sg5 : IsGt sg5 := by
  refine ⟨![⟨2, 2⟩, ⟨0, 0⟩, ⟨2, 2⟩, ⟨0, 0⟩], ⟨0, 1⟩, by ext <;> simp, card_supp_le_two 0 2 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨2, 2⟩, ⟨0, 0⟩, ⟨2, 2⟩, ⟨0, 0⟩] : Fin 4 → GaussRat) ![⟨2, 2⟩, ⟨0, 0⟩, ⟨2, 2⟩, ⟨0, 0⟩] = ⟨16, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, 1⟩ - 1 : GaussRat) / ⟨16, 0⟩ = ⟨-1/16, 1/16⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [sg5] <;> norm_num

def sg6 : Mat 4 :=
  !![⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem isGt_sg6 : IsGt sg6 := by
  refine ⟨![⟨1, 1⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩], ⟨0, 1⟩, by ext <;> simp, card_supp_le_two 0 2 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨1, 1⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩] : Fin 4 → GaussRat) ![⟨1, 1⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩] = ⟨4, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, 1⟩ - 1 : GaussRat) / ⟨4, 0⟩ = ⟨-1/4, 1/4⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [sg6] <;> norm_num

def sg7 : Mat 4 :=
  !![⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩]

theorem isGt_sg7 : IsGt sg7 := by
  refine ⟨![⟨2, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 2⟩], ⟨0, 1⟩, by ext <;> simp, card_supp_le_two 0 3 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨2, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 2⟩] : Fin 4 → GaussRat) ![⟨2, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 2⟩] = ⟨16, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, 1⟩ - 1 : GaussRat) / ⟨16, 0⟩ = ⟨-1/16, 1/16⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [sg7] <;> norm_num

def sg8 : Mat 4 :=
  !![⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩]

theorem isGt_sg8 : IsGt sg8 := by
  refine ⟨![⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩], ⟨0, 1⟩, by ext <;> simp, card_supp_le_two 0 3 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩] : Fin 4 → GaussRat) ![⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩] = ⟨4, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, 1⟩ - 1 : GaussRat) / ⟨4, 0⟩ = ⟨-1/4, 1/4⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [sg8] <;> norm_num

def sg9 : Mat 4 :=
  !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem isGt_sg9 : IsGt sg9 := by
  refine ⟨![⟨0, 0⟩, ⟨2, 2⟩, ⟨2, 2⟩, ⟨0, 0⟩], ⟨0, 1⟩, by ext <;> simp, card_supp_le_two 1 2 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨0, 0⟩, ⟨2, 2⟩, ⟨2, 2⟩, ⟨0, 0⟩] : Fin 4 → GaussRat) ![⟨0, 0⟩, ⟨2, 2⟩, ⟨2, 2⟩, ⟨0, 0⟩] = ⟨16, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, 1⟩ - 1 : GaussRat) / ⟨16, 0⟩ = ⟨-1/16, 1/16⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [sg9] <;> norm_num

def sg10 : Mat 4 :=
  !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem isGt_sg10 : IsGt sg10 := by
  refine ⟨![⟨0, 0⟩, ⟨2, 2⟩, ⟨2, 2⟩, ⟨0, 0⟩], ⟨0, -1⟩, by ext <;> simp, card_supp_le_two 1 2 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨0, 0⟩, ⟨2, 2⟩, ⟨2, 2⟩, ⟨0, 0⟩] : Fin 4 → GaussRat) ![⟨0, 0⟩, ⟨2, 2⟩, ⟨2, 2⟩, ⟨0, 0⟩] = ⟨16, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, -1⟩ - 1 : GaussRat) / ⟨16, 0⟩ = ⟨-1/16, -1/16⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [sg10] <;> norm_num

def sg11 : Mat 4 :=
  !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem isGt_sg11 : IsGt sg11 := by
  refine ⟨![⟨0, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩], ⟨0, 1⟩, by ext <;> simp, card_supp_le_two 1 2 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨0, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩] : Fin 4 → GaussRat) ![⟨0, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩] = ⟨4, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, 1⟩ - 1 : GaussRat) / ⟨4, 0⟩ = ⟨-1/4, 1/4⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [sg11] <;> norm_num

def sg12 : Mat 4 :=
  !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem isGt_sg12 : IsGt sg12 := by
  refine ⟨![⟨0, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩], ⟨0, -1⟩, by ext <;> simp, card_supp_le_two 1 2 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨0, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩] : Fin 4 → GaussRat) ![⟨0, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩] = ⟨4, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, -1⟩ - 1 : GaussRat) / ⟨4, 0⟩ = ⟨-1/4, -1/4⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [sg12] <;> norm_num

def sg13 : Mat 4 :=
  !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem isGt_sg13 : IsGt sg13 := by
  refine ⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 1⟩, by ext <;> simp, card_supp_le_two 1 2 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩] : Fin 4 → GaussRat) ![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩] = ⟨8, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, 1⟩ - 1 : GaussRat) / ⟨8, 0⟩ = ⟨-1/8, 1/8⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [sg13] <;> norm_num

def sg14 : Mat 4 :=
  !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem isGt_sg14 : IsGt sg14 := by
  refine ⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, -1⟩, by ext <;> simp, card_supp_le_two 1 2 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩] : Fin 4 → GaussRat) ![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩] = ⟨8, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, -1⟩ - 1 : GaussRat) / ⟨8, 0⟩ = ⟨-1/8, -1/8⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [sg14] <;> norm_num

def sg15 : Mat 4 :=
  !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem isGt_sg15 : IsGt sg15 := by
  refine ⟨![⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩], ⟨0, 1⟩, by ext <;> simp, card_supp_le_two 1 2 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩] : Fin 4 → GaussRat) ![⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩] = ⟨4, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, 1⟩ - 1 : GaussRat) / ⟨4, 0⟩ = ⟨-1/4, 1/4⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [sg15] <;> norm_num

def sg16 : Mat 4 :=
  !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem isGt_sg16 : IsGt sg16 := by
  refine ⟨![⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩], ⟨0, -1⟩, by ext <;> simp, card_supp_le_two 1 2 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩] : Fin 4 → GaussRat) ![⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩] = ⟨4, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, -1⟩ - 1 : GaussRat) / ⟨4, 0⟩ = ⟨-1/4, -1/4⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [sg16] <;> norm_num

def sg17 : Mat 4 :=
  !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩]

theorem isGt_sg17 : IsGt sg17 := by
  refine ⟨![⟨0, 0⟩, ⟨2, 2⟩, ⟨0, 0⟩, ⟨2, 2⟩], ⟨0, 1⟩, by ext <;> simp, card_supp_le_two 1 3 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨0, 0⟩, ⟨2, 2⟩, ⟨0, 0⟩, ⟨2, 2⟩] : Fin 4 → GaussRat) ![⟨0, 0⟩, ⟨2, 2⟩, ⟨0, 0⟩, ⟨2, 2⟩] = ⟨16, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, 1⟩ - 1 : GaussRat) / ⟨16, 0⟩ = ⟨-1/16, 1/16⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [sg17] <;> norm_num

def sg18 : Mat 4 :=
  !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩]

theorem isGt_sg18 : IsGt sg18 := by
  refine ⟨![⟨0, 0⟩, ⟨2, 2⟩, ⟨0, 0⟩, ⟨2, 2⟩], ⟨0, -1⟩, by ext <;> simp, card_supp_le_two 1 3 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨0, 0⟩, ⟨2, 2⟩, ⟨0, 0⟩, ⟨2, 2⟩] : Fin 4 → GaussRat) ![⟨0, 0⟩, ⟨2, 2⟩, ⟨0, 0⟩, ⟨2, 2⟩] = ⟨16, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, -1⟩ - 1 : GaussRat) / ⟨16, 0⟩ = ⟨-1/16, -1/16⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [sg18] <;> norm_num

def sg19 : Mat 4 :=
  !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩]

theorem isGt_sg19 : IsGt sg19 := by
  refine ⟨![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, -1⟩], ⟨0, 1⟩, by ext <;> simp, card_supp_le_two 1 3 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, -1⟩] : Fin 4 → GaussRat) ![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, -1⟩] = ⟨4, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, 1⟩ - 1 : GaussRat) / ⟨4, 0⟩ = ⟨-1/4, 1/4⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [sg19] <;> norm_num

def sg20 : Mat 4 :=
  !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩]

theorem isGt_sg20 : IsGt sg20 := by
  refine ⟨![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, -1⟩], ⟨0, -1⟩, by ext <;> simp, card_supp_le_two 1 3 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, -1⟩] : Fin 4 → GaussRat) ![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, -1⟩] = ⟨4, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, -1⟩ - 1 : GaussRat) / ⟨4, 0⟩ = ⟨-1/4, -1/4⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [sg20] <;> norm_num

def sg21 : Mat 4 :=
  !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩]

theorem isGt_sg21 : IsGt sg21 := by
  refine ⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1⟩, by ext <;> simp, card_supp_le_two 1 3 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩] : Fin 4 → GaussRat) ![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩] = ⟨8, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, 1⟩ - 1 : GaussRat) / ⟨8, 0⟩ = ⟨-1/8, 1/8⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [sg21] <;> norm_num

def sg22 : Mat 4 :=
  !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩]

theorem isGt_sg22 : IsGt sg22 := by
  refine ⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, -1⟩, by ext <;> simp, card_supp_le_two 1 3 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩] : Fin 4 → GaussRat) ![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩] = ⟨8, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, -1⟩ - 1 : GaussRat) / ⟨8, 0⟩ = ⟨-1/8, -1/8⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [sg22] <;> norm_num

def sg23 : Mat 4 :=
  !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩]

theorem isGt_sg23 : IsGt sg23 := by
  refine ⟨![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩], ⟨0, 1⟩, by ext <;> simp, card_supp_le_two 1 3 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩] : Fin 4 → GaussRat) ![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩] = ⟨4, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, 1⟩ - 1 : GaussRat) / ⟨4, 0⟩ = ⟨-1/4, 1/4⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [sg23] <;> norm_num

def sg24 : Mat 4 :=
  !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩]

theorem isGt_sg24 : IsGt sg24 := by
  refine ⟨![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩], ⟨0, -1⟩, by ext <;> simp, card_supp_le_two 1 3 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩] : Fin 4 → GaussRat) ![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩] = ⟨4, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, -1⟩ - 1 : GaussRat) / ⟨4, 0⟩ = ⟨-1/4, -1/4⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [sg24] <;> norm_num

theorem goodY0 : GoodY
    (!![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]) := by
  refine ⟨[], by simp, by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩])ᴴ =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have hM : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, 3/2⟩]) * eB =
      !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY1 : GoodY
    (!![⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]) := by
  refine ⟨[sg1], by simp [isGt_sg1], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩])ᴴ =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-1, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨-3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-1, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨-3/2, 3/2⟩]) * sg1 =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg1] <;> norm_num
  rw [h1]
  have hM : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, 3/2⟩]) * eB =
      !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨1, 1⟩, ⟨-1, 0⟩, ⟨0, 1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY2 : GoodY
    (!![⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]) := by
  refine ⟨[sg2, sg0], by simp [isGt_sg2, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩])ᴴ =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, 3/2⟩]) * sg2 =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-1, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg2] <;> norm_num
  rw [h1]
  have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-1, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, 3/2⟩]) * sg0 =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h2]
  have hM : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, 3/2⟩]) * eB =
      !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, -1⟩, ⟨-1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 2⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨-1, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY3 : GoodY
    (!![⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]) := by
  refine ⟨[sg6], by simp [isGt_sg6], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩])ᴴ =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨-1/2, -1/2⟩, ⟨-1, 0⟩, ⟨1/2, 1/2⟩, ⟨2, 0⟩;
      ⟨-1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨-1/2, -1/2⟩, ⟨-1, 0⟩, ⟨1/2, 1/2⟩, ⟨2, 0⟩;
      ⟨-1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-3/2, 3/2⟩]) * sg6 =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg6] <;> norm_num
  rw [h1]
  have hM : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-3/2, 3/2⟩]) * eB =
      !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY4 : GoodY
    (!![⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]) := by
  refine ⟨[sg6, sg2], by simp [isGt_sg6, isGt_sg2], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩])ᴴ =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨-1/2, 1/2⟩, ⟨-1, 0⟩, ⟨1/2, -1/2⟩, ⟨2, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨-1/2, 1/2⟩, ⟨-1, 0⟩, ⟨1/2, -1/2⟩, ⟨2, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-3/2, 3/2⟩]) * sg6 =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg6] <;> norm_num
  rw [h1]
  have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-3/2, 3/2⟩]) * sg2 =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg2] <;> norm_num
  rw [h2]
  have hM : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-3/2, 3/2⟩]) * eB =
      !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, -1⟩, ⟨1, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩;
      ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨0, 2⟩, ⟨-1, 1⟩, ⟨1, -1⟩, ⟨-1, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY5 : GoodY
    (!![⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩]) := by
  refine ⟨[sg8], by simp [isGt_sg8], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩])ᴴ =
      !![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨1, 1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩;
      ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1/2, -1/2⟩;
      ⟨-1, 0⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨2, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨1, 1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩;
      ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1/2, -1/2⟩;
      ⟨-1, 0⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨2, 0⟩]) * sg8 =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, -2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg8] <;> norm_num
  rw [h1]
  have hM : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, -2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨3/2, 3/2⟩]) * eB =
      !![⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨2, -1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY6 : GoodY
    (!![⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩]) := by
  refine ⟨[sg8, sg2], by simp [isGt_sg8, isGt_sg2], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩])ᴴ =
      !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨1, -1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-1, 1⟩;
      ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1/2, 1/2⟩;
      ⟨1/2, 3/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨1, -1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-1, 1⟩;
      ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1/2, 1/2⟩;
      ⟨1/2, 3/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -3/2⟩]) * sg8 =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨3/2, -3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg8] <;> norm_num
  rw [h1]
  have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨3/2, -3/2⟩]) * sg2 =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨3/2, -3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg2] <;> norm_num
  rw [h2]
  have hM : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨3/2, -3/2⟩]) * eB =
      !![⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-2, 2⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, -2⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY7 : GoodY
    (!![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]) := by
  refine ⟨[sg7, sg2], by simp [isGt_sg7, isGt_sg2], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩])ᴴ =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-3/2, 3/2⟩]) * sg7 =
      !![⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, -3/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-3/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg7] <;> norm_num
  rw [h1]
  have h2 : (!![⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, -3/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-3/2, 1/2⟩]) * sg2 =
      !![⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨3/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-3/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg2] <;> norm_num
  rw [h2]
  have hM : (!![⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨3/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-3/2, 1/2⟩]) * eB =
      !![⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, 1⟩, ⟨0, -2⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 1⟩, ⟨0, -1⟩;
      ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, -1⟩, ⟨1, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY8 : GoodY
    (!![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩]) := by
  refine ⟨[sg5, sg2], by simp [isGt_sg5, isGt_sg2], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩])ᴴ =
      !![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -3/2⟩, ⟨-1, 0⟩, ⟨-3/2, 1/2⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨-1, 0⟩, ⟨-1/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, 3/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -3/2⟩, ⟨-1, 0⟩, ⟨-3/2, 1/2⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨-1, 0⟩, ⟨-1/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, 3/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -3/2⟩]) * sg5 =
      !![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -3/2⟩, ⟨-1/2, -1/2⟩, ⟨-3/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 3/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, -3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg5] <;> norm_num
  rw [h1]
  have h2 : (!![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -3/2⟩, ⟨-1/2, -1/2⟩, ⟨-3/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 3/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, -3/2⟩]) * sg2 =
      !![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -3/2⟩, ⟨-1/2, -1/2⟩, ⟨-3/2, 1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, 3/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, -3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg2] <;> norm_num
  rw [h2]
  have hM : (!![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -3/2⟩, ⟨-1/2, -1/2⟩, ⟨-3/2, 1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, 3/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, -3/2⟩]) * eB =
      !![⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨-1, 0⟩, ⟨0, 2⟩, ⟨1, -1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩, ⟨-1, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY9 : GoodY
    (!![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩]) := by
  refine ⟨[sg1, sg0], by simp [isGt_sg1, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩])ᴴ =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1/2, -3/2⟩, ⟨-3/2, 1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 3/2⟩, ⟨1/2, -3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1/2, -3/2⟩, ⟨-3/2, 1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 3/2⟩, ⟨1/2, -3/2⟩]) * sg1 =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -3/2⟩, ⟨-3/2, 1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨1/2, 3/2⟩, ⟨1/2, -3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg1] <;> norm_num
  rw [h1]
  have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -3/2⟩, ⟨-3/2, 1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨1/2, 3/2⟩, ⟨1/2, -3/2⟩]) * sg0 =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -3/2⟩, ⟨-3/2, 1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, 3/2⟩, ⟨1/2, -3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h2]
  have hM : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -3/2⟩, ⟨-3/2, 1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, 3/2⟩, ⟨1/2, -3/2⟩]) * eB =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY10 : GoodY
    (!![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]) := by
  refine ⟨[sg2], by simp [isGt_sg2], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩])ᴴ =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, 3/2⟩]) * sg2 =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg2] <;> norm_num
  rw [h1]
  have hM : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, 3/2⟩]) * eB =
      !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY11 : GoodY
    (!![⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩]) := by
  refine ⟨[sg19, sg6, sg0], by simp [isGt_sg19, isGt_sg6, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩])ᴴ =
      !![⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨1, 1/2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨1, 1/2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, 3/2⟩]) * sg19 =
      !![⟨0, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, -1/2⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨-1, 0⟩, ⟨3/2, 3/2⟩;
      ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨-1, 0⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨-1, 0⟩, ⟨1/2, -1/2⟩, ⟨-2, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg19] <;> norm_num
  rw [h1]
  have h2 : (!![⟨0, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, -1/2⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨-1, 0⟩, ⟨3/2, 3/2⟩;
      ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨-1, 0⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨-1, 0⟩, ⟨1/2, -1/2⟩, ⟨-2, 0⟩]) * sg6 =
      !![⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨3/2, 3/2⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg6] <;> norm_num
  rw [h2]
  have h3 : (!![⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨3/2, 3/2⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩]) * sg0 =
      !![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨3/2, 3/2⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h3]
  have hM : (!![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨3/2, 3/2⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩]) * eB =
      !![⟨1, 1⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩, ⟨0, -1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩, ⟨0, -1⟩;
      ⟨-1, 1⟩, ⟨2, 0⟩, ⟨-1, 0⟩, ⟨1, 1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY12 : GoodY
    (!![⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨3/4, 1/4⟩]) := by
  refine ⟨[sg21, sg6, sg0], by simp [isGt_sg21, isGt_sg6, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨3/4, 1/4⟩])ᴴ =
      !![⟨0, 1/2⟩, ⟨0, 1/2⟩, ⟨0, 1/2⟩, ⟨1, 1/2⟩;
      ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, -1⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1, -1/2⟩, ⟨-1, -1/2⟩, ⟨-1, -1/2⟩, ⟨0, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨0, 1/2⟩, ⟨0, 1/2⟩, ⟨0, 1/2⟩, ⟨1, 1/2⟩;
      ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, -1⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1, -1/2⟩, ⟨-1, -1/2⟩, ⟨-1, -1/2⟩, ⟨0, 3/2⟩]) * sg21 =
      !![⟨0, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 1/2⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨-3/2, 1/2⟩, ⟨0, 1⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1, -1/2⟩, ⟨1/2, -3/2⟩, ⟨-1, -1/2⟩, ⟨-1, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg21] <;> norm_num
  rw [h1]
  have h2 : (!![⟨0, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 1/2⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨-3/2, 1/2⟩, ⟨0, 1⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1, -1/2⟩, ⟨1/2, -3/2⟩, ⟨-1, -1/2⟩, ⟨-1, 0⟩]) * sg6 =
      !![⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1/2, 3/2⟩, ⟨-3/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, -3/2⟩, ⟨1/2, -3/2⟩, ⟨0, 0⟩, ⟨-1, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg6] <;> norm_num
  rw [h2]
  have h3 : (!![⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1/2, 3/2⟩, ⟨-3/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, -3/2⟩, ⟨1/2, -3/2⟩, ⟨0, 0⟩, ⟨-1, 0⟩]) * sg0 =
      !![⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1/2, -1/2⟩, ⟨-3/2, -3/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h3]
  have hM : (!![⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1/2, -1/2⟩, ⟨-3/2, -3/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩]) * eB =
      !![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨-2, 0⟩, ⟨1, 1⟩, ⟨-1, -1⟩, ⟨0, -1⟩;
      ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨1, -1⟩, ⟨-1, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY13 : GoodY
    (!![⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩]) := by
  refine ⟨[sg22, sg6, sg0], by simp [isGt_sg22, isGt_sg6, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩])ᴴ =
      !![⟨1/2, 0⟩, ⟨0, -1/2⟩, ⟨1/2, 0⟩, ⟨1, 1/2⟩;
      ⟨1/2, 0⟩, ⟨-1, -1/2⟩, ⟨-1/2, 0⟩, ⟨2, -1/2⟩;
      ⟨1/2, 0⟩, ⟨0, -1/2⟩, ⟨-1/2, 0⟩, ⟨1, -1/2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨1/2, 0⟩, ⟨0, -1/2⟩, ⟨1/2, 0⟩, ⟨1, 1/2⟩;
      ⟨1/2, 0⟩, ⟨-1, -1/2⟩, ⟨-1/2, 0⟩, ⟨2, -1/2⟩;
      ⟨1/2, 0⟩, ⟨0, -1/2⟩, ⟨-1/2, 0⟩, ⟨1, -1/2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 2⟩]) * sg22 =
      !![⟨1/2, 0⟩, ⟨1/2, -1/2⟩, ⟨1/2, 0⟩, ⟨1, 0⟩;
      ⟨1/2, 0⟩, ⟨0, -1⟩, ⟨-1/2, 0⟩, ⟨3/2, -3/2⟩;
      ⟨1/2, 0⟩, ⟨0, -1⟩, ⟨-1/2, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg22] <;> norm_num
  rw [h1]
  have h2 : (!![⟨1/2, 0⟩, ⟨1/2, -1/2⟩, ⟨1/2, 0⟩, ⟨1, 0⟩;
      ⟨1/2, 0⟩, ⟨0, -1⟩, ⟨-1/2, 0⟩, ⟨3/2, -3/2⟩;
      ⟨1/2, 0⟩, ⟨0, -1⟩, ⟨-1/2, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩]) * sg6 =
      !![⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1/2, -1/2⟩, ⟨3/2, -3/2⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg6] <;> norm_num
  rw [h2]
  have h3 : (!![⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1/2, -1/2⟩, ⟨3/2, -3/2⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩]) * sg0 =
      !![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨3/2, -3/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h3]
  have hM : (!![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨3/2, -3/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩]) * eB =
      !![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, -2⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨1, 2⟩, ⟨-1, -1⟩, ⟨0, 1⟩, ⟨-1, -1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY14 : GoodY
    (!![⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩]) := by
  refine ⟨[sg17, sg5, sg0], by simp [isGt_sg17, isGt_sg5, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩])ᴴ =
      !![⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨0, -1/2⟩, ⟨1, 1/2⟩;
      ⟨1/2, 0⟩, ⟨-1/2, 0⟩, ⟨-1, -1/2⟩, ⟨2, -1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨0, -1/2⟩, ⟨1, 1/2⟩;
      ⟨1/2, 0⟩, ⟨-1/2, 0⟩, ⟨-1, -1/2⟩, ⟨2, -1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 2⟩]) * sg17 =
      !![⟨1/2, 0⟩, ⟨-1/2, 1/2⟩, ⟨0, -1/2⟩, ⟨0, 1⟩;
      ⟨1/2, 0⟩, ⟨-1, 1⟩, ⟨-1, -1/2⟩, ⟨3/2, 1/2⟩;
      ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨-1, 0⟩, ⟨1/2, 1/2⟩;
      ⟨0, 0⟩, ⟨-1/2, -3/2⟩, ⟨1, 0⟩, ⟨-3/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg17] <;> norm_num
  rw [h1]
  have h2 : (!![⟨1/2, 0⟩, ⟨-1/2, 1/2⟩, ⟨0, -1/2⟩, ⟨0, 1⟩;
      ⟨1/2, 0⟩, ⟨-1, 1⟩, ⟨-1, -1/2⟩, ⟨3/2, 1/2⟩;
      ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨-1, 0⟩, ⟨1/2, 1/2⟩;
      ⟨0, 0⟩, ⟨-1/2, -3/2⟩, ⟨1, 0⟩, ⟨-3/2, 1/2⟩]) * sg5 =
      !![⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨-1, 1⟩, ⟨-1/2, -1/2⟩, ⟨3/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, -3/2⟩, ⟨1/2, 1/2⟩, ⟨-3/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg5] <;> norm_num
  rw [h2]
  have h3 : (!![⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨-1, 1⟩, ⟨-1/2, -1/2⟩, ⟨3/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, -3/2⟩, ⟨1/2, 1/2⟩, ⟨-3/2, 1/2⟩]) * sg0 =
      !![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨1/2, -1/2⟩, ⟨-3/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨3/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -3/2⟩, ⟨1/2, 1/2⟩, ⟨-3/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h3]
  have hM : (!![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨1/2, -1/2⟩, ⟨-3/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨3/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -3/2⟩, ⟨1/2, 1/2⟩, ⟨-3/2, 1/2⟩]) * eB =
      !![⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨2, -1⟩, ⟨-1, 1⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, -2⟩, ⟨0, 1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY15 : GoodY
    (!![⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]) := by
  refine ⟨[sg0], by simp [isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩])ᴴ =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, 3/2⟩]) * sg0 =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h1]
  have hM : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, 3/2⟩]) * eB =
      !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY16 : GoodY
    (!![⟨1/4, -1/4⟩, ⟨3/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨3/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩]) := by
  refine ⟨[sg1, sg18, sg5, sg0], by simp [isGt_sg1, isGt_sg18, isGt_sg5, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1/4, -1/4⟩, ⟨3/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨3/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩])ᴴ =
      !![⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨1/2, 0⟩, ⟨1, 1/2⟩;
      ⟨0, -1/2⟩, ⟨1/2, 1⟩, ⟨-1/2, 0⟩, ⟨2, -1/2⟩;
      ⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨-1/2, 0⟩, ⟨1, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨1/2, 0⟩, ⟨1, 1/2⟩;
      ⟨0, -1/2⟩, ⟨1/2, 1⟩, ⟨-1/2, 0⟩, ⟨2, -1/2⟩;
      ⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨-1/2, 0⟩, ⟨1, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1, 2⟩]) * sg1 =
      !![⟨0, 1/2⟩, ⟨-1/2, 0⟩, ⟨1/2, 0⟩, ⟨1, 1/2⟩;
      ⟨0, 1/2⟩, ⟨-1/2, 1⟩, ⟨-1/2, 0⟩, ⟨2, -1/2⟩;
      ⟨0, 1/2⟩, ⟨-1/2, 0⟩, ⟨-1/2, 0⟩, ⟨1, -1/2⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg1] <;> norm_num
  rw [h1]
  have h2 : (!![⟨0, 1/2⟩, ⟨-1/2, 0⟩, ⟨1/2, 0⟩, ⟨1, 1/2⟩;
      ⟨0, 1/2⟩, ⟨-1/2, 1⟩, ⟨-1/2, 0⟩, ⟨2, -1/2⟩;
      ⟨0, 1/2⟩, ⟨-1/2, 0⟩, ⟨-1/2, 0⟩, ⟨1, -1/2⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 2⟩]) * sg18 =
      !![⟨0, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 0⟩, ⟨1, 0⟩;
      ⟨0, 1/2⟩, ⟨-1, 0⟩, ⟨-1/2, 0⟩, ⟨3/2, -3/2⟩;
      ⟨0, 1/2⟩, ⟨-1, 0⟩, ⟨-1/2, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg18] <;> norm_num
  rw [h2]
  have h3 : (!![⟨0, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 0⟩, ⟨1, 0⟩;
      ⟨0, 1/2⟩, ⟨-1, 0⟩, ⟨-1/2, 0⟩, ⟨3/2, -3/2⟩;
      ⟨0, 1/2⟩, ⟨-1, 0⟩, ⟨-1/2, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 2⟩]) * sg5 =
      !![⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1/2, -1/2⟩, ⟨3/2, -3/2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg5] <;> norm_num
  rw [h3]
  have h4 : (!![⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1/2, -1/2⟩, ⟨3/2, -3/2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 2⟩]) * sg0 =
      !![⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨3/2, -3/2⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h4]
  have hM : (!![⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨3/2, -3/2⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩]) * eB =
      !![⟨0, -1⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨-1, -2⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨-1, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨2, 1⟩, ⟨-1, 1⟩, ⟨1, 0⟩, ⟨-1, 1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY17 : GoodY
    (!![⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩]) := by
  refine ⟨[sg5], by simp [isGt_sg5], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩])ᴴ =
      !![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, -3/2⟩, ⟨1/2, 1/2⟩, ⟨-3/2, 1/2⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩;
      ⟨1, 0⟩, ⟨1/2, 3/2⟩, ⟨0, 0⟩, ⟨1/2, -3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, -3/2⟩, ⟨1/2, 1/2⟩, ⟨-3/2, 1/2⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩;
      ⟨1, 0⟩, ⟨1/2, 3/2⟩, ⟨0, 0⟩, ⟨1/2, -3/2⟩]) * sg5 =
      !![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, -3/2⟩, ⟨1/2, 1/2⟩, ⟨-3/2, 1/2⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 3/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg5] <;> norm_num
  rw [h1]
  have hM : (!![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, -3/2⟩, ⟨1/2, 1/2⟩, ⟨-3/2, 1/2⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 3/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -3/2⟩]) * eB =
      !![⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, -2⟩, ⟨0, -1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨0, 1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY18 : GoodY
    (!![⟨1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, -1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨3/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩]) := by
  refine ⟨[sg18, sg5, sg1, sg0], by simp [isGt_sg18, isGt_sg5, isGt_sg1, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, -1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨3/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩])ᴴ =
      !![⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨1, 1/2⟩;
      ⟨0, -1/2⟩, ⟨-1/2, 0⟩, ⟨1/2, 1⟩, ⟨2, -1/2⟩;
      ⟨-1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨1, 0⟩;
      ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩, ⟨-1, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨1, 1/2⟩;
      ⟨0, -1/2⟩, ⟨-1/2, 0⟩, ⟨1/2, 1⟩, ⟨2, -1/2⟩;
      ⟨-1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨1, 0⟩;
      ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩, ⟨-1, 2⟩]) * sg18 =
      !![⟨1/2, 0⟩, ⟨0, -1⟩, ⟨0, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨0, -1/2⟩, ⟨-3/2, -1/2⟩, ⟨1/2, 1⟩, ⟨1, -1⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨3/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg18] <;> norm_num
  rw [h1]
  have h2 : (!![⟨1/2, 0⟩, ⟨0, -1⟩, ⟨0, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨0, -1/2⟩, ⟨-3/2, -1/2⟩, ⟨1/2, 1⟩, ⟨1, -1⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨3/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 3/2⟩]) * sg5 =
      !![⟨0, 0⟩, ⟨0, -1⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1/2, -1/2⟩, ⟨-3/2, -1/2⟩, ⟨0, 1⟩, ⟨1, -1⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨3/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg5] <;> norm_num
  rw [h2]
  have h3 : (!![⟨0, 0⟩, ⟨0, -1⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1/2, -1/2⟩, ⟨-3/2, -1/2⟩, ⟨0, 1⟩, ⟨1, -1⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨3/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 3/2⟩]) * sg1 =
      !![⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1/2, -3/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 1⟩, ⟨1, -1⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨1, 1⟩, ⟨1, 0⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg1] <;> norm_num
  rw [h3]
  have h4 : (!![⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1/2, -3/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 1⟩, ⟨1, -1⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨1, 1⟩, ⟨1, 0⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 3/2⟩]) * sg0 =
      !![⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨1, -1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, -1⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1/2, 3/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h4]
  have hM : (!![⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨1, -1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, -1⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1/2, 3/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 3/2⟩]) * eB =
      !![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨1, -2⟩, ⟨0, -1⟩, ⟨1, -1⟩, ⟨2, 0⟩;
      ⟨1, -1⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨1, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨-2, 1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY19 : GoodY
    (!![⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩]) := by
  refine ⟨[sg7], by simp [isGt_sg7], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩])ᴴ =
      !![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨1, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-1, 0⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨2, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨1, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-1, 0⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨2, 0⟩]) * sg7 =
      !![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨1, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-3/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨3/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg7] <;> norm_num
  rw [h1]
  have hM : (!![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨1, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-3/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨3/2, 1/2⟩]) * eB =
      !![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-1, 0⟩, ⟨2, 1⟩, ⟨-1, 1⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨-2, 1⟩, ⟨0, -1⟩, ⟨-2, -1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY20 : GoodY
    (!![⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, -1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨3/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩]) := by
  refine ⟨[sg9, sg7, sg1, sg0], by simp [isGt_sg9, isGt_sg7, isGt_sg1, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, -1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨3/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩])ᴴ =
      !![⟨1/2, 1⟩, ⟨0, -1/2⟩, ⟨1/2, 0⟩, ⟨0, -1/2⟩;
      ⟨3/2, 1⟩, ⟨-1, -1/2⟩, ⟨-1/2, 0⟩, ⟨-1, -1/2⟩;
      ⟨1, 1/2⟩, ⟨0, -1/2⟩, ⟨-1/2, 0⟩, ⟨-1/2, 0⟩;
      ⟨-3/2, 1/2⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3/2, -1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨1/2, 1⟩, ⟨0, -1/2⟩, ⟨1/2, 0⟩, ⟨0, -1/2⟩;
      ⟨3/2, 1⟩, ⟨-1, -1/2⟩, ⟨-1/2, 0⟩, ⟨-1, -1/2⟩;
      ⟨1, 1/2⟩, ⟨0, -1/2⟩, ⟨-1/2, 0⟩, ⟨-1/2, 0⟩;
      ⟨-3/2, 1/2⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3/2, -1/2⟩]) * sg9 =
      !![⟨1/2, 1⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨0, -1/2⟩;
      ⟨3/2, 1⟩, ⟨0, -1⟩, ⟨1/2, -1/2⟩, ⟨-1, -1/2⟩;
      ⟨1, 1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 0⟩;
      ⟨-3/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨3/2, -1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg9] <;> norm_num
  rw [h1]
  have h2 : (!![⟨1/2, 1⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨0, -1/2⟩;
      ⟨3/2, 1⟩, ⟨0, -1⟩, ⟨1/2, -1/2⟩, ⟨-1, -1/2⟩;
      ⟨1, 1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 0⟩;
      ⟨-3/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨3/2, -1/2⟩]) * sg7 =
      !![⟨0, 1⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨1, 1⟩, ⟨0, -1⟩, ⟨1/2, -1/2⟩, ⟨-3/2, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨-3/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨3/2, -1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg7] <;> norm_num
  rw [h2]
  have h3 : (!![⟨0, 1⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨1, 1⟩, ⟨0, -1⟩, ⟨1/2, -1/2⟩, ⟨-3/2, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨-3/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨3/2, -1/2⟩]) * sg1 =
      !![⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -3/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨-1, 0⟩, ⟨1, 1⟩, ⟨-1/2, 1/2⟩, ⟨3/2, -1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg1] <;> norm_num
  rw [h3]
  have h4 : (!![⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -3/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨-1, 0⟩, ⟨1, 1⟩, ⟨-1/2, 1/2⟩, ⟨3/2, -1/2⟩]) * sg0 =
      !![⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨1/2, 3/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, -1/2⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨-3/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨3/2, -1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h4]
  have hM : (!![⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨1/2, 3/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, -1/2⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨-3/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨3/2, -1/2⟩]) * eB =
      !![⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨-1, 2⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-2, -1⟩, ⟨1, 0⟩, ⟨-1, -2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY21 : GoodY
    (!![⟨1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, -1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨3/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨-1/4, 1/4⟩]) := by
  refine ⟨[sg10, sg7, sg1, sg0], by simp [isGt_sg10, isGt_sg7, isGt_sg1, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, -1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨3/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨-1/4, 1/4⟩])ᴴ =
      !![⟨1/2, 1⟩, ⟨1/2, 0⟩, ⟨0, -1/2⟩, ⟨0, -1/2⟩;
      ⟨3/2, 1⟩, ⟨-1/2, 0⟩, ⟨-1, -1/2⟩, ⟨-1, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1/2, -1/2⟩;
      ⟨-3/2, 1/2⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3/2, -1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨1/2, 1⟩, ⟨1/2, 0⟩, ⟨0, -1/2⟩, ⟨0, -1/2⟩;
      ⟨3/2, 1⟩, ⟨-1/2, 0⟩, ⟨-1, -1/2⟩, ⟨-1, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1/2, -1/2⟩;
      ⟨-3/2, 1/2⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3/2, -1/2⟩]) * sg10 =
      !![⟨1/2, 1⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩, ⟨0, -1/2⟩;
      ⟨3/2, 1⟩, ⟨0, 1⟩, ⟨-1/2, 1/2⟩, ⟨-1, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-3/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨3/2, -1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg10] <;> norm_num
  rw [h1]
  have h2 : (!![⟨1/2, 1⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩, ⟨0, -1/2⟩;
      ⟨3/2, 1⟩, ⟨0, 1⟩, ⟨-1/2, 1/2⟩, ⟨-1, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-3/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨3/2, -1/2⟩]) * sg7 =
      !![⟨0, 1⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨1, 1⟩, ⟨0, 1⟩, ⟨-1/2, 1/2⟩, ⟨-3/2, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-3/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨3/2, -1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg7] <;> norm_num
  rw [h2]
  have h3 : (!![⟨0, 1⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨1, 1⟩, ⟨0, 1⟩, ⟨-1/2, 1/2⟩, ⟨-3/2, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-3/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨3/2, -1/2⟩]) * sg1 =
      !![⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-1/2, 3/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-3/2, -1/2⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-1, -1⟩, ⟨1, 0⟩, ⟨1/2, -1/2⟩, ⟨3/2, -1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg1] <;> norm_num
  rw [h3]
  have h4 : (!![⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-1/2, 3/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-3/2, -1/2⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-1, -1⟩, ⟨1, 0⟩, ⟨1/2, -1/2⟩, ⟨3/2, -1/2⟩]) * sg0 =
      !![⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, -3/2⟩, ⟨-1/2, 1/2⟩, ⟨-3/2, -1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-1/2, -1/2⟩, ⟨3/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨3/2, -1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h4]
  have hM : (!![⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, -3/2⟩, ⟨-1/2, 1/2⟩, ⟨-3/2, -1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-1/2, -1/2⟩, ⟨3/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨3/2, -1/2⟩]) * eB =
      !![⟨-1, 0⟩, ⟨-1, 1⟩, ⟨1, 0⟩, ⟨-1, 0⟩;
      ⟨-2, 1⟩, ⟨0, 2⟩, ⟨0, -2⟩, ⟨-1, 0⟩;
      ⟨-1, 1⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨1, -2⟩, ⟨-2, -1⟩, ⟨1, 1⟩, ⟨0, -1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY22 : GoodY
    (!![⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-3/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩]) := by
  refine ⟨[sg22, sg6, sg1, sg0], by simp [isGt_sg22, isGt_sg6, isGt_sg1, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-3/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩])ᴴ =
      !![⟨0, -1/2⟩, ⟨-1/2, -1⟩, ⟨0, -1/2⟩, ⟨1/2, 0⟩;
      ⟨0, 0⟩, ⟨-3/2, -1/2⟩, ⟨-1, 0⟩, ⟨3/2, -1/2⟩;
      ⟨0, 0⟩, ⟨-1/2, -1/2⟩, ⟨-1, 0⟩, ⟨1/2, -1/2⟩;
      ⟨1/2, -1/2⟩, ⟨3/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨0, -1/2⟩, ⟨-1/2, -1⟩, ⟨0, -1/2⟩, ⟨1/2, 0⟩;
      ⟨0, 0⟩, ⟨-3/2, -1/2⟩, ⟨-1, 0⟩, ⟨3/2, -1/2⟩;
      ⟨0, 0⟩, ⟨-1/2, -1/2⟩, ⟨-1, 0⟩, ⟨1/2, -1/2⟩;
      ⟨1/2, -1/2⟩, ⟨3/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 3/2⟩]) * sg22 =
      !![⟨0, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, -1/2⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨-1/2, -1/2⟩, ⟨-1, 0⟩, ⟨3/2, -3/2⟩;
      ⟨0, 0⟩, ⟨-1/2, -1/2⟩, ⟨-1, 0⟩, ⟨1/2, -1/2⟩;
      ⟨1/2, -1/2⟩, ⟨1, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg22] <;> norm_num
  rw [h1]
  have h2 : (!![⟨0, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, -1/2⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨-1/2, -1/2⟩, ⟨-1, 0⟩, ⟨3/2, -3/2⟩;
      ⟨0, 0⟩, ⟨-1/2, -1/2⟩, ⟨-1, 0⟩, ⟨1/2, -1/2⟩;
      ⟨1/2, -1/2⟩, ⟨1, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 2⟩]) * sg6 =
      !![⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨3/2, -3/2⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg6] <;> norm_num
  rw [h2]
  have h3 : (!![⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨3/2, -3/2⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩]) * sg1 =
      !![⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩, ⟨3/2, -3/2⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg1] <;> norm_num
  rw [h3]
  have h4 : (!![⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩, ⟨3/2, -3/2⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩]) * sg0 =
      !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨3/2, -3/2⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩;
      ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h4]
  have hM : (!![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨3/2, -3/2⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩;
      ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩]) * eB =
      !![⟨1, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, -2⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨1, 0⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨1, 0⟩;
      ⟨1, 2⟩, ⟨1, 1⟩, ⟨-1, 0⟩, ⟨-1, 1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY23 : GoodY
    (!![⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨-3/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨-3/4, 1/4⟩, ⟨1/4, 1/4⟩]) := by
  refine ⟨[sg4, sg17, sg5, sg0], by simp [isGt_sg4, isGt_sg17, isGt_sg5, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨-3/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨-3/4, 1/4⟩, ⟨1/4, 1/4⟩])ᴴ =
      !![⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨-1/2, -1⟩, ⟨1/2, 0⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-3/2, -1/2⟩, ⟨3/2, -1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨3/2, -1/2⟩, ⟨-1/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨-1/2, -1⟩, ⟨1/2, 0⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-3/2, -1/2⟩, ⟨3/2, -1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨3/2, -1/2⟩, ⟨-1/2, 3/2⟩]) * sg4 =
      !![⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨-1/2, -1⟩, ⟨1/2, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨-3/2, -1/2⟩, ⟨3/2, -1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨3/2, -1/2⟩, ⟨-1/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg4] <;> norm_num
  rw [h1]
  have h2 : (!![⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨-1/2, -1⟩, ⟨1/2, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨-3/2, -1/2⟩, ⟨3/2, -1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨3/2, -1/2⟩, ⟨-1/2, 3/2⟩]) * sg17 =
      !![⟨0, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, -1⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-3/2, -1/2⟩, ⟨3/2, 1/2⟩;
      ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨-1, 0⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨0, -1⟩, ⟨3/2, -1/2⟩, ⟨-1, 1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg17] <;> norm_num
  rw [h2]
  have h3 : (!![⟨0, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, -1⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-3/2, -1/2⟩, ⟨3/2, 1/2⟩;
      ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨-1, 0⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨0, -1⟩, ⟨3/2, -1/2⟩, ⟨-1, 1⟩]) * sg5 =
      !![⟨1, 0⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -3/2⟩, ⟨3/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, 1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg5] <;> norm_num
  rw [h3]
  have h4 : (!![⟨1, 0⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -3/2⟩, ⟨3/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, 1⟩]) * sg0 =
      !![⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -3/2⟩, ⟨3/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, 1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h4]
  have hM : (!![⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -3/2⟩, ⟨3/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, 1⟩]) * eB =
      !![⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨1, -1⟩, ⟨0, 2⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨0, 2⟩, ⟨-1, -2⟩, ⟨-1, 1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY24 : GoodY
    (!![⟨1/4, 1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩]) := by
  refine ⟨[sg0, sg17, sg5, sg0], by simp [isGt_sg0, isGt_sg17, isGt_sg5, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1/4, 1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩])ᴴ =
      !![⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨1, 1/2⟩;
      ⟨1/2, 0⟩, ⟨-1/2, 0⟩, ⟨-1, -1/2⟩, ⟨2, -1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨1, 1/2⟩;
      ⟨1/2, 0⟩, ⟨-1/2, 0⟩, ⟨-1, -1/2⟩, ⟨2, -1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 2⟩]) * sg0 =
      !![⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨0, -1/2⟩, ⟨1, 1/2⟩;
      ⟨1/2, 0⟩, ⟨-1/2, 0⟩, ⟨-1, -1/2⟩, ⟨2, -1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h1]
  have h2 : (!![⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨0, -1/2⟩, ⟨1, 1/2⟩;
      ⟨1/2, 0⟩, ⟨-1/2, 0⟩, ⟨-1, -1/2⟩, ⟨2, -1/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 2⟩]) * sg17 =
      !![⟨1/2, 0⟩, ⟨-1/2, 1/2⟩, ⟨0, -1/2⟩, ⟨0, 1⟩;
      ⟨1/2, 0⟩, ⟨-1, 1⟩, ⟨-1, -1/2⟩, ⟨3/2, 1/2⟩;
      ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨-1, 0⟩, ⟨1/2, 1/2⟩;
      ⟨0, 0⟩, ⟨-1/2, -3/2⟩, ⟨1, 0⟩, ⟨-3/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg17] <;> norm_num
  rw [h2]
  have h3 : (!![⟨1/2, 0⟩, ⟨-1/2, 1/2⟩, ⟨0, -1/2⟩, ⟨0, 1⟩;
      ⟨1/2, 0⟩, ⟨-1, 1⟩, ⟨-1, -1/2⟩, ⟨3/2, 1/2⟩;
      ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨-1, 0⟩, ⟨1/2, 1/2⟩;
      ⟨0, 0⟩, ⟨-1/2, -3/2⟩, ⟨1, 0⟩, ⟨-3/2, 1/2⟩]) * sg5 =
      !![⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨-1, 1⟩, ⟨-1/2, -1/2⟩, ⟨3/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, -3/2⟩, ⟨1/2, 1/2⟩, ⟨-3/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg5] <;> norm_num
  rw [h3]
  have h4 : (!![⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨-1, 1⟩, ⟨-1/2, -1/2⟩, ⟨3/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, -3/2⟩, ⟨1/2, 1/2⟩, ⟨-3/2, 1/2⟩]) * sg0 =
      !![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨1/2, -1/2⟩, ⟨-3/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨3/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -3/2⟩, ⟨1/2, 1/2⟩, ⟨-3/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h4]
  have hM : (!![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨1/2, -1/2⟩, ⟨-3/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨3/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -3/2⟩, ⟨1/2, 1/2⟩, ⟨-3/2, 1/2⟩]) * eB =
      !![⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨2, -1⟩, ⟨-1, 1⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, -2⟩, ⟨0, 1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY25 : GoodY
    (!![⟨1/4, 1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨3/4, 1/4⟩]) := by
  refine ⟨[sg0, sg23, sg5, sg0], by simp [isGt_sg0, isGt_sg23, isGt_sg5, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1/4, 1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨3/4, 1/4⟩])ᴴ =
      !![⟨0, 1/2⟩, ⟨0, 1/2⟩, ⟨0, 1/2⟩, ⟨1, 1/2⟩;
      ⟨3/2, 1⟩, ⟨1/2, 1⟩, ⟨0, 1/2⟩, ⟨1, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-3/2, 0⟩, ⟨-3/2, 0⟩, ⟨-1/2, 0⟩, ⟨-1/2, 1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨0, 1/2⟩, ⟨0, 1/2⟩, ⟨0, 1/2⟩, ⟨1, 1/2⟩;
      ⟨3/2, 1⟩, ⟨1/2, 1⟩, ⟨0, 1/2⟩, ⟨1, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-3/2, 0⟩, ⟨-3/2, 0⟩, ⟨-1/2, 0⟩, ⟨-1/2, 1⟩]) * sg0 =
      !![⟨-1/2, 0⟩, ⟨-1/2, 0⟩, ⟨0, 1/2⟩, ⟨1, 1/2⟩;
      ⟨-1/2, 1⟩, ⟨-3/2, 1⟩, ⟨0, 1/2⟩, ⟨1, -1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨0, -3/2⟩, ⟨0, -3/2⟩, ⟨-1/2, 0⟩, ⟨-1/2, 1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h1]
  have h2 : (!![⟨-1/2, 0⟩, ⟨-1/2, 0⟩, ⟨0, 1/2⟩, ⟨1, 1/2⟩;
      ⟨-1/2, 1⟩, ⟨-3/2, 1⟩, ⟨0, 1/2⟩, ⟨1, -1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨0, -3/2⟩, ⟨0, -3/2⟩, ⟨-1/2, 0⟩, ⟨-1/2, 1⟩]) * sg23 =
      !![⟨-1/2, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 1/2⟩, ⟨0, 1⟩;
      ⟨-1/2, 1⟩, ⟨-1, -1⟩, ⟨0, 1/2⟩, ⟨1/2, 3/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨0, -3/2⟩, ⟨1, 0⟩, ⟨-1/2, 0⟩, ⟨-3/2, -1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg23] <;> norm_num
  rw [h2]
  have h3 : (!![⟨-1/2, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 1/2⟩, ⟨0, 1⟩;
      ⟨-1/2, 1⟩, ⟨-1, -1⟩, ⟨0, 1/2⟩, ⟨1/2, 3/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨0, -3/2⟩, ⟨1, 0⟩, ⟨-1/2, 0⟩, ⟨-3/2, -1/2⟩]) * sg5 =
      !![⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 3/2⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1, -1⟩, ⟨1, 0⟩, ⟨1/2, 1/2⟩, ⟨-3/2, -1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg5] <;> norm_num
  rw [h3]
  have h4 : (!![⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 3/2⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1, -1⟩, ⟨1, 0⟩, ⟨1/2, 1/2⟩, ⟨-3/2, -1/2⟩]) * sg0 =
      !![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -3/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 3/2⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 3/2⟩, ⟨1/2, 1/2⟩, ⟨-3/2, -1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h4]
  have hM : (!![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -3/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 3/2⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 3/2⟩, ⟨1/2, 1/2⟩, ⟨-3/2, -1/2⟩]) * eB =
      !![⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨0, 1⟩, ⟨1, -1⟩, ⟨1, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, 1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY26 : GoodY
    (!![⟨3/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩]) := by
  refine ⟨[sg3, sg24, sg5, sg0], by simp [isGt_sg3, isGt_sg24, isGt_sg5, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨3/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩])ᴴ =
      !![⟨1/2, 0⟩, ⟨0, -1/2⟩, ⟨1/2, 0⟩, ⟨1, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨2, -1⟩;
      ⟨1/2, 0⟩, ⟨0, -1/2⟩, ⟨-1/2, 0⟩, ⟨1, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨-1, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨1/2, 0⟩, ⟨0, -1/2⟩, ⟨1/2, 0⟩, ⟨1, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨2, -1⟩;
      ⟨1/2, 0⟩, ⟨0, -1/2⟩, ⟨-1/2, 0⟩, ⟨1, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨-1, 2⟩]) * sg3 =
      !![⟨0, 1/2⟩, ⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨1, 1/2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, -1⟩;
      ⟨0, 1/2⟩, ⟨1/2, 0⟩, ⟨-1/2, 0⟩, ⟨1, -1/2⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg3] <;> norm_num
  rw [h1]
  have h2 : (!![⟨0, 1/2⟩, ⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨1, 1/2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, -1⟩;
      ⟨0, 1/2⟩, ⟨1/2, 0⟩, ⟨-1/2, 0⟩, ⟨1, -1/2⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 2⟩]) * sg24 =
      !![⟨0, 1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨0, 1/2⟩, ⟨1, 0⟩, ⟨-1/2, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg24] <;> norm_num
  rw [h2]
  have h3 : (!![⟨0, 1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨0, 1/2⟩, ⟨1, 0⟩, ⟨-1/2, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩]) * sg5 =
      !![⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg5] <;> norm_num
  rw [h3]
  have h4 : (!![⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩]) * sg0 =
      !![⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨-1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩;
      ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h4]
  have hM : (!![⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨-1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩;
      ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩]) * eB =
      !![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩;
      ⟨1, 0⟩, ⟨-2, 0⟩, ⟨1, 1⟩, ⟨-2, 0⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 1⟩, ⟨-1, 0⟩;
      ⟨0, 1⟩, ⟨1, -1⟩, ⟨-1, 0⟩, ⟨1, -1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY27 : GoodY
    (!![⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩]) := by
  refine ⟨[sg19, sg6, sg1, sg0], by simp [isGt_sg19, isGt_sg6, isGt_sg1, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩])ᴴ =
      !![⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨1, 1/2⟩;
      ⟨1/2, 0⟩, ⟨-1, -1/2⟩, ⟨-1/2, 0⟩, ⟨2, -1/2⟩;
      ⟨1/2, 0⟩, ⟨0, -1/2⟩, ⟨-1/2, 0⟩, ⟨1, -1/2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨1, 1/2⟩;
      ⟨1/2, 0⟩, ⟨-1, -1/2⟩, ⟨-1/2, 0⟩, ⟨2, -1/2⟩;
      ⟨1/2, 0⟩, ⟨0, -1/2⟩, ⟨-1/2, 0⟩, ⟨1, -1/2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 2⟩]) * sg19 =
      !![⟨0, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, -1/2⟩, ⟨0, 1⟩;
      ⟨1/2, 0⟩, ⟨1, 0⟩, ⟨-1/2, 0⟩, ⟨3/2, 3/2⟩;
      ⟨1/2, 0⟩, ⟨1, 0⟩, ⟨-1/2, 0⟩, ⟨1/2, 1/2⟩;
      ⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-2, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg19] <;> norm_num
  rw [h1]
  have h2 : (!![⟨0, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, -1/2⟩, ⟨0, 1⟩;
      ⟨1/2, 0⟩, ⟨1, 0⟩, ⟨-1/2, 0⟩, ⟨3/2, 3/2⟩;
      ⟨1/2, 0⟩, ⟨1, 0⟩, ⟨-1/2, 0⟩, ⟨1/2, 1/2⟩;
      ⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-2, 0⟩]) * sg6 =
      !![⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1/2, -1/2⟩, ⟨3/2, 3/2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-2, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg6] <;> norm_num
  rw [h2]
  have h3 : (!![⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1/2, -1/2⟩, ⟨3/2, 3/2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-2, 0⟩]) * sg1 =
      !![⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨3/2, 3/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg1] <;> norm_num
  rw [h3]
  have h4 : (!![⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨3/2, 3/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩]) * sg0 =
      !![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨3/2, 3/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨-2, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h4]
  have hM : (!![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨3/2, 3/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨-2, 0⟩]) * eB =
      !![⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩;
      ⟨-2, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨1, -1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY28 : GoodY
    (!![⟨3/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩]) := by
  refine ⟨[sg17, sg5, sg1, sg0], by simp [isGt_sg17, isGt_sg5, isGt_sg1, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨3/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩])ᴴ =
      !![⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨0, -1/2⟩, ⟨1, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨2, -1⟩;
      ⟨0, -1/2⟩, ⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨1, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨-1, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨0, -1/2⟩, ⟨1, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨2, -1⟩;
      ⟨0, -1/2⟩, ⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨1, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨-1, 2⟩]) * sg17 =
      !![⟨1/2, 0⟩, ⟨-1/2, 1/2⟩, ⟨0, -1/2⟩, ⟨0, 1⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 3/2⟩, ⟨1/2, -1/2⟩, ⟨3/2, 1/2⟩;
      ⟨0, -1/2⟩, ⟨0, 1⟩, ⟨1/2, 0⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, -3/2⟩, ⟨1/2, 1/2⟩, ⟨-3/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg17] <;> norm_num
  rw [h1]
  have h2 : (!![⟨1/2, 0⟩, ⟨-1/2, 1/2⟩, ⟨0, -1/2⟩, ⟨0, 1⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 3/2⟩, ⟨1/2, -1/2⟩, ⟨3/2, 1/2⟩;
      ⟨0, -1/2⟩, ⟨0, 1⟩, ⟨1/2, 0⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, -3/2⟩, ⟨1/2, 1/2⟩, ⟨-3/2, 1/2⟩]) * sg5 =
      !![⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 3/2⟩, ⟨1/2, 1/2⟩, ⟨3/2, 1/2⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, -3/2⟩, ⟨-1/2, 1/2⟩, ⟨-3/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg5] <;> norm_num
  rw [h2]
  have h3 : (!![⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 3/2⟩, ⟨1/2, 1/2⟩, ⟨3/2, 1/2⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, -3/2⟩, ⟨-1/2, 1/2⟩, ⟨-3/2, 1/2⟩]) * sg1 =
      !![⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1, 1⟩, ⟨-1, 0⟩, ⟨1/2, 1/2⟩, ⟨3/2, 1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨0, -1⟩, ⟨1, -1⟩, ⟨-1/2, 1/2⟩, ⟨-3/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg1] <;> norm_num
  rw [h3]
  have h4 : (!![⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1, 1⟩, ⟨-1, 0⟩, ⟨1/2, 1/2⟩, ⟨3/2, 1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨0, -1⟩, ⟨1, -1⟩, ⟨-1/2, 1/2⟩, ⟨-3/2, 1/2⟩]) * sg0 =
      !![⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, -3/2⟩, ⟨1/2, 1/2⟩, ⟨3/2, 1/2⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, 1/2⟩, ⟨3/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-3/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h4]
  have hM : (!![⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, -3/2⟩, ⟨1/2, 1/2⟩, ⟨3/2, 1/2⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, 1/2⟩, ⟨3/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-3/2, 1/2⟩]) * eB =
      !![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨0, 1⟩, ⟨-1, -2⟩, ⟨0, -1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, -1⟩;
      ⟨1, 1⟩, ⟨-1, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY29 : GoodY
    (!![⟨1/4, 1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨3/4, 1/4⟩]) := by
  refine ⟨[sg4, sg23, sg5, sg0], by simp [isGt_sg4, isGt_sg23, isGt_sg5, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1/4, 1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨3/4, 1/4⟩])ᴴ =
      !![⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨1, 1/2⟩;
      ⟨3/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 1⟩, ⟨1, -1⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1/2, 1⟩, ⟨-1/2, 1⟩, ⟨-1, -1/2⟩, ⟨0, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨1, 1/2⟩;
      ⟨3/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 1⟩, ⟨1, -1⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1/2, 1⟩, ⟨-1/2, 1⟩, ⟨-1, -1/2⟩, ⟨0, 3/2⟩]) * sg4 =
      !![⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨1, 1/2⟩;
      ⟨1, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩, ⟨1, -1⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1/2, 1⟩, ⟨-1/2, 1⟩, ⟨-1, -1/2⟩, ⟨0, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg4] <;> norm_num
  rw [h1]
  have h2 : (!![⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨1, 1/2⟩;
      ⟨1, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩, ⟨1, -1⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1/2, 1⟩, ⟨-1/2, 1⟩, ⟨-1, -1/2⟩, ⟨0, 3/2⟩]) * sg23 =
      !![⟨1/2, 0⟩, ⟨1, 0⟩, ⟨0, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩, ⟨1, -1⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1/2, 1⟩, ⟨0, 1⟩, ⟨-1, -1/2⟩, ⟨-1/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg23] <;> norm_num
  rw [h2]
  have h3 : (!![⟨1/2, 0⟩, ⟨1, 0⟩, ⟨0, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩, ⟨1, -1⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1/2, 1⟩, ⟨0, 1⟩, ⟨-1, -1/2⟩, ⟨-1/2, 3/2⟩]) * sg5 =
      !![⟨0, 0⟩, ⟨1, 0⟩, ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 1⟩, ⟨1, -1⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1/2, -3/2⟩, ⟨-1/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg5] <;> norm_num
  rw [h3]
  have h4 : (!![⟨0, 0⟩, ⟨1, 0⟩, ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 1⟩, ⟨1, -1⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1/2, -3/2⟩, ⟨-1/2, 3/2⟩]) * sg0 =
      !![⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 1⟩, ⟨1, -1⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -3/2⟩, ⟨-1/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h4]
  have hM : (!![⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 1⟩, ⟨1, -1⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -3/2⟩, ⟨-1/2, 3/2⟩]) * eB =
      !![⟨1, 1⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨-1, 1⟩, ⟨2, -1⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨-1, 1⟩, ⟨0, -1⟩, ⟨0, 2⟩, ⟨0, -1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY30 : GoodY
    (!![⟨1/4, -3/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, -3/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩]) := by
  refine ⟨[sg20, sg6, sg0], by simp [isGt_sg20, isGt_sg6, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1/4, -3/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, -3/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩])ᴴ =
      !![⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨1/2, 0⟩, ⟨1, 1/2⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, -1⟩;
      ⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨-1/2, 0⟩, ⟨1, -1/2⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨1/2, 0⟩, ⟨1, 1/2⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, -1⟩;
      ⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨-1/2, 0⟩, ⟨1, -1/2⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 2⟩]) * sg20 =
      !![⟨1/2, 0⟩, ⟨-1/2, 1/2⟩, ⟨1/2, 0⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨-1/2, 3/2⟩, ⟨0, 0⟩, ⟨1/2, -3/2⟩;
      ⟨1/2, 0⟩, ⟨0, 1⟩, ⟨-1/2, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, 1⟩, ⟨-1/2, -3/2⟩, ⟨0, 0⟩, ⟨1/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg20] <;> norm_num
  rw [h1]
  have h2 : (!![⟨1/2, 0⟩, ⟨-1/2, 1/2⟩, ⟨1/2, 0⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨-1/2, 3/2⟩, ⟨0, 0⟩, ⟨1/2, -3/2⟩;
      ⟨1/2, 0⟩, ⟨0, 1⟩, ⟨-1/2, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, 1⟩, ⟨-1/2, -3/2⟩, ⟨0, 0⟩, ⟨1/2, 3/2⟩]) * sg6 =
      !![⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 3/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -3/2⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, -3/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg6] <;> norm_num
  rw [h2]
  have h3 : (!![⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 3/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -3/2⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, -3/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 3/2⟩]) * sg0 =
      !![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨-1/2, -1/2⟩, ⟨-3/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -3/2⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -3/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h3]
  have hM : (!![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨-1/2, -1/2⟩, ⟨-3/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -3/2⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -3/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 3/2⟩]) * eB =
      !![⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨-2, 0⟩, ⟨1, -1⟩, ⟨-1, 1⟩, ⟨0, -1⟩;
      ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, -1⟩;
      ⟨1, -1⟩, ⟨0, 2⟩, ⟨0, -1⟩, ⟨0, 1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY31 : GoodY
    (!![⟨0, -1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, -1/2⟩;
      ⟨1/2, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 0⟩;
      ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨0, -1/2⟩;
      ⟨-1/2, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, 0⟩]) := by
  refine ⟨[sg21, sg6, sg1, sg0], by simp [isGt_sg21, isGt_sg6, isGt_sg1, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨0, -1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, -1/2⟩;
      ⟨1/2, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 0⟩;
      ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨0, -1/2⟩;
      ⟨-1/2, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, 0⟩])ᴴ =
      !![⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-3/2, -1/2⟩, ⟨1/2, 3/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1/2, 0⟩, ⟨-1/2, 0⟩, ⟨1/2, 1⟩, ⟨1/2, 0⟩;
      ⟨0, -1/2⟩, ⟨3/2, -1⟩, ⟨-1, -1/2⟩, ⟨-1/2, 1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-3/2, -1/2⟩, ⟨1/2, 3/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1/2, 0⟩, ⟨-1/2, 0⟩, ⟨1/2, 1⟩, ⟨1/2, 0⟩;
      ⟨0, -1/2⟩, ⟨3/2, -1⟩, ⟨-1, -1/2⟩, ⟨-1/2, 1⟩]) * sg21 =
      !![⟨-1/2, 1/2⟩, ⟨0, -1⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨-1, -1⟩, ⟨1/2, 3/2⟩, ⟨0, -1⟩;
      ⟨-1/2, 0⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1⟩, ⟨0, 0⟩;
      ⟨0, -1/2⟩, ⟨2, 0⟩, ⟨-1, -1/2⟩, ⟨1/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg21] <;> norm_num
  rw [h1]
  have h2 : (!![⟨-1/2, 1/2⟩, ⟨0, -1⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨-1, -1⟩, ⟨1/2, 3/2⟩, ⟨0, -1⟩;
      ⟨-1/2, 0⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1⟩, ⟨0, 0⟩;
      ⟨0, -1/2⟩, ⟨2, 0⟩, ⟨-1, -1/2⟩, ⟨1/2, 1/2⟩]) * sg6 =
      !![⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨0, 1⟩, ⟨0, -1⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 1⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨2, 0⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg6] <;> norm_num
  rw [h2]
  have h3 : (!![⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨0, 1⟩, ⟨0, -1⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 1⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨2, 0⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩]) * sg1 =
      !![⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨1, -1⟩, ⟨0, 1⟩, ⟨0, -1⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 1⟩, ⟨0, 0⟩;
      ⟨3/2, 1/2⟩, ⟨1/2, 3/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg1] <;> norm_num
  rw [h3]
  have h4 : (!![⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨1, -1⟩, ⟨0, 1⟩, ⟨0, -1⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 1⟩, ⟨0, 0⟩;
      ⟨3/2, 1/2⟩, ⟨1/2, 3/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩]) * sg0 =
      !![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨-3/2, 3/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h4]
  have hM : (!![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨-3/2, 3/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩]) * eB =
      !![⟨1, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩, ⟨0, 0⟩;
      ⟨1, -1⟩, ⟨-2, 0⟩, ⟨2, -1⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩;
      ⟨0, 2⟩, ⟨1, -1⟩, ⟨-1, 2⟩, ⟨-1, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY32 : GoodY
    (!![⟨1/4, -3/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -3/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩]) := by
  refine ⟨[sg23, sg5, sg0], by simp [isGt_sg23, isGt_sg5, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1/4, -3/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -3/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩])ᴴ =
      !![⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨1, 1/2⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, -1⟩;
      ⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨0, -1/2⟩, ⟨1, -1/2⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨1, 1/2⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, -1⟩;
      ⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨0, -1/2⟩, ⟨1, -1/2⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 2⟩]) * sg23 =
      !![⟨1/2, 0⟩, ⟨1, 0⟩, ⟨0, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1, 0⟩, ⟨1/2, -3/2⟩, ⟨0, 0⟩, ⟨3/2, 1/2⟩;
      ⟨1/2, 0⟩, ⟨1/2, -1/2⟩, ⟨0, -1/2⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨1/2, 3/2⟩, ⟨0, 0⟩, ⟨-3/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg23] <;> norm_num
  rw [h1]
  have h2 : (!![⟨1/2, 0⟩, ⟨1, 0⟩, ⟨0, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1, 0⟩, ⟨1/2, -3/2⟩, ⟨0, 0⟩, ⟨3/2, 1/2⟩;
      ⟨1/2, 0⟩, ⟨1/2, -1/2⟩, ⟨0, -1/2⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨1/2, 3/2⟩, ⟨0, 0⟩, ⟨-3/2, 1/2⟩]) * sg5 =
      !![⟨0, 0⟩, ⟨1, 0⟩, ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -3/2⟩, ⟨-1/2, 1/2⟩, ⟨3/2, 1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, 3/2⟩, ⟨-1/2, -1/2⟩, ⟨-3/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg5] <;> norm_num
  rw [h2]
  have h3 : (!![⟨0, 0⟩, ⟨1, 0⟩, ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -3/2⟩, ⟨-1/2, 1/2⟩, ⟨3/2, 1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, 3/2⟩, ⟨-1/2, -1/2⟩, ⟨-3/2, 1/2⟩]) * sg0 =
      !![⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, 3/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨3/2, 1/2⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨-3/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨-3/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h3]
  have hM : (!![⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, 3/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨3/2, 1/2⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨-3/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨-3/2, 1/2⟩]) * eB =
      !![⟨1, 1⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩;
      ⟨2, 0⟩, ⟨0, 2⟩, ⟨1, -1⟩, ⟨-1, 2⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-2, 2⟩, ⟨-1, -1⟩, ⟨0, 1⟩, ⟨-1, -2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY33 : GoodY
    (!![⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, -1/2⟩, ⟨0, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, -1/2⟩, ⟨0, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩]) := by
  refine ⟨[sg14, sg8, sg1, sg0], by simp [isGt_sg14, isGt_sg8, isGt_sg1, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, -1/2⟩, ⟨0, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, -1/2⟩, ⟨0, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩])ᴴ =
      !![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨1, 1/2⟩, ⟨-1/2, 1⟩, ⟨1/2, 0⟩, ⟨-1, -3/2⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-1, 1/2⟩, ⟨0, -1/2⟩, ⟨0, 1/2⟩, ⟨2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨1, 1/2⟩, ⟨-1/2, 1⟩, ⟨1/2, 0⟩, ⟨-1, -3/2⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-1, 1/2⟩, ⟨0, -1/2⟩, ⟨0, 1/2⟩, ⟨2, 1/2⟩]) * sg14 =
      !![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨1, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, -1⟩, ⟨-1, -3/2⟩;
      ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1/2, -1/2⟩;
      ⟨-1, 1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg14] <;> norm_num
  rw [h1]
  have h2 : (!![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨1, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, -1⟩, ⟨-1, -3/2⟩;
      ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1/2, -1/2⟩;
      ⟨-1, 1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨2, 1/2⟩]) * sg8 =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, -1⟩, ⟨0, -2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg8] <;> norm_num
  rw [h2]
  have h3 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, -1⟩, ⟨0, -2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨3/2, 3/2⟩]) * sg1 =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, -1⟩, ⟨0, -2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg1] <;> norm_num
  rw [h3]
  have h4 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, -1⟩, ⟨0, -2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨3/2, 3/2⟩]) * sg0 =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, -2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h4]
  have hM : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, -2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨3/2, 3/2⟩]) * eB =
      !![⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-2, -1⟩, ⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩;
      ⟨2, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY34 : GoodY
    (!![⟨0, -1/2⟩, ⟨1/2, 0⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, -1/2⟩, ⟨-1/2, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, -1/2⟩, ⟨-1/2, 0⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, -1/2⟩, ⟨1/2, 0⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩]) := by
  refine ⟨[sg18, sg5, sg0], by simp [isGt_sg18, isGt_sg5, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨0, -1/2⟩, ⟨1/2, 0⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, -1/2⟩, ⟨-1/2, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, -1/2⟩, ⟨-1/2, 0⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, -1/2⟩, ⟨1/2, 0⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩])ᴴ =
      !![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨1/2, 1⟩, ⟨0, 1/2⟩, ⟨1, -1/2⟩, ⟨-3/2, -1⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨1/2, 1⟩, ⟨0, 1/2⟩, ⟨1, -1/2⟩, ⟨-3/2, -1⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩]) * sg18 =
      !![⟨0, 1⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩;
      ⟨1/2, 1⟩, ⟨1/2, 3/2⟩, ⟨1, -1/2⟩, ⟨-1, 0⟩;
      ⟨1/2, 1/2⟩, ⟨0, 1⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩, ⟨1, -1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg18] <;> norm_num
  rw [h1]
  have h2 : (!![⟨0, 1⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩;
      ⟨1/2, 1⟩, ⟨1/2, 3/2⟩, ⟨1, -1/2⟩, ⟨-1, 0⟩;
      ⟨1/2, 1/2⟩, ⟨0, 1⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩, ⟨1, -1⟩]) * sg5 =
      !![⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-1/2, 3/2⟩, ⟨1/2, 3/2⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, -1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg5] <;> norm_num
  rw [h2]
  have h3 : (!![⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-1/2, 3/2⟩, ⟨1/2, 3/2⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, -1⟩]) * sg0 =
      !![⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-2, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, -1⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, -1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h3]
  have hM : (!![⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-2, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, -1⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, -1⟩]) * eB =
      !![⟨-2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨-2, 2⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-2, -2⟩;
      ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩;
      ⟨0, -3⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨2, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY35 : GoodY
    (!![⟨0, -1/2⟩, ⟨0, 0⟩, ⟨0, -1/2⟩, ⟨1/2, -1/2⟩;
      ⟨1/2, 0⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 0⟩, ⟨0, 0⟩;
      ⟨-1/2, 0⟩, ⟨1/2, -1/2⟩, ⟨1/2, 0⟩, ⟨0, 0⟩;
      ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨0, -1/2⟩, ⟨-1/2, 1/2⟩]) := by
  refine ⟨[sg13, sg8, sg1, sg0], by simp [isGt_sg13, isGt_sg8, isGt_sg1, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨0, -1/2⟩, ⟨0, 0⟩, ⟨0, -1/2⟩, ⟨1/2, -1/2⟩;
      ⟨1/2, 0⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 0⟩, ⟨0, 0⟩;
      ⟨-1/2, 0⟩, ⟨1/2, -1/2⟩, ⟨1/2, 0⟩, ⟨0, 0⟩;
      ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨0, -1/2⟩, ⟨-1/2, 1/2⟩])ᴴ =
      !![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨1, 1/2⟩, ⟨0, -1/2⟩, ⟨-1, -1/2⟩, ⟨-1, -3/2⟩;
      ⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨-1/2, 0⟩, ⟨-1/2, -1⟩;
      ⟨-1, 1/2⟩, ⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨1, 1/2⟩, ⟨0, -1/2⟩, ⟨-1, -1/2⟩, ⟨-1, -3/2⟩;
      ⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨-1/2, 0⟩, ⟨-1/2, -1⟩;
      ⟨-1, 1/2⟩, ⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨2, 1/2⟩]) * sg13 =
      !![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨1, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, -1⟩, ⟨-1, -3/2⟩;
      ⟨1/2, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨-1/2, -1⟩;
      ⟨-1, 1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg13] <;> norm_num
  rw [h1]
  have h2 : (!![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨1, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, -1⟩, ⟨-1, -3/2⟩;
      ⟨1/2, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨-1/2, -1⟩;
      ⟨-1, 1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨2, 1/2⟩]) * sg8 =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, -1⟩, ⟨0, -2⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg8] <;> norm_num
  rw [h2]
  have h3 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, -1⟩, ⟨0, -2⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨3/2, 3/2⟩]) * sg1 =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, -1⟩, ⟨0, -2⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg1] <;> norm_num
  rw [h3]
  have h4 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, -1⟩, ⟨0, -2⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨3/2, 3/2⟩]) * sg0 =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, -2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h4]
  have hM : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, -2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨3/2, 3/2⟩]) * eB =
      !![⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-2, -1⟩, ⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩;
      ⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨2, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY36 : GoodY
    (!![⟨1/2, -1/2⟩, ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 0⟩;
      ⟨0, 0⟩, ⟨0, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 0⟩;
      ⟨0, 0⟩, ⟨0, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 0⟩;
      ⟨1/2, -1/2⟩, ⟨0, 1/2⟩, ⟨0, 0⟩, ⟨1/2, 0⟩]) := by
  refine ⟨[sg24, sg5, sg0], by simp [isGt_sg24, isGt_sg5, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1/2, -1/2⟩, ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 0⟩;
      ⟨0, 0⟩, ⟨0, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 0⟩;
      ⟨0, 0⟩, ⟨0, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 0⟩;
      ⟨1/2, -1/2⟩, ⟨0, 1/2⟩, ⟨0, 0⟩, ⟨1/2, 0⟩])ᴴ =
      !![⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1, -1/2⟩, ⟨1/2, 0⟩, ⟨3/2, -1⟩, ⟨1, 1/2⟩;
      ⟨-1/2, 0⟩, ⟨0, 1/2⟩, ⟨1, -1/2⟩, ⟨1/2, 0⟩;
      ⟨3/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, 3/2⟩, ⟨-1/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1, -1/2⟩, ⟨1/2, 0⟩, ⟨3/2, -1⟩, ⟨1, 1/2⟩;
      ⟨-1/2, 0⟩, ⟨0, 1/2⟩, ⟨1, -1/2⟩, ⟨1/2, 0⟩;
      ⟨3/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, 3/2⟩, ⟨-1/2, 1/2⟩]) * sg24 =
      !![⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1, -1/2⟩, ⟨1/2, 1/2⟩, ⟨3/2, -1⟩, ⟨1, 0⟩;
      ⟨-1/2, 0⟩, ⟨1/2, 1/2⟩, ⟨1, -1/2⟩, ⟨0, 0⟩;
      ⟨3/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, 3/2⟩, ⟨-1/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg24] <;> norm_num
  rw [h1]
  have h2 : (!![⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1, -1/2⟩, ⟨1/2, 1/2⟩, ⟨3/2, -1⟩, ⟨1, 0⟩;
      ⟨-1/2, 0⟩, ⟨1/2, 1/2⟩, ⟨1, -1/2⟩, ⟨0, 0⟩;
      ⟨3/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, 3/2⟩, ⟨-1/2, 1/2⟩]) * sg5 =
      !![⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨2, 0⟩, ⟨1, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-3/2, 3/2⟩, ⟨-1/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg5] <;> norm_num
  rw [h2]
  have h3 : (!![⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨2, 0⟩, ⟨1, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-3/2, 3/2⟩, ⟨-1/2, 1/2⟩]) * sg0 =
      !![⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩;
      ⟨-1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-3/2, 3/2⟩, ⟨-1/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h3]
  have hM : (!![⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩;
      ⟨-1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-3/2, 3/2⟩, ⟨-1/2, 1/2⟩]) * eB =
      !![⟨1, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨1, -1⟩, ⟨-1, 0⟩, ⟨-2, 0⟩, ⟨-1, -1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩;
      ⟨0, 2⟩, ⟨1, -1⟩, ⟨1, -1⟩, ⟨1, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY37 : GoodY
    (!![⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, 1/2⟩, ⟨1/2, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 1/2⟩, ⟨1/2, 0⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩]) := by
  refine ⟨[sg11, sg8, sg1, sg0], by simp [isGt_sg11, isGt_sg8, isGt_sg1, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, 1/2⟩, ⟨1/2, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 1/2⟩, ⟨1/2, 0⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩])ᴴ =
      !![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨1, 3/2⟩, ⟨-1, 1/2⟩, ⟨0, -1/2⟩, ⟨-1, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-3/2, -1/2⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨3/2, -1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨1, 3/2⟩, ⟨-1, 1/2⟩, ⟨0, -1/2⟩, ⟨-1, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-3/2, -1/2⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨3/2, -1/2⟩]) * sg11 =
      !![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨1, 3/2⟩, ⟨-1/2, -1/2⟩, ⟨1, 0⟩, ⟨-1, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1/2, -1/2⟩;
      ⟨-3/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨3/2, -1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg11] <;> norm_num
  rw [h1]
  have h2 : (!![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨1, 3/2⟩, ⟨-1/2, -1/2⟩, ⟨1, 0⟩, ⟨-1, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1/2, -1/2⟩;
      ⟨-3/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨3/2, -1/2⟩]) * sg8 =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1, 0⟩, ⟨0, -2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg8] <;> norm_num
  rw [h2]
  have h3 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1, 0⟩, ⟨0, -2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨3/2, 3/2⟩]) * sg1 =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1, 0⟩, ⟨0, -2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg1] <;> norm_num
  rw [h3]
  have h4 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1, 0⟩, ⟨0, -2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨3/2, 3/2⟩]) * sg0 =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, -2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨3/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h4]
  have hM : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, -2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨3/2, 3/2⟩]) * eB =
      !![⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, -2⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨2, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY38 : GoodY
    (!![⟨1/2, -1/2⟩, ⟨0, 1/2⟩, ⟨0, 0⟩, ⟨1/2, 0⟩;
      ⟨0, 0⟩, ⟨1/2, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 1/2⟩;
      ⟨0, 0⟩, ⟨1/2, 0⟩, ⟨-1/2, -1/2⟩, ⟨0, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 0⟩]) := by
  refine ⟨[sg12, sg8, sg1, sg0], by simp [isGt_sg12, isGt_sg8, isGt_sg1, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1/2, -1/2⟩, ⟨0, 1/2⟩, ⟨0, 0⟩, ⟨1/2, 0⟩;
      ⟨0, 0⟩, ⟨1/2, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 1/2⟩;
      ⟨0, 0⟩, ⟨1/2, 0⟩, ⟨-1/2, -1/2⟩, ⟨0, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 0⟩])ᴴ =
      !![⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨1, 1/2⟩, ⟨-1, -1/2⟩, ⟨0, -3/2⟩, ⟨-1, -1/2⟩;
      ⟨1/2, 0⟩, ⟨-1/2, 0⟩, ⟨1/2, -1⟩, ⟨-1/2, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨3/2, -1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨1, 1/2⟩, ⟨-1, -1/2⟩, ⟨0, -3/2⟩, ⟨-1, -1/2⟩;
      ⟨1/2, 0⟩, ⟨-1/2, 0⟩, ⟨1/2, -1⟩, ⟨-1/2, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨3/2, -1/2⟩]) * sg12 =
      !![⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1/2, -1/2⟩;
      ⟨1, 1/2⟩, ⟨0, 1⟩, ⟨-3/2, -1/2⟩, ⟨-1, -1/2⟩;
      ⟨1/2, 0⟩, ⟨0, 1⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨3/2, -1/2⟩, ⟨3/2, -1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg12] <;> norm_num
  rw [h1]
  have h2 : (!![⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1/2, -1/2⟩;
      ⟨1, 1/2⟩, ⟨0, 1⟩, ⟨-3/2, -1/2⟩, ⟨-1, -1/2⟩;
      ⟨1/2, 0⟩, ⟨0, 1⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨3/2, -1/2⟩, ⟨3/2, -1/2⟩]) * sg8 =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨-3/2, -1/2⟩, ⟨-1/2, -3/2⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨3/2, -1/2⟩, ⟨3/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg8] <;> norm_num
  rw [h2]
  have h3 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨-3/2, -1/2⟩, ⟨-1/2, -3/2⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨3/2, -1/2⟩, ⟨3/2, 1/2⟩]) * sg1 =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-3/2, -1/2⟩, ⟨-1/2, -3/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨3/2, -1/2⟩, ⟨3/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg1] <;> norm_num
  rw [h3]
  have h4 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-3/2, -1/2⟩, ⟨-1/2, -3/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨3/2, -1/2⟩, ⟨3/2, 1/2⟩]) * sg0 =
      !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-3/2, -1/2⟩, ⟨-1/2, -3/2⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨3/2, -1/2⟩, ⟨3/2, 1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h4]
  have hM : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-3/2, -1/2⟩, ⟨-1/2, -3/2⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨3/2, -1/2⟩, ⟨3/2, 1/2⟩]) * eB =
      !![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩;
      ⟨-3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩;
      ⟨-2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨2, -2⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY39 : GoodY
    (!![⟨-1/4, -1/4⟩, ⟨3/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -3/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -3/4⟩]) := by
  refine ⟨[sg1, sg24, sg5, sg0], by simp [isGt_sg1, isGt_sg24, isGt_sg5, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨-1/4, -1/4⟩, ⟨3/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -3/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -3/4⟩])ᴴ =
      !![⟨0, -1/2⟩, ⟨1/2, 0⟩, ⟨0, -1/2⟩, ⟨-1/2, 1⟩;
      ⟨-1, -1/2⟩, ⟨1/2, 0⟩, ⟨-3/2, 0⟩, ⟨0, 3/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, -1⟩, ⟨-1, -1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨0, -1/2⟩, ⟨1/2, 0⟩, ⟨0, -1/2⟩, ⟨-1/2, 1⟩;
      ⟨-1, -1/2⟩, ⟨1/2, 0⟩, ⟨-3/2, 0⟩, ⟨0, 3/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, -1⟩, ⟨-1, -1⟩]) * sg1 =
      !![⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨0, -1/2⟩, ⟨-1/2, 1⟩;
      ⟨0, -1/2⟩, ⟨1/2, 1⟩, ⟨-3/2, 0⟩, ⟨0, 3/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, -1⟩, ⟨-1, -1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg1] <;> norm_num
  rw [h1]
  have h2 : (!![⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨0, -1/2⟩, ⟨-1/2, 1⟩;
      ⟨0, -1/2⟩, ⟨1/2, 1⟩, ⟨-3/2, 0⟩, ⟨0, 3/2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, -1⟩, ⟨-1, -1⟩]) * sg24 =
      !![⟨1/2, 0⟩, ⟨-1/2, 1/2⟩, ⟨0, -1/2⟩, ⟨0, 1⟩;
      ⟨0, -1/2⟩, ⟨0, 1⟩, ⟨-3/2, 0⟩, ⟨1/2, 3/2⟩;
      ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨-1, 0⟩, ⟨1/2, 1/2⟩;
      ⟨0, 1⟩, ⟨-1/2, -1/2⟩, ⟨1, -1⟩, ⟨-3/2, -1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg24] <;> norm_num
  rw [h2]
  have h3 : (!![⟨1/2, 0⟩, ⟨-1/2, 1/2⟩, ⟨0, -1/2⟩, ⟨0, 1⟩;
      ⟨0, -1/2⟩, ⟨0, 1⟩, ⟨-3/2, 0⟩, ⟨1/2, 3/2⟩;
      ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨-1, 0⟩, ⟨1/2, 1/2⟩;
      ⟨0, 1⟩, ⟨-1/2, -1/2⟩, ⟨1, -1⟩, ⟨-3/2, -1/2⟩]) * sg5 =
      !![⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨1, -1⟩, ⟨0, 1⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 3/2⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, 3/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, -1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg5] <;> norm_num
  rw [h3]
  have h4 : (!![⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨1, -1⟩, ⟨0, 1⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 3/2⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, 3/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, -1/2⟩]) * sg0 =
      !![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 3/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 3/2⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, -3/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, -1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h4]
  have hM : (!![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 3/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 3/2⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, -3/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, -1/2⟩]) * eB =
      !![⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨1, -2⟩, ⟨0, 2⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨-2, 0⟩, ⟨0, 2⟩, ⟨-1, -1⟩, ⟨-1, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY40 : GoodY
    (!![⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, -3/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, -3/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, -1/4⟩;
      ⟨3/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩]) := by
  refine ⟨[sg20, sg6, sg1, sg0], by simp [isGt_sg20, isGt_sg6, isGt_sg1, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, -3/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, -3/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, -1/4⟩;
      ⟨3/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩])ᴴ =
      !![⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨1/2, 0⟩, ⟨1, 1/2⟩;
      ⟨1, -1⟩, ⟨1/2, -1/2⟩, ⟨1, 0⟩, ⟨3/2, -1/2⟩;
      ⟨1/2, -1⟩, ⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨1/2, 0⟩;
      ⟨0, 3/2⟩, ⟨0, 1/2⟩, ⟨0, 1/2⟩, ⟨-1, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨1/2, 0⟩, ⟨1, 1/2⟩;
      ⟨1, -1⟩, ⟨1/2, -1/2⟩, ⟨1, 0⟩, ⟨3/2, -1/2⟩;
      ⟨1/2, -1⟩, ⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨1/2, 0⟩;
      ⟨0, 3/2⟩, ⟨0, 1/2⟩, ⟨0, 1/2⟩, ⟨-1, 3/2⟩]) * sg20 =
      !![⟨1/2, 0⟩, ⟨-1/2, 1/2⟩, ⟨1/2, 0⟩, ⟨1, 0⟩;
      ⟨1, -1⟩, ⟨-1/2, 1/2⟩, ⟨1, 0⟩, ⟨1/2, -3/2⟩;
      ⟨1/2, -1⟩, ⟨0, 0⟩, ⟨1/2, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, 3/2⟩, ⟨0, -1⟩, ⟨0, 1/2⟩, ⟨1/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg20] <;> norm_num
  rw [h1]
  have h2 : (!![⟨1/2, 0⟩, ⟨-1/2, 1/2⟩, ⟨1/2, 0⟩, ⟨1, 0⟩;
      ⟨1, -1⟩, ⟨-1/2, 1/2⟩, ⟨1, 0⟩, ⟨1/2, -3/2⟩;
      ⟨1/2, -1⟩, ⟨0, 0⟩, ⟨1/2, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, 3/2⟩, ⟨0, -1⟩, ⟨0, 1/2⟩, ⟨1/2, 3/2⟩]) * sg6 =
      !![⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨3/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -3/2⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1, 1⟩, ⟨0, -1⟩, ⟨1/2, -1/2⟩, ⟨1/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg6] <;> norm_num
  rw [h2]
  have h3 : (!![⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨3/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -3/2⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1, 1⟩, ⟨0, -1⟩, ⟨1/2, -1/2⟩, ⟨1/2, 3/2⟩]) * sg1 =
      !![⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨-1, -1⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -3/2⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1/2, -1/2⟩, ⟨3/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg1] <;> norm_num
  rw [h3]
  have h4 : (!![⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨-1, -1⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -3/2⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1/2, -1/2⟩, ⟨3/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 3/2⟩]) * sg0 =
      !![⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, -3/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -3/2⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨3/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h4]
  have hM : (!![⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, -3/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -3/2⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨3/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 3/2⟩]) * eB =
      !![⟨0, -1⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨1, 2⟩, ⟨0, -2⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨2, 0⟩, ⟨-2, 0⟩, ⟨1, 1⟩, ⟨-1, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY41 : GoodY
    (!![⟨1/4, -3/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨3/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨-1/4, -3/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩]) := by
  refine ⟨[sg16, sg7, sg1, sg0], by simp [isGt_sg16, isGt_sg7, isGt_sg1, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1/4, -3/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨3/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨-1/4, -3/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩])ᴴ =
      !![⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨1/2, 0⟩, ⟨1, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -3/2⟩, ⟨3/2, -1/2⟩;
      ⟨0, -1/2⟩, ⟨0, 1/2⟩, ⟨1/2, -1⟩, ⟨1/2, 0⟩;
      ⟨1/2, 1⟩, ⟨0, -1/2⟩, ⟨1/2, 1⟩, ⟨-1, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨1/2, 0⟩, ⟨1, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -3/2⟩, ⟨3/2, -1/2⟩;
      ⟨0, -1/2⟩, ⟨0, 1/2⟩, ⟨1/2, -1⟩, ⟨1/2, 0⟩;
      ⟨1/2, 1⟩, ⟨0, -1/2⟩, ⟨1/2, 1⟩, ⟨-1, 3/2⟩]) * sg16 =
      !![⟨1/2, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨1, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨3/2, -1/2⟩;
      ⟨0, -1/2⟩, ⟨1, 0⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 0⟩;
      ⟨1/2, 1⟩, ⟨-1/2, 1/2⟩, ⟨1, 0⟩, ⟨-1, 3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg16] <;> norm_num
  rw [h1]
  have h2 : (!![⟨1/2, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨1, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨3/2, -1/2⟩;
      ⟨0, -1/2⟩, ⟨1, 0⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 0⟩;
      ⟨1/2, 1⟩, ⟨-1/2, 1/2⟩, ⟨1, 0⟩, ⟨-1, 3/2⟩]) * sg7 =
      !![⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1, 0⟩, ⟨-2, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg7] <;> norm_num
  rw [h2]
  have h3 : (!![⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1, 0⟩, ⟨-2, 0⟩]) * sg1 =
      !![⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1, 0⟩, ⟨-2, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg1] <;> norm_num
  rw [h3]
  have h4 : (!![⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1, 0⟩, ⟨-2, 0⟩]) * sg0 =
      !![⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-2, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h4]
  have hM : (!![⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-2, 0⟩]) * eB =
      !![⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩;
      ⟨0, 1⟩, ⟨-1, 1⟩, ⟨1, 1⟩, ⟨-2, 0⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩;
      ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, -1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY42 : GoodY
    (!![⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, -1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -3/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, -3/4⟩]) := by
  refine ⟨[sg24, sg5, sg1, sg0], by simp [isGt_sg24, isGt_sg5, isGt_sg1, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, -1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -3/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, -3/4⟩])ᴴ =
      !![⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨1/2, 0⟩, ⟨-1/2, 1⟩;
      ⟨-1, -1/2⟩, ⟨-3/2, 0⟩, ⟨1/2, 0⟩, ⟨0, 3/2⟩;
      ⟨-1, -1/2⟩, ⟨-1/2, 0⟩, ⟨1/2, 0⟩, ⟨0, 1/2⟩;
      ⟨1, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩, ⟨-1, -1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨1/2, 0⟩, ⟨-1/2, 1⟩;
      ⟨-1, -1/2⟩, ⟨-3/2, 0⟩, ⟨1/2, 0⟩, ⟨0, 3/2⟩;
      ⟨-1, -1/2⟩, ⟨-1/2, 0⟩, ⟨1/2, 0⟩, ⟨0, 1/2⟩;
      ⟨1, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩, ⟨-1, -1⟩]) * sg24 =
      !![⟨0, -1/2⟩, ⟨-1, 0⟩, ⟨1/2, 0⟩, ⟨1/2, 1/2⟩;
      ⟨-1, -1/2⟩, ⟨-3/2, 3/2⟩, ⟨1/2, 0⟩, ⟨0, 0⟩;
      ⟨-1, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, 0⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨0, -2⟩, ⟨0, 1⟩, ⟨0, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg24] <;> norm_num
  rw [h1]
  have h2 : (!![⟨0, -1/2⟩, ⟨-1, 0⟩, ⟨1/2, 0⟩, ⟨1/2, 1/2⟩;
      ⟨-1, -1/2⟩, ⟨-3/2, 3/2⟩, ⟨1/2, 0⟩, ⟨0, 0⟩;
      ⟨-1, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, 0⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨0, -2⟩, ⟨0, 1⟩, ⟨0, 0⟩]) * sg5 =
      !![⟨0, 0⟩, ⟨-1, 0⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, -1/2⟩, ⟨-3/2, 3/2⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, -2⟩, ⟨-1, 1⟩, ⟨0, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg5] <;> norm_num
  rw [h2]
  have h3 : (!![⟨0, 0⟩, ⟨-1, 0⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1/2, -1/2⟩, ⟨-3/2, 3/2⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, -2⟩, ⟨-1, 1⟩, ⟨0, 0⟩]) * sg1 =
      !![⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-3/2, -1/2⟩, ⟨-3/2, 1/2⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨1, -1⟩, ⟨1, -1⟩, ⟨-1, 1⟩, ⟨0, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg1] <;> norm_num
  rw [h3]
  have h4 : (!![⟨-1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-3/2, -1/2⟩, ⟨-3/2, 1/2⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨1, -1⟩, ⟨1, -1⟩, ⟨-1, 1⟩, ⟨0, 0⟩]) * sg0 =
      !![⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨0, -2⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨1, 1⟩, ⟨-1, 1⟩, ⟨0, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h4]
  have hM : (!![⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨0, -2⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨1, 1⟩, ⟨-1, 1⟩, ⟨0, 0⟩]) * eB =
      !![⟨1, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨-1, -2⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨2, -2⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, -1⟩;
      ⟨2, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY43 : GoodY
    (!![⟨1/4, -3/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, 3/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨3/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩]) := by
  refine ⟨[sg15, sg7, sg1, sg0], by simp [isGt_sg15, isGt_sg7, isGt_sg1, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1/4, -3/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, 3/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨3/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩])ᴴ =
      !![⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨1, 1/2⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, -1⟩;
      ⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨1/2, 0⟩, ⟨1, -1/2⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨1, 1/2⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, -1⟩;
      ⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨1/2, 0⟩, ⟨1, -1/2⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 2⟩]) * sg15 =
      !![⟨1/2, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨1, 1/2⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, -1⟩;
      ⟨1/2, 0⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨1, -1/2⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg15] <;> norm_num
  rw [h1]
  have h2 : (!![⟨1/2, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨1, 1/2⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, -1⟩;
      ⟨1/2, 0⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨1, -1/2⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 2⟩]) * sg7 =
      !![⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg7] <;> norm_num
  rw [h2]
  have h3 : (!![⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩]) * sg1 =
      !![⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨-2, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg1] <;> norm_num
  rw [h3]
  have h4 : (!![⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨-2, 0⟩]) * sg0 =
      !![⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨-2, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h4]
  have hM : (!![⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩;
      ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨-2, 0⟩]) * eB =
      !![⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩;
      ⟨1, 0⟩, ⟨-2, 2⟩, ⟨1, -1⟩, ⟨-2, 0⟩;
      ⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨-1, 1⟩, ⟨0, -2⟩, ⟨0, 1⟩, ⟨1, -1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY44 : GoodY
    (!![⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, -1/4⟩;
      ⟨1/4, -3/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, -1/4⟩;
      ⟨1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, -3/4⟩, ⟨1/4, -1/4⟩;
      ⟨1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨-1/4, 1/4⟩]) := by
  refine ⟨[sg23, sg5, sg1, sg0], by simp [isGt_sg23, isGt_sg5, isGt_sg1, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, -1/4⟩;
      ⟨1/4, -3/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, -1/4⟩;
      ⟨1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, -3/4⟩, ⟨1/4, -1/4⟩;
      ⟨1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨-1/4, 1/4⟩])ᴴ =
      !![⟨1/2, 1⟩, ⟨-1/2, 0⟩, ⟨0, 1/2⟩, ⟨0, -1/2⟩;
      ⟨1, 1⟩, ⟨-1/2, 1/2⟩, ⟨1, 0⟩, ⟨-3/2, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-3/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨3/2, -1/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨1/2, 1⟩, ⟨-1/2, 0⟩, ⟨0, 1/2⟩, ⟨0, -1/2⟩;
      ⟨1, 1⟩, ⟨-1/2, 1/2⟩, ⟨1, 0⟩, ⟨-3/2, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-3/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨3/2, -1/2⟩]) * sg23 =
      !![⟨1/2, 1⟩, ⟨-1/2, -1/2⟩, ⟨0, 1/2⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨-3/2, 1/2⟩, ⟨1, 0⟩, ⟨-1/2, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨-1, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨-3/2, 1/2⟩, ⟨1, -1⟩, ⟨-1/2, 1/2⟩, ⟨1, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg23] <;> norm_num
  rw [h1]
  have h2 : (!![⟨1/2, 1⟩, ⟨-1/2, -1/2⟩, ⟨0, 1/2⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨-3/2, 1/2⟩, ⟨1, 0⟩, ⟨-1/2, -1/2⟩;
      ⟨1/2, 1/2⟩, ⟨-1, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨-3/2, 1/2⟩, ⟨1, -1⟩, ⟨-1/2, 1/2⟩, ⟨1, 0⟩]) * sg5 =
      !![⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨-1/2, 3/2⟩, ⟨-3/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨1, -1⟩, ⟨0, -1⟩, ⟨1, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg5] <;> norm_num
  rw [h2]
  have h3 : (!![⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨-1/2, 3/2⟩, ⟨-3/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨1, -1⟩, ⟨0, -1⟩, ⟨1, 0⟩]) * sg1 =
      !![⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨-2, 0⟩, ⟨0, -1⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, -1⟩, ⟨1, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg1] <;> norm_num
  rw [h3]
  have h4 : (!![⟨-1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨-2, 0⟩, ⟨0, -1⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, -1⟩, ⟨1, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩]) * sg0 =
      !![⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨-1/2, -1/2⟩, ⟨3/2, -3/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, -1⟩, ⟨1, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h4]
  have hM : (!![⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨-1/2, -1/2⟩, ⟨3/2, -3/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, -1⟩, ⟨1, 0⟩]) * eB =
      !![⟨0, 0⟩, ⟨-1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨-2, 1⟩, ⟨2, -2⟩, ⟨0, -1⟩;
      ⟨0, -1⟩, ⟨-1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨0, -2⟩, ⟨0, 3⟩, ⟨0, 0⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

theorem goodY45 : GoodY
    (!![⟨1/4, -3/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩;
      ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, 3/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨3/4, -1/4⟩, ⟨-1/4, -1/4⟩]) := by
  refine ⟨[sg3, sg18, sg5, sg0], by simp [isGt_sg3, isGt_sg18, isGt_sg5, isGt_sg0], by simp, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
  have h0 : eBinv * (!![⟨1/4, -3/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩;
      ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, 3/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨3/4, -1/4⟩, ⟨-1/4, -1/4⟩])ᴴ =
      !![⟨0, -1/2⟩, ⟨-1/2, 0⟩, ⟨1, -1/2⟩, ⟨-1/2, 0⟩;
      ⟨-1/2, 0⟩, ⟨-1, 1/2⟩, ⟨0, -3/2⟩, ⟨-3/2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨1, -1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply, eBinv] <;> norm_num
  rw [h0]
  have h1 : (!![⟨0, -1/2⟩, ⟨-1/2, 0⟩, ⟨1, -1/2⟩, ⟨-1/2, 0⟩;
      ⟨-1/2, 0⟩, ⟨-1, 1/2⟩, ⟨0, -3/2⟩, ⟨-3/2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨1, -1⟩]) * sg3 =
      !![⟨1/2, 0⟩, ⟨0, -1/2⟩, ⟨1, -1/2⟩, ⟨-1/2, 0⟩;
      ⟨1/2, 0⟩, ⟨-1, -1/2⟩, ⟨0, -3/2⟩, ⟨-3/2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg3] <;> norm_num
  rw [h1]
  have h2 : (!![⟨1/2, 0⟩, ⟨0, -1/2⟩, ⟨1, -1/2⟩, ⟨-1/2, 0⟩;
      ⟨1/2, 0⟩, ⟨-1, -1/2⟩, ⟨0, -3/2⟩, ⟨-3/2, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩]) * sg18 =
      !![⟨1/2, 0⟩, ⟨0, 0⟩, ⟨1, -1/2⟩, ⟨-1/2, 1/2⟩;
      ⟨1/2, 0⟩, ⟨0, 1⟩, ⟨0, -3/2⟩, ⟨-1/2, 3/2⟩;
      ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨0, -1⟩, ⟨-1/2, 1/2⟩;
      ⟨0, 1⟩, ⟨-1/2, -1/2⟩, ⟨1, 1⟩, ⟨-1/2, -3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg18] <;> norm_num
  rw [h2]
  have h3 : (!![⟨1/2, 0⟩, ⟨0, 0⟩, ⟨1, -1/2⟩, ⟨-1/2, 1/2⟩;
      ⟨1/2, 0⟩, ⟨0, 1⟩, ⟨0, -3/2⟩, ⟨-1/2, 3/2⟩;
      ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨0, -1⟩, ⟨-1/2, 1/2⟩;
      ⟨0, 1⟩, ⟨-1/2, -1/2⟩, ⟨1, 1⟩, ⟨-1/2, -3/2⟩]) * sg5 =
      !![⟨0, 1⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩;
      ⟨1, 1⟩, ⟨0, 1⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 3/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩;
      ⟨-3/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg5] <;> norm_num
  rw [h3]
  have h4 : (!![⟨0, 1⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩;
      ⟨1, 1⟩, ⟨0, 1⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 3/2⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩;
      ⟨-3/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -3/2⟩]) * sg0 =
      !![⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-3/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 3/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, -3/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -3/2⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sg0] <;> norm_num
  rw [h4]
  have hM : (!![⟨-1/2, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-3/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 3/2⟩;
      ⟨-1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, -3/2⟩, ⟨-1/2, 1/2⟩, ⟨-1/2, -3/2⟩]) * eB =
      !![⟨0, 1⟩, ⟨0, 1⟩, ⟨-1, -1⟩, ⟨-1, 0⟩;
      ⟨0, 2⟩, ⟨1, 0⟩, ⟨-2, 1⟩, ⟨-1, 0⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨-1, 0⟩;
      ⟨-2, -1⟩, ⟨-1, 1⟩, ⟨1, -2⟩, ⟨0, -1⟩] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, eB] <;> norm_num
  rw [hM]
  intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]

end TwoLevel.Bounded
