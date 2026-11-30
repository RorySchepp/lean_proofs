import LeanProofs.Bounded.PairModel
import LeanProofs.Bounded.OddCert

/-!
# The gates of the near-one certificates

`pgl` lists the `48` gates used by the near-one certificates (`PairCerts*`): the gates `og*` of
the odd certificates and `12` more.  `pzl` gives each one as `2 G` in the computable model, and
`pchk` checks a certificate in the model.
-/

set_option linter.style.longLine false

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix Codes

def pg0 : Mat 4 :=
  !![⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem isGt_pg0 : IsGt pg0 := by
  refine ⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1⟩, by ext <;> simp, card_supp_le_two 0 1 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩] : Fin 4 → GaussRat) ![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩] = ⟨8, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, 1⟩ - 1 : GaussRat) / ⟨8, 0⟩ = ⟨-1/8, 1/8⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [pg0] <;> norm_num

def pg1 : Mat 4 :=
  !![⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem isGt_pg1 : IsGt pg1 := by
  refine ⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, -1⟩, by ext <;> simp, card_supp_le_two 0 1 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩] : Fin 4 → GaussRat) ![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩] = ⟨8, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, -1⟩ - 1 : GaussRat) / ⟨8, 0⟩ = ⟨-1/8, -1/8⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [pg1] <;> norm_num

def pg2 : Mat 4 :=
  !![⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem isGt_pg2 : IsGt pg2 := by
  refine ⟨![⟨1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1⟩, by ext <;> simp, card_supp_le_two 0 1 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩] : Fin 4 → GaussRat) ![⟨1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩] = ⟨4, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, 1⟩ - 1 : GaussRat) / ⟨4, 0⟩ = ⟨-1/4, 1/4⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [pg2] <;> norm_num

def pg3 : Mat 4 :=
  !![⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem isGt_pg3 : IsGt pg3 := by
  refine ⟨![⟨1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, -1⟩, by ext <;> simp, card_supp_le_two 0 1 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩] : Fin 4 → GaussRat) ![⟨1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩] = ⟨4, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, -1⟩ - 1 : GaussRat) / ⟨4, 0⟩ = ⟨-1/4, -1/4⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [pg3] <;> norm_num

def pg4 : Mat 4 :=
  !![⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem isGt_pg4 : IsGt pg4 := by
  refine ⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 1⟩, by ext <;> simp, card_supp_le_two 0 2 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩] : Fin 4 → GaussRat) ![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩] = ⟨8, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, 1⟩ - 1 : GaussRat) / ⟨8, 0⟩ = ⟨-1/8, 1/8⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [pg4] <;> norm_num

def pg5 : Mat 4 :=
  !![⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem isGt_pg5 : IsGt pg5 := by
  refine ⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, -1⟩, by ext <;> simp, card_supp_le_two 0 2 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩] : Fin 4 → GaussRat) ![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩] = ⟨8, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, -1⟩ - 1 : GaussRat) / ⟨8, 0⟩ = ⟨-1/8, -1/8⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [pg5] <;> norm_num

def pg6 : Mat 4 :=
  !![⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem isGt_pg6 : IsGt pg6 := by
  refine ⟨![⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩], ⟨0, 1⟩, by ext <;> simp, card_supp_le_two 0 2 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩] : Fin 4 → GaussRat) ![⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩] = ⟨4, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, 1⟩ - 1 : GaussRat) / ⟨4, 0⟩ = ⟨-1/4, 1/4⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [pg6] <;> norm_num

def pg7 : Mat 4 :=
  !![⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem isGt_pg7 : IsGt pg7 := by
  refine ⟨![⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩], ⟨0, -1⟩, by ext <;> simp, card_supp_le_two 0 2 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩] : Fin 4 → GaussRat) ![⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩] = ⟨4, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, -1⟩ - 1 : GaussRat) / ⟨4, 0⟩ = ⟨-1/4, -1/4⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [pg7] <;> norm_num

def pg8 : Mat 4 :=
  !![⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨-1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩]

theorem isGt_pg8 : IsGt pg8 := by
  refine ⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1⟩, by ext <;> simp, card_supp_le_two 0 3 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩] : Fin 4 → GaussRat) ![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩] = ⟨8, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, 1⟩ - 1 : GaussRat) / ⟨8, 0⟩ = ⟨-1/8, 1/8⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [pg8] <;> norm_num

def pg9 : Mat 4 :=
  !![⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩]

theorem isGt_pg9 : IsGt pg9 := by
  refine ⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, -1⟩, by ext <;> simp, card_supp_le_two 0 3 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩] : Fin 4 → GaussRat) ![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩] = ⟨8, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, -1⟩ - 1 : GaussRat) / ⟨8, 0⟩ = ⟨-1/8, -1/8⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [pg9] <;> norm_num

def pg10 : Mat 4 :=
  !![⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩]

theorem isGt_pg10 : IsGt pg10 := by
  refine ⟨![⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩], ⟨0, 1⟩, by ext <;> simp, card_supp_le_two 0 3 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩] : Fin 4 → GaussRat) ![⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩] = ⟨4, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, 1⟩ - 1 : GaussRat) / ⟨4, 0⟩ = ⟨-1/4, 1/4⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [pg10] <;> norm_num

def pg11 : Mat 4 :=
  !![⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩]

theorem isGt_pg11 : IsGt pg11 := by
  refine ⟨![⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩], ⟨0, -1⟩, by ext <;> simp, card_supp_le_two 0 3 (by decide), ?_⟩
  have hN : GaussRat.inner (![⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩] : Fin 4 → GaussRat) ![⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩] = ⟨4, 0⟩ := by
    ext <;> simp [GaussRat.inner, Fin.sum_univ_four] <;> norm_num
  have hc : (⟨0, -1⟩ - 1 : GaussRat) / ⟨4, 0⟩ = ⟨-1/4, -1/4⟩ := by
    rw [div_eq_iff (by intro h; have := congrArg GaussRat.re h; norm_num at this)]
    ext <;> simp <;> norm_num
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [quasiRefl_apply, hN, hc] <;> simp [pg11] <;> norm_num

/-- The gates of the near-one certificates. -/
def pgl : List (Mat 4) := [og0, og1, og2, og3, og4, og5, og6, og7, og8, og9, og10, og11, og12, og13, og14, og15, og16, og17, og18, og19, og20, og21, og22, og23, og24, og25, og26, og27, og28, og29, og30, og31, og32, og33, og34, og35, pg0, pg1, pg2, pg3, pg4, pg5, pg6, pg7, pg8, pg9, pg10, pg11]

theorem pgl_isGt : ∀ G ∈ pgl, IsGt G := by
  simp only [pgl, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact ⟨isGt_og0, isGt_og1, isGt_og2, isGt_og3, isGt_og4, isGt_og5, isGt_og6, isGt_og7, isGt_og8, isGt_og9, isGt_og10, isGt_og11, isGt_og12, isGt_og13, isGt_og14, isGt_og15, isGt_og16, isGt_og17, isGt_og18, isGt_og19, isGt_og20, isGt_og21, isGt_og22, isGt_og23, isGt_og24, isGt_og25, isGt_og26, isGt_og27, isGt_og28, isGt_og29, isGt_og30, isGt_og31, isGt_og32, isGt_og33, isGt_og34, isGt_og35, isGt_pg0, isGt_pg1, isGt_pg2, isGt_pg3, isGt_pg4, isGt_pg5, isGt_pg6, isGt_pg7, isGt_pg8, isGt_pg9, isGt_pg10, isGt_pg11⟩

def pz0 : ZM := [(1, 1), (-1, 1), (0, 0), (0, 0), (-1, 1), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]

def pz1 : ZM := [(1, -1), (-1, -1), (0, 0), (0, 0), (-1, -1), (1, -1), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]

def pz2 : ZM := [(1, 1), (-1, -1), (0, 0), (0, 0), (1, 1), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]

def pz3 : ZM := [(1, -1), (1, -1), (0, 0), (0, 0), (-1, 1), (1, -1), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]

def pz4 : ZM := [(1, 1), (0, 0), (-1, 1), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (-1, 1), (0, 0), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]

def pz5 : ZM := [(1, -1), (0, 0), (-1, -1), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (-1, -1), (0, 0), (1, -1), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]

def pz6 : ZM := [(1, 1), (0, 0), (-1, -1), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (1, 1), (0, 0), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]

def pz7 : ZM := [(1, -1), (0, 0), (1, -1), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (-1, 1), (0, 0), (1, -1), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]

def pz8 : ZM := [(1, 1), (0, 0), (0, 0), (-1, 1), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (-1, 1), (0, 0), (0, 0), (1, 1)]

def pz9 : ZM := [(1, -1), (0, 0), (0, 0), (-1, -1), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (-1, -1), (0, 0), (0, 0), (1, -1)]

def pz10 : ZM := [(1, 1), (0, 0), (0, 0), (-1, -1), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (1, 1), (0, 0), (0, 0), (1, 1)]

def pz11 : ZM := [(1, -1), (0, 0), (0, 0), (1, -1), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (-1, 1), (0, 0), (0, 0), (1, -1)]

def pz12 : ZM := [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (-1, 1), (0, 0), (0, 0), (-1, 1), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]

def pz13 : ZM := [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, -1), (-1, -1), (0, 0), (0, 0), (-1, -1), (1, -1), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]

def pz14 : ZM := [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (-1, -1), (0, 0), (0, 0), (1, 1), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]

def pz15 : ZM := [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, -1), (1, -1), (0, 0), (0, 0), (-1, 1), (1, -1), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]

def pz16 : ZM := [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (1, 1), (0, 0), (0, 0), (-1, -1), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]

def pz17 : ZM := [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, -1), (-1, 1), (0, 0), (0, 0), (1, -1), (1, -1), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]

def pz18 : ZM := [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (1, -1), (0, 0), (0, 0), (1, -1), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]

def pz19 : ZM := [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, -1), (1, 1), (0, 0), (0, 0), (1, 1), (1, -1), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]

def pz20 : ZM := [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (-1, 1), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (-1, 1), (0, 0), (1, 1)]

def pz21 : ZM := [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, -1), (0, 0), (-1, -1), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (-1, -1), (0, 0), (1, -1)]

def pz22 : ZM := [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (-1, -1), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (1, 1), (0, 0), (1, 1)]

def pz23 : ZM := [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, -1), (0, 0), (1, -1), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (-1, 1), (0, 0), (1, -1)]

def pz24 : ZM := [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (1, 1), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (-1, -1), (0, 0), (1, 1)]

def pz25 : ZM := [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, -1), (0, 0), (-1, 1), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (1, -1), (0, 0), (1, -1)]

def pz26 : ZM := [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (1, -1), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (1, -1), (0, 0), (1, 1)]

def pz27 : ZM := [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, -1), (0, 0), (1, 1), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (1, 1), (0, 0), (1, -1)]

def pz28 : ZM := [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (-1, 1), (0, 0), (0, 0), (-1, 1), (1, 1)]

def pz29 : ZM := [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, -1), (-1, -1), (0, 0), (0, 0), (-1, -1), (1, -1)]

def pz30 : ZM := [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (-1, -1), (0, 0), (0, 0), (1, 1), (1, 1)]

def pz31 : ZM := [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, -1), (1, -1), (0, 0), (0, 0), (-1, 1), (1, -1)]

def pz32 : ZM := [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (1, 1), (0, 0), (0, 0), (-1, -1), (1, 1)]

def pz33 : ZM := [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, -1), (-1, 1), (0, 0), (0, 0), (1, -1), (1, -1)]

def pz34 : ZM := [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (1, -1), (0, 0), (0, 0), (1, -1), (1, 1)]

def pz35 : ZM := [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, -1), (1, 1), (0, 0), (0, 0), (1, 1), (1, -1)]

def pz36 : ZM := [(1, 1), (1, 1), (0, 0), (0, 0), (-1, -1), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]

def pz37 : ZM := [(1, -1), (-1, 1), (0, 0), (0, 0), (1, -1), (1, -1), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]

def pz38 : ZM := [(1, 1), (1, -1), (0, 0), (0, 0), (1, -1), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]

def pz39 : ZM := [(1, -1), (1, 1), (0, 0), (0, 0), (1, 1), (1, -1), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]

def pz40 : ZM := [(1, 1), (0, 0), (1, 1), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (-1, -1), (0, 0), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]

def pz41 : ZM := [(1, -1), (0, 0), (-1, 1), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (1, -1), (0, 0), (1, -1), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]

def pz42 : ZM := [(1, 1), (0, 0), (1, -1), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (1, -1), (0, 0), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]

def pz43 : ZM := [(1, -1), (0, 0), (1, 1), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (1, 1), (0, 0), (1, -1), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0)]

def pz44 : ZM := [(1, 1), (0, 0), (0, 0), (1, 1), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (-1, -1), (0, 0), (0, 0), (1, 1)]

def pz45 : ZM := [(1, -1), (0, 0), (0, 0), (-1, 1), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (1, -1), (0, 0), (0, 0), (1, -1)]

def pz46 : ZM := [(1, 1), (0, 0), (0, 0), (1, -1), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (1, -1), (0, 0), (0, 0), (1, 1)]

def pz47 : ZM := [(1, -1), (0, 0), (0, 0), (1, 1), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (1, 1), (0, 0), (0, 0), (1, -1)]

/-- The gates `pgl`, doubled, in the model. -/
def pzl : List ZM := [pz0, pz1, pz2, pz3, pz4, pz5, pz6, pz7, pz8, pz9, pz10, pz11, pz12, pz13, pz14, pz15, pz16, pz17, pz18, pz19, pz20, pz21, pz22, pz23, pz24, pz25, pz26, pz27, pz28, pz29, pz30, pz31, pz32, pz33, pz34, pz35, pz36, pz37, pz38, pz39, pz40, pz41, pz42, pz43, pz44, pz45, pz46, pz47]

theorem pgl_length : pgl.length = 48 := rfl

theorem pzl_eq : (List.range 48).all (fun n => decide (pgl.getD n 1 = toMatS 1 (pzl.getD n []))) = true := by
  decide +kernel

