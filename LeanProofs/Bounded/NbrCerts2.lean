import LeanProofs.Bounded.NbrCert

/-! # Neighbour certificates, part 2 -/

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix Codes

theorem cert12 : NbrCert [178, 12, 48, 178] := by
  refine NbrCert.mk'
    (!![⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨3/4, 1/4⟩])
    (!![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩])
    (!![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩]) goodY12 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert13 : NbrCert [60, 217, 229, 21] := by
  refine NbrCert.mk'
    (!![⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩])
    (!![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩])
    (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩]) goodY13 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert14 : NbrCert [12, 12, 245, 5] := by
  refine NbrCert.mk'
    (!![⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩])
    (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩])
    (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩]) goodY14 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert15 : NbrCert [15, 12, 244, 204] := by
  refine NbrCert.mk'
    (!![⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩])
    (!![⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩])
    (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩]) goodY15 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert16 : NbrCert [184, 153, 33, 85] := by
  refine NbrCert.mk'
    (!![⟨1/4, -1/4⟩, ⟨3/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨3/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩])
    (!![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩])
    (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, -1⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩]) goodY16 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert17 : NbrCert [39, 3, 195, 60] := by
  refine NbrCert.mk'
    (!![⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩])
    (!![⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩])
    (!![⟨0, -1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩;
      ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩;
      ⟨1, 0⟩, ⟨1, -1⟩, ⟨-1, 0⟩, ⟨1, 0⟩]) goodY17 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert18 : NbrCert [152, 152, 33, 69] := by
  refine NbrCert.mk'
    (!![⟨1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, -1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨3/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩])
    (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩])
    (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩;
      ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩;
      ⟨1, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, 1⟩]) goodY18 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert19 : NbrCert [44, 3, 240, 48] := by
  refine NbrCert.mk'
    (!![⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩])
    (!![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩])
    (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1, 0⟩, ⟨2, 0⟩, ⟨-1, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨-1, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩]) goodY19 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert20 : NbrCert [175, 250, 85, 85] := by
  refine NbrCert.mk'
    (!![⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, -1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨3/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩])
    (!![⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩])
    (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, -1⟩, ⟨1, 1⟩, ⟨0, -1⟩, ⟨0, 2⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨-2, -1⟩, ⟨0, 1⟩, ⟨-2, -1⟩]) goodY20 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert21 : NbrCert [159, 159, 69, 69] := by
  refine NbrCert.mk'
    (!![⟨1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, -1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨3/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨-1/4, 1/4⟩])
    (!![⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩])
    (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 1⟩;
      ⟨0, -1⟩, ⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨-2, -1⟩]) goodY21 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert22 : NbrCert [63, 219, 231, 21] := by
  refine NbrCert.mk'
    (!![⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-3/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩])
    (!![⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩])
    (!![⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩]) goodY22 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert23 : NbrCert [15, 12, 247, 5] := by
  refine NbrCert.mk'
    (!![⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨-3/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨-3/4, 1/4⟩, ⟨1/4, 1/4⟩])
    (!![⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩])
    (!![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩]) goodY23 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

end TwoLevel.Bounded
