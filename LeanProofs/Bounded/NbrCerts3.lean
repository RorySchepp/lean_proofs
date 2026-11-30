import LeanProofs.Bounded.NbrCert

/-! # Neighbour certificates, part 3 -/

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix Codes

theorem cert24 : NbrCert [12, 12, 245, 205] := by
  refine NbrCert.mk'
    (!![⟨1/4, 1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩])
    (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩])
    (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩]) goodY24 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert25 : NbrCert [125, 12, 69, 125] := by
  refine NbrCert.mk'
    (!![⟨1/4, 1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨3/4, 1/4⟩])
    (!![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩])
    (!![⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩;
      ⟨-2, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩]) goodY25 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert26 : NbrCert [120, 21, 120, 230] := by
  refine NbrCert.mk'
    (!![⟨3/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩])
    (!![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩])
    (!![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨0, -1⟩, ⟨-2, 0⟩, ⟨1, 0⟩, ⟨-1, -1⟩;
      ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 0⟩, ⟨1, 0⟩]) goodY26 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert27 : NbrCert [60, 217, 229, 253] := by
  refine NbrCert.mk'
    (!![⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩])
    (!![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩])
    (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩]) goodY27 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert28 : NbrCert [88, 93, 88, 246] := by
  refine NbrCert.mk'
    (!![⟨3/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩])
    (!![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩])
    (!![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨0, -1⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩]) goodY28 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert29 : NbrCert [118, 12, 244, 122] := by
  refine NbrCert.mk'
    (!![⟨1/4, 1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨3/4, 1/4⟩])
    (!![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩])
    (!![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1, 2⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-2, 0⟩]) goodY29 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert30 : NbrCert [240, 85, 240, 102] := by
  refine NbrCert.mk'
    (!![⟨1/4, -3/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, -3/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩])
    (!![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩])
    (!![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩;
      ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨1, 0⟩]) goodY30 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert31 : NbrCert [85, 77, 195, 255] := by
  refine NbrCert.mk'
    (!![⟨0, -1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, -1/2⟩;
      ⟨1/2, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 0⟩;
      ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨0, -1/2⟩;
      ⟨-1/2, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, 0⟩])
    (!![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩])
    (!![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨0, 0⟩, ⟨-2, -1⟩, ⟨0, 0⟩, ⟨-1, -2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩;
      ⟨-1, 0⟩, ⟨1, -1⟩, ⟨-1, 0⟩, ⟨1, 0⟩]) goodY31 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert32 : NbrCert [240, 181, 240, 118] := by
  refine NbrCert.mk'
    (!![⟨1/4, -3/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -3/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩])
    (!![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩])
    (!![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩, ⟨-1, -1⟩;
      ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩;
      ⟨0, -1⟩, ⟨0, -2⟩, ⟨0, 0⟩, ⟨1, 0⟩]) goodY32 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert33 : NbrCert [206, 48, 17, 3] := by
  refine NbrCert.mk'
    (!![⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, -1/2⟩, ⟨0, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, -1/2⟩, ⟨0, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩])
    (!![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩])
    (!![⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨-1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, 0⟩]) goodY33 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert34 : NbrCert [252, 51, 18, 3] := by
  refine NbrCert.mk'
    (!![⟨0, -1/2⟩, ⟨1/2, 0⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, -1/2⟩, ⟨-1/2, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, -1/2⟩, ⟨-1/2, 0⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, -1/2⟩, ⟨1/2, 0⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩])
    (!![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩])
    (!![⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩]) goodY34 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert35 : NbrCert [82, 77, 125, 243] := by
  refine NbrCert.mk'
    (!![⟨0, -1/2⟩, ⟨0, 0⟩, ⟨0, -1/2⟩, ⟨1/2, -1/2⟩;
      ⟨1/2, 0⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 0⟩, ⟨0, 0⟩;
      ⟨-1/2, 0⟩, ⟨1/2, -1/2⟩, ⟨1/2, 0⟩, ⟨0, 0⟩;
      ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨0, -1/2⟩, ⟨-1/2, 1/2⟩])
    (!![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩])
    (!![⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨-1, 0⟩, ⟨1, -1⟩, ⟨-2, 0⟩, ⟨1, 0⟩;
      ⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨-1, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩]) goodY35 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

end TwoLevel.Bounded
