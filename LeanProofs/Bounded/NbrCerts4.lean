import LeanProofs.Bounded.NbrCert

/-! # Neighbour certificates, part 4 -/

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix Codes

theorem cert36 : NbrCert [63, 98, 145, 48] := by
  refine NbrCert.mk'
    (!![⟨1/2, -1/2⟩, ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 0⟩;
      ⟨0, 0⟩, ⟨0, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 0⟩;
      ⟨0, 0⟩, ⟨0, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 0⟩;
      ⟨1/2, -1/2⟩, ⟨0, 1/2⟩, ⟨0, 0⟩, ⟨1/2, 0⟩])
    (!![⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩])
    (!![⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨2, -1⟩, ⟨-1, 1⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨-1, 0⟩, ⟨-1, 2⟩, ⟨0, -2⟩, ⟨-1, 0⟩]) goodY36 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert37 : NbrCert [47, 3, 241, 51] := by
  refine NbrCert.mk'
    (!![⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, 1/2⟩, ⟨1/2, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 1/2⟩, ⟨1/2, 0⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩])
    (!![⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩])
    (!![⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨-1, 0⟩, ⟨2, 0⟩, ⟨-1, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨-1, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩]) goodY37 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert38 : NbrCert [239, 178, 65, 48] := by
  refine NbrCert.mk'
    (!![⟨1/2, -1/2⟩, ⟨0, 1/2⟩, ⟨0, 0⟩, ⟨1/2, 0⟩;
      ⟨0, 0⟩, ⟨1/2, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 1/2⟩;
      ⟨0, 0⟩, ⟨1/2, 0⟩, ⟨-1/2, -1/2⟩, ⟨0, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 0⟩])
    (!![⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩])
    (!![⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨-1, -2⟩, ⟨1, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩, ⟨-1, 0⟩]) goodY38 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert39 : NbrCert [204, 204, 145, 218] := by
  refine NbrCert.mk'
    (!![⟨-1/4, -1/4⟩, ⟨3/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -3/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -3/4⟩])
    (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩])
    (!![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, -2⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, -1⟩]) goodY39 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert40 : NbrCert [130, 65, 39, 90] := by
  refine NbrCert.mk'
    (!![⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, -3/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, -3/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, -1/4⟩;
      ⟨3/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩])
    (!![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩])
    (!![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩;
      ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨-1, -2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩;
      ⟨-1, -1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨1, 0⟩]) goodY40 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert41 : NbrCert [102, 9, 15, 102] := by
  refine NbrCert.mk'
    (!![⟨1/4, -3/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨3/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨-1/4, -3/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩])
    (!![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩])
    (!![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩;
      ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, -2⟩, ⟨-1, -1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩;
      ⟨-1, -1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨1, 0⟩]) goodY41 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert42 : NbrCert [252, 109, 145, 250] := by
  refine NbrCert.mk'
    (!![⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, -1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -3/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, -3/4⟩])
    (!![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩])
    (!![⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨0, -2⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩]) goodY42 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert43 : NbrCert [240, 41, 240, 118] := by
  refine NbrCert.mk'
    (!![⟨1/4, -3/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, 3/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨3/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩])
    (!![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩])
    (!![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩;
      ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩;
      ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨1, 0⟩]) goodY43 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert44 : NbrCert [51, 51, 151, 134] := by
  refine NbrCert.mk'
    (!![⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, -1/4⟩;
      ⟨1/4, -3/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, -1/4⟩;
      ⟨1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, -3/4⟩, ⟨1/4, -1/4⟩;
      ⟨1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨-1/4, 1/4⟩])
    (!![⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩])
    (!![⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨-1, -1⟩, ⟨0, 1⟩, ⟨-1, 0⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨0, -1⟩]) goodY44 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem cert45 : NbrCert [204, 204, 238, 90] := by
  refine NbrCert.mk'
    (!![⟨1/4, -3/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩;
      ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, 3/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨3/4, -1/4⟩, ⟨-1/4, -1/4⟩])
    (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩])
    (!![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨0, -2⟩, ⟨0, 0⟩, ⟨-1, -2⟩, ⟨1, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨-1, -1⟩, ⟨1, 0⟩, ⟨-1, 0⟩]) goodY45 ?_ ?_ ?_ ?_
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sM, eB, piG] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

end TwoLevel.Bounded
