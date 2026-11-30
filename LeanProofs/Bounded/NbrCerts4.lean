import LeanProofs.Bounded.NbrCert

/-! # Neighbour certificates, part 4 -/

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix Codes

def nbrY36 : Mat 4 :=
  !![⟨1/2, -1/2⟩, ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 0⟩;
      ⟨0, 0⟩, ⟨0, -1/2⟩, ⟨1/2, 1/2⟩, ⟨1/2, 0⟩;
      ⟨0, 0⟩, ⟨0, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨1/2, 0⟩;
      ⟨1/2, -1/2⟩, ⟨0, 1/2⟩, ⟨0, 0⟩, ⟨1/2, 0⟩]

theorem cert36 : NbrCertY [63, 98, 145, 48] nbrY36 := by
  refine NbrCertY.mk'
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

def nbrY37 : Mat 4 :=
  !![⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, 1/2⟩, ⟨1/2, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 1/2⟩, ⟨1/2, 0⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨1/2, 0⟩, ⟨0, 1/2⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩]

theorem cert37 : NbrCertY [47, 3, 241, 51] nbrY37 := by
  refine NbrCertY.mk'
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

def nbrY38 : Mat 4 :=
  !![⟨1/2, -1/2⟩, ⟨0, 1/2⟩, ⟨0, 0⟩, ⟨1/2, 0⟩;
      ⟨0, 0⟩, ⟨1/2, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 1/2⟩;
      ⟨0, 0⟩, ⟨1/2, 0⟩, ⟨-1/2, -1/2⟩, ⟨0, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 0⟩]

theorem cert38 : NbrCertY [239, 178, 65, 48] nbrY38 := by
  refine NbrCertY.mk'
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

def nbrY39 : Mat 4 :=
  !![⟨-1/4, -1/4⟩, ⟨3/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -3/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -3/4⟩]

theorem cert39 : NbrCertY [204, 204, 145, 218] nbrY39 := by
  refine NbrCertY.mk'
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

def nbrY40 : Mat 4 :=
  !![⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, -3/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, -3/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, -1/4⟩;
      ⟨3/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩]

theorem cert40 : NbrCertY [130, 65, 39, 90] nbrY40 := by
  refine NbrCertY.mk'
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

def nbrY41 : Mat 4 :=
  !![⟨1/4, -3/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨3/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨-1/4, -3/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩]

theorem cert41 : NbrCertY [102, 9, 15, 102] nbrY41 := by
  refine NbrCertY.mk'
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

def nbrY42 : Mat 4 :=
  !![⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, -1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -3/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, -3/4⟩]

theorem cert42 : NbrCertY [252, 109, 145, 250] nbrY42 := by
  refine NbrCertY.mk'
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

def nbrY43 : Mat 4 :=
  !![⟨1/4, -3/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, 3/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨3/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩]

theorem cert43 : NbrCertY [240, 41, 240, 118] nbrY43 := by
  refine NbrCertY.mk'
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

def nbrY44 : Mat 4 :=
  !![⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, -1/4⟩;
      ⟨1/4, -3/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, -1/4⟩;
      ⟨1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, -3/4⟩, ⟨1/4, -1/4⟩;
      ⟨1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨-1/4, 1/4⟩]

theorem cert44 : NbrCertY [51, 51, 151, 134] nbrY44 := by
  refine NbrCertY.mk'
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

def nbrY45 : Mat 4 :=
  !![⟨1/4, -3/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩;
      ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, 3/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨3/4, -1/4⟩, ⟨-1/4, -1/4⟩]

theorem cert45 : NbrCertY [204, 204, 238, 90] nbrY45 := by
  refine NbrCertY.mk'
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
