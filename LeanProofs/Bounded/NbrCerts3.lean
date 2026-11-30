import LeanProofs.Bounded.NbrCert

/-! # Neighbour certificates, part 3 -/

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix Codes

def nbrY24 : Mat 4 :=
  !![⟨1/4, 1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩]

theorem cert24 : NbrCertY [12, 12, 245, 205] nbrY24 := by
  refine NbrCertY.mk'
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

def nbrY25 : Mat 4 :=
  !![⟨1/4, 1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨3/4, 1/4⟩]

theorem cert25 : NbrCertY [125, 12, 69, 125] nbrY25 := by
  refine NbrCertY.mk'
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

def nbrY26 : Mat 4 :=
  !![⟨3/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩]

theorem cert26 : NbrCertY [120, 21, 120, 230] nbrY26 := by
  refine NbrCertY.mk'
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

def nbrY27 : Mat 4 :=
  !![⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩]

theorem cert27 : NbrCertY [60, 217, 229, 253] nbrY27 := by
  refine NbrCertY.mk'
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

def nbrY28 : Mat 4 :=
  !![⟨3/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩]

theorem cert28 : NbrCertY [88, 93, 88, 246] nbrY28 := by
  refine NbrCertY.mk'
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

def nbrY29 : Mat 4 :=
  !![⟨1/4, 1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨3/4, 1/4⟩]

theorem cert29 : NbrCertY [118, 12, 244, 122] nbrY29 := by
  refine NbrCertY.mk'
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

def nbrY30 : Mat 4 :=
  !![⟨1/4, -3/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, -3/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩]

theorem cert30 : NbrCertY [240, 85, 240, 102] nbrY30 := by
  refine NbrCertY.mk'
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

def nbrY31 : Mat 4 :=
  !![⟨0, -1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, -1/2⟩;
      ⟨1/2, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 0⟩;
      ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨0, -1/2⟩;
      ⟨-1/2, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, 0⟩]

theorem cert31 : NbrCertY [85, 77, 195, 255] nbrY31 := by
  refine NbrCertY.mk'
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

def nbrY32 : Mat 4 :=
  !![⟨1/4, -3/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -3/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩]

theorem cert32 : NbrCertY [240, 181, 240, 118] nbrY32 := by
  refine NbrCertY.mk'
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

def nbrY33 : Mat 4 :=
  !![⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, -1/2⟩, ⟨0, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, -1/2⟩, ⟨0, 1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩]

theorem cert33 : NbrCertY [206, 48, 17, 3] nbrY33 := by
  refine NbrCertY.mk'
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

def nbrY34 : Mat 4 :=
  !![⟨0, -1/2⟩, ⟨1/2, 0⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, -1/2⟩, ⟨-1/2, 0⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, -1/2⟩, ⟨-1/2, 0⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, -1/2⟩, ⟨1/2, 0⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩]

theorem cert34 : NbrCertY [252, 51, 18, 3] nbrY34 := by
  refine NbrCertY.mk'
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

def nbrY35 : Mat 4 :=
  !![⟨0, -1/2⟩, ⟨0, 0⟩, ⟨0, -1/2⟩, ⟨1/2, -1/2⟩;
      ⟨1/2, 0⟩, ⟨1/2, -1/2⟩, ⟨-1/2, 0⟩, ⟨0, 0⟩;
      ⟨-1/2, 0⟩, ⟨1/2, -1/2⟩, ⟨1/2, 0⟩, ⟨0, 0⟩;
      ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨0, -1/2⟩, ⟨-1/2, 1/2⟩]

theorem cert35 : NbrCertY [82, 77, 125, 243] nbrY35 := by
  refine NbrCertY.mk'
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
