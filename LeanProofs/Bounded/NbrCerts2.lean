import LeanProofs.Bounded.NbrCert

/-! # Neighbour certificates, part 2 -/

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix Codes

def nbrY12 : Mat 4 :=
  !![⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨1/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨3/4, 1/4⟩]

theorem cert12 : NbrCertY [178, 12, 48, 178] nbrY12 := by
  refine NbrCertY.mk'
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

def nbrY13 : Mat 4 :=
  !![⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩]

theorem cert13 : NbrCertY [60, 217, 229, 21] nbrY13 := by
  refine NbrCertY.mk'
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

def nbrY14 : Mat 4 :=
  !![⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩]

theorem cert14 : NbrCertY [12, 12, 245, 5] nbrY14 := by
  refine NbrCertY.mk'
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

def nbrY15 : Mat 4 :=
  !![⟨1/2, 1/2⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1/2, 1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem cert15 : NbrCertY [15, 12, 244, 204] nbrY15 := by
  refine NbrCertY.mk'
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

def nbrY16 : Mat 4 :=
  !![⟨1/4, -1/4⟩, ⟨3/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨3/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩]

theorem cert16 : NbrCertY [184, 153, 33, 85] nbrY16 := by
  refine NbrCertY.mk'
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

def nbrY17 : Mat 4 :=
  !![⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨1/2, 1/2⟩;
      ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨-1/2, -1/2⟩]

theorem cert17 : NbrCertY [39, 3, 195, 60] nbrY17 := by
  refine NbrCertY.mk'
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

def nbrY18 : Mat 4 :=
  !![⟨1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, -1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨3/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, -1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩]

theorem cert18 : NbrCertY [152, 152, 33, 69] nbrY18 := by
  refine NbrCertY.mk'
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

def nbrY19 : Mat 4 :=
  !![⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1/2, -1/2⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩, ⟨0, 0⟩;
      ⟨1/2, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1/2, 1/2⟩]

theorem cert19 : NbrCertY [44, 3, 240, 48] nbrY19 := by
  refine NbrCertY.mk'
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

def nbrY20 : Mat 4 :=
  !![⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, -1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨3/4, -1/4⟩, ⟨1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, 1/4⟩]

theorem cert20 : NbrCertY [175, 250, 85, 85] nbrY20 := by
  refine NbrCertY.mk'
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

def nbrY21 : Mat 4 :=
  !![⟨1/4, -1/4⟩, ⟨-1/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨3/4, -1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨3/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨1/4, -1/4⟩, ⟨-1/4, 1/4⟩]

theorem cert21 : NbrCertY [159, 159, 69, 69] nbrY21 := by
  refine NbrCertY.mk'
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

def nbrY22 : Mat 4 :=
  !![⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨-3/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-3/4, 1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩]

theorem cert22 : NbrCertY [63, 219, 231, 21] nbrY22 := by
  refine NbrCertY.mk'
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

def nbrY23 : Mat 4 :=
  !![⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, 1/4⟩, ⟨3/4, 1/4⟩, ⟨-1/4, 1/4⟩, ⟨-1/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨1/4, 1/4⟩, ⟨-3/4, 1/4⟩;
      ⟨-1/4, -1/4⟩, ⟨-1/4, -1/4⟩, ⟨-3/4, 1/4⟩, ⟨1/4, 1/4⟩]

theorem cert23 : NbrCertY [15, 12, 247, 5] nbrY23 := by
  refine NbrCertY.mk'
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
