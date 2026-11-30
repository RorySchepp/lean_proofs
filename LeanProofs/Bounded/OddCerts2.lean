import LeanProofs.Bounded.OddCert

/-! # Odd neighbour certificates, part 2 -/

set_option linter.style.longLine false

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix Codes

theorem ocert27 : OddCert [25, 214, 92, 147] := by
  refine ⟨[og19, og9, og0], !![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩],
    !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩],
    by simp [isGt_og19, isGt_og9, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og19 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og19] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og9 =
        !![⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, -2⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 0⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨2, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-2, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og9] <;> norm_num
    rw [h2]
    have h3 : (!![⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, -2⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 0⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨2, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-2, 1⟩]) * og0 =
        !![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨2, -1⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨2, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨0, 2⟩, ⟨-1, 1⟩, ⟨1, 0⟩, ⟨-2, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert28 : OddCert [182, 137, 25, 233] := by
  refine ⟨[og13, og8, og30, og0], !![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩],
    !![⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨-1, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩],
    by simp [isGt_og13, isGt_og8, isGt_og30, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og13 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, 1⟩, ⟨-1, 1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨-3, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og13] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, 1⟩, ⟨-1, 1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨-3, 0⟩]) * og8 =
        !![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-2, 0⟩, ⟨-1, 1⟩, ⟨-1, 1⟩, ⟨0, 2⟩;
      ⟨-1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨2, -1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og8] <;> norm_num
    rw [h2]
    have h3 : (!![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-2, 0⟩, ⟨-1, 1⟩, ⟨-1, 1⟩, ⟨0, 2⟩;
      ⟨-1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨2, -1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨-2, -1⟩]) * og30 =
        !![⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨-2, 0⟩, ⟨-1, 1⟩, ⟨-2, 1⟩, ⟨0, 1⟩;
      ⟨-1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨2, -1⟩, ⟨0, -1⟩, ⟨0, -2⟩, ⟨-1, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og30] <;> norm_num
    rw [h3]
    have h4 : (!![⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨-2, 0⟩, ⟨-1, 1⟩, ⟨-2, 1⟩, ⟨0, 1⟩;
      ⟨-1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨2, -1⟩, ⟨0, -1⟩, ⟨0, -2⟩, ⟨-1, -1⟩]) * og0 =
        !![⟨0, -1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨-1, -2⟩, ⟨0, -1⟩, ⟨-2, 1⟩, ⟨0, 1⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨2, 1⟩, ⟨0, 1⟩, ⟨0, -2⟩, ⟨-1, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h4]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert29 : OddCert [234, 37, 108, 163] := by
  refine ⟨[og18, og8, og0], !![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩],
    !![⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩],
    by simp [isGt_og18, isGt_og8, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og18 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og18] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og8 =
        !![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨0, 2⟩;
      ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨2, -1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og8] <;> norm_num
    rw [h2]
    have h3 : (!![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨0, 2⟩;
      ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨2, -1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-2, -1⟩]) * og0 =
        !![⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, -1⟩, ⟨1, -2⟩, ⟨-1, -1⟩, ⟨0, 2⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert30 : OddCert [234, 37, 133, 117] := by
  refine ⟨[og18, og8, og30, og0], !![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩],
    !![⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨-1, 1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨-1, -1⟩],
    by simp [isGt_og18, isGt_og8, isGt_og30, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og18 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og18] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og8 =
        !![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨0, 2⟩;
      ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨2, -1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og8] <;> norm_num
    rw [h2]
    have h3 : (!![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨0, 2⟩;
      ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨2, -1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-2, -1⟩]) * og30 =
        !![⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨-1, 2⟩;
      ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨2, -1⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og30] <;> norm_num
    rw [h3]
    have h4 : (!![⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨-1, 2⟩;
      ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨2, -1⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, -2⟩]) * og0 =
        !![⟨0, -1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨0, -1⟩, ⟨1, -2⟩, ⟨-1, 0⟩, ⟨-1, 2⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨1, 1⟩, ⟨0, 2⟩, ⟨0, -1⟩, ⟨-1, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h4]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert31 : OddCert [64, 156, 172, 112] := by
  refine ⟨[og12], !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩],
    !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩],
    by simp [isGt_og12], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og12 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨-3, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og12] <;> norm_num
    rw [h1]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert32 : OddCert [147, 76, 124, 163] := by
  refine ⟨[og8], !![⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩],
    !![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩;
      ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩],
    by simp [isGt_og8], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og8 =
        !![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨0, 2⟩;
      ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨2, -1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og8] <;> norm_num
    rw [h1]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert33 : OddCert [225, 226, 32, 35] := by
  refine ⟨[og14, og10, og0], !![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    !![⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩],
    by simp [isGt_og14, isGt_og10, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og14 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 0⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-3, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og14] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 0⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-3, 0⟩]) * og10 =
        !![⟨-1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 2⟩, ⟨0, -2⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨-1, -1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-2, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og10] <;> norm_num
    rw [h2]
    have h3 : (!![⟨-1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 2⟩, ⟨0, -2⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨-1, -1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-2, -2⟩]) * og0 =
        !![⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 2⟩, ⟨0, -2⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨-1, -1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-2, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert34 : OddCert [25, 26, 212, 215] := by
  refine ⟨[og23, og7, og0], !![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩],
    !![⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, -1⟩, ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩],
    by simp [isGt_og23, isGt_og7, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og23 =
        !![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-3, 0⟩, ⟨-1, -1⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨2, -2⟩, ⟨1, 0⟩, ⟨-1, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og23] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-3, 0⟩, ⟨-1, -1⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨2, -2⟩, ⟨1, 0⟩, ⟨-1, 1⟩]) * og7 =
        !![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨-3, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨2, -2⟩, ⟨1, -1⟩, ⟨-1, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og7] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨-3, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨2, -2⟩, ⟨1, -1⟩, ⟨-1, 1⟩]) * og0 =
        !![⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨2, -1⟩, ⟨-2, -1⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨0, 2⟩, ⟨2, 0⟩, ⟨1, -1⟩, ⟨-1, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert35 : OddCert [189, 78, 208, 35] := by
  refine ⟨[og15, og10, og0], !![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩],
    !![⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩],
    by simp [isGt_og15, isGt_og10, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og15 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-3, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og15] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-3, 0⟩]) * og10 =
        !![⟨-1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 2⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 2⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-2, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og10] <;> norm_num
    rw [h2]
    have h3 : (!![⟨-1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 2⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 2⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-2, -2⟩]) * og0 =
        !![⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨-2, 0⟩, ⟨0, 2⟩;
      ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨1, 0⟩, ⟨1, -1⟩, ⟨-2, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert36 : OddCert [157, 94, 224, 35] := by
  refine ⟨[og16, og10, og0], !![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩],
    !![⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩],
    by simp [isGt_og16, isGt_og10, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og16 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -2⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨-3, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og16] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -2⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨-3, 0⟩]) * og10 =
        !![⟨-1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 2⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨-2, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og10] <;> norm_num
    rw [h2]
    have h3 : (!![⟨-1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 2⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨-2, -2⟩]) * og0 =
        !![⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨0, -2⟩, ⟨0, 2⟩;
      ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨-2, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert37 : OddCert [66, 177, 32, 211] := by
  refine ⟨[og14, og11, og0], !![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩],
    !![⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩],
    by simp [isGt_og14, isGt_og11, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og14 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 0⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-3, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og14] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 0⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-3, 0⟩]) * og11 =
        !![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨-2, 0⟩, ⟨0, -2⟩, ⟨0, 0⟩, ⟨2, 0⟩;
      ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨2, -2⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og11] <;> norm_num
    rw [h2]
    have h3 : (!![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨-2, 0⟩, ⟨0, -2⟩, ⟨0, 0⟩, ⟨2, 0⟩;
      ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨2, -2⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩]) * og0 =
        !![⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨2, -2⟩, ⟨0, 0⟩, ⟨2, 0⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨-1, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert38 : OddCert [162, 97, 16, 211] := by
  refine ⟨[og17, og11, og0], !![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩],
    !![⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩],
    by simp [isGt_og17, isGt_og11, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og17 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-3, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og17] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-3, 0⟩]) * og11 =
        !![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨-2, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩;
      ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨2, -2⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og11] <;> norm_num
    rw [h2]
    have h3 : (!![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨-2, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩;
      ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨2, -2⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩]) * og0 =
        !![⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, -2⟩, ⟨0, -2⟩, ⟨0, 0⟩, ⟨2, 0⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨2, 1⟩, ⟨1, 2⟩, ⟨0, 0⟩, ⟨-1, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert39 : OddCert [94, 132, 97, 187] := by
  refine ⟨[og29, og1, og4], !![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩],
    !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨-1, 0⟩],
    by simp [isGt_og29, isGt_og1, isGt_og4], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og29 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -2⟩, ⟨2, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 1⟩, ⟨-2, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og29] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -2⟩, ⟨2, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 1⟩, ⟨-2, 1⟩]) * og1 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, -2⟩, ⟨2, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨2, 1⟩, ⟨-2, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og1] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, -2⟩, ⟨2, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨2, 1⟩, ⟨-2, 1⟩]) * og4 =
        !![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨-1, 0⟩, ⟨0, -2⟩, ⟨2, 1⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 2⟩, ⟨-2, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert40 : OddCert [81, 136, 110, 183] := by
  refine ⟨[og28, og0, og4], !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩],
    !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨-1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩],
    by simp [isGt_og28, isGt_og0, isGt_og4], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og28 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-2, -1⟩, ⟨1, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, -1⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og28] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-2, -1⟩, ⟨1, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, -1⟩, ⟨-2, -1⟩]) * og0 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨-2, -1⟩, ⟨1, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, -1⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨-2, -1⟩, ⟨1, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, -1⟩, ⟨-2, -1⟩]) * og4 =
        !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 1⟩;
      ⟨2, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨1, 2⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨-1, 2⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert41 : OddCert [81, 233, 110, 37] := by
  refine ⟨[og28, og0, og22, og4], !![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩],
    !![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩],
    by simp [isGt_og28, isGt_og0, isGt_og22, isGt_og4], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og28 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-2, -1⟩, ⟨1, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, -1⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og28] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-2, -1⟩, ⟨1, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, -1⟩, ⟨-2, -1⟩]) * og0 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨-2, -1⟩, ⟨1, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, -1⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨-2, -1⟩, ⟨1, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, -1⟩, ⟨-2, -1⟩]) * og22 =
        !![⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨-2, -1⟩, ⟨-1, 2⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨-1, -1⟩, ⟨2, -1⟩, ⟨0, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og22] <;> norm_num
    rw [h3]
    have h4 : (!![⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨-2, -1⟩, ⟨-1, 2⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨-1, -1⟩, ⟨2, -1⟩, ⟨0, -2⟩]) * og4 =
        !![⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨2, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩, ⟨-1, 2⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨-1, 2⟩, ⟨-1, -1⟩, ⟨1, 0⟩, ⟨0, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h4]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert42 : OddCert [37, 132, 214, 119] := by
  refine ⟨[og34, og1, og4], !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩],
    !![⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨-1, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨-1, -1⟩],
    by simp [isGt_og34, isGt_og1, isGt_og4], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og34 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨2, -1⟩, ⟨-1, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 2⟩, ⟨-1, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og34] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨2, -1⟩, ⟨-1, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 2⟩, ⟨-1, -2⟩]) * og1 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩;
      ⟨0, 1⟩, ⟨-1, 0⟩, ⟨2, -1⟩, ⟨-1, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨-1, 2⟩, ⟨-1, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og1] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩;
      ⟨0, 1⟩, ⟨-1, 0⟩, ⟨2, -1⟩, ⟨-1, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨-1, 2⟩, ⟨-1, -2⟩]) * og4 =
        !![⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, 1⟩;
      ⟨-1, 2⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 2⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 1⟩;
      ⟨0, -2⟩, ⟨0, -1⟩, ⟨-1, 1⟩, ⟨-1, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert43 : OddCert [234, 146, 25, 94] := by
  refine ⟨[og35, og0, og22, og4], !![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩],
    !![⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩],
    by simp [isGt_og35, isGt_og0, isGt_og22, isGt_og4], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og35 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 2⟩, ⟨2, -1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, -1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, -2⟩, ⟨-1, 2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og35] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 2⟩, ⟨2, -1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, -1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, -2⟩, ⟨-1, 2⟩]) * og0 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, 2⟩, ⟨2, -1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, -1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨-1, -2⟩, ⟨-1, 2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, 2⟩, ⟨2, -1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, -1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨-1, -2⟩, ⟨-1, 2⟩]) * og22 =
        !![⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, 1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨2, 0⟩, ⟨-1, 2⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 1⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨-2, 1⟩, ⟨-1, -2⟩, ⟨-1, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og22] <;> norm_num
    rw [h3]
    have h4 : (!![⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, 1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨2, 0⟩, ⟨-1, 2⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 1⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨-2, 1⟩, ⟨-1, -2⟩, ⟨-1, 0⟩]) * og4 =
        !![⟨0, -1⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨2, 0⟩, ⟨-2, 1⟩, ⟨1, 1⟩;
      ⟨0, -1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨-2, 1⟩, ⟨0, -2⟩, ⟨-1, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h4]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert44 : OddCert [234, 136, 25, 123] := by
  refine ⟨[og35, og0, og4], !![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩],
    !![⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, -1⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 1⟩],
    by simp [isGt_og35, isGt_og0, isGt_og4], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og35 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 2⟩, ⟨2, -1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, -1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, -2⟩, ⟨-1, 2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og35] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 2⟩, ⟨2, -1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, -1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, -2⟩, ⟨-1, 2⟩]) * og0 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, 2⟩, ⟨2, -1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, -1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨-1, -2⟩, ⟨-1, 2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, 2⟩, ⟨2, -1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, -1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨-1, -2⟩, ⟨-1, 2⟩]) * og4 =
        !![⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨-2, 1⟩, ⟨2, -1⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, -1⟩;
      ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, -2⟩, ⟨-1, 2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert45 : OddCert [189, 78, 81, 97] := by
  refine ⟨[og15, og10, og30, og0], !![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩],
    !![⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩],
    by simp [isGt_og15, isGt_og10, isGt_og30, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og15 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-3, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og15] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-3, 0⟩]) * og10 =
        !![⟨-1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 2⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 2⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-2, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og10] <;> norm_num
    rw [h2]
    have h3 : (!![⟨-1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 2⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 2⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-2, -2⟩]) * og30 =
        !![⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨0, 2⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 2⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, -2⟩, ⟨-1, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og30] <;> norm_num
    rw [h3]
    have h4 : (!![⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨0, 2⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 2⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, -2⟩, ⟨-1, -2⟩]) * og0 =
        !![⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨-2, 0⟩, ⟨0, 2⟩;
      ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨1, 0⟩, ⟨1, -2⟩, ⟨-1, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h4]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert46 : OddCert [157, 94, 129, 177] := by
  refine ⟨[og16, og10, og30, og0], !![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩],
    !![⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -2⟩],
    by simp [isGt_og16, isGt_og10, isGt_og30, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og16 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -2⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨-3, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og16] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -2⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨-3, 0⟩]) * og10 =
        !![⟨-1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 2⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨-2, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og10] <;> norm_num
    rw [h2]
    have h3 : (!![⟨-1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 2⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨-2, -2⟩]) * og30 =
        !![⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 2⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -3⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og30] <;> norm_num
    rw [h3]
    have h4 : (!![⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 2⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -3⟩]) * og0 =
        !![⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-2, 2⟩;
      ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, -1⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, -3⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h4]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert47 : OddCert [227, 224, 32, 35] := by
  refine ⟨[og14, og10], !![⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    !![⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩],
    by simp [isGt_og14, isGt_og10], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og14 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 0⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-3, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og14] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 0⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-3, 0⟩]) * og10 =
        !![⟨-1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 2⟩, ⟨0, -2⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨-1, -1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-2, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og10] <;> norm_num
    rw [h2]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert48 : OddCert [234, 233, 38, 37] := by
  refine ⟨[og22, og6, og28, og0], !![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    !![⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 0⟩, ⟨0, -1⟩],
    by simp [isGt_og22, isGt_og6, isGt_og28, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og22 =
        !![⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩, ⟨0, 3⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨-1, -1⟩, ⟨1, 0⟩, ⟨-2, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og22] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩, ⟨0, 3⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨-1, -1⟩, ⟨1, 0⟩, ⟨-2, -2⟩]) * og6 =
        !![⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 3⟩;
      ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-2, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og6] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 3⟩;
      ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-2, -2⟩]) * og28 =
        !![⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨0, -1⟩, ⟨0, 1⟩, ⟨-1, -2⟩, ⟨-1, 2⟩;
      ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨-1, -1⟩, ⟨2, 0⟩, ⟨0, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og28] <;> norm_num
    rw [h3]
    have h4 : (!![⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨0, -1⟩, ⟨0, 1⟩, ⟨-1, -2⟩, ⟨-1, 2⟩;
      ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨-1, -1⟩, ⟨2, 0⟩, ⟨0, -2⟩]) * og0 =
        !![⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨0, -1⟩, ⟨0, 1⟩, ⟨-1, -2⟩, ⟨-1, 2⟩;
      ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨-1, -1⟩, ⟨2, 0⟩, ⟨0, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h4]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert49 : OddCert [132, 136, 124, 112] := by
  refine ⟨[og0], !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩],
    !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩],
    by simp [isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og0 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨-3, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h1]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert50 : OddCert [186, 129, 121, 141] := by
  refine ⟨[og32, og2, og22, og4], !![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩],
    !![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, 1⟩, ⟨0, -1⟩],
    by simp [isGt_og32, isGt_og2, isGt_og22, isGt_og4], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og32 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, -3⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 2⟩, ⟨-1, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og32] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, -3⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 2⟩, ⟨-1, -1⟩]) * og2 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, -3⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨2, 2⟩, ⟨-1, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og2] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, -3⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨2, 2⟩, ⟨-1, -1⟩]) * og22 =
        !![⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, -1⟩, ⟨-1, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, -3⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨0, -1⟩, ⟨2, 2⟩, ⟨0, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og22] <;> norm_num
    rw [h3]
    have h4 : (!![⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, -1⟩, ⟨-1, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, -3⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨0, -1⟩, ⟨2, 2⟩, ⟨0, -1⟩]) * og4 =
        !![⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩;
      ⟨2, 1⟩, ⟨0, 0⟩, ⟨2, -1⟩, ⟨-1, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩;
      ⟨-2, 1⟩, ⟨0, -1⟩, ⟨-1, 2⟩, ⟨0, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h4]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert51 : OddCert [50, 196, 61, 203] := by
  refine ⟨[og32, og3, og4], !![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩],
    !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨1, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨-1, -1⟩],
    by simp [isGt_og32, isGt_og3, isGt_og4], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og32 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, -3⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 2⟩, ⟨-1, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og32] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, -3⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 2⟩, ⟨-1, -1⟩]) * og3 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, -3⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨2, 2⟩, ⟨-1, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og3] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, -3⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨2, 2⟩, ⟨-1, -1⟩]) * og4 =
        !![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 1⟩;
      ⟨2, 2⟩, ⟨-1, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩;
      ⟨-2, 0⟩, ⟨1, -1⟩, ⟨0, 2⟩, ⟨-1, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert52 : OddCert [64, 76, 187, 183] := by
  refine ⟨[og28], !![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩],
    !![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 0⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, -1⟩],
    by simp [isGt_og28], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og28 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-2, -1⟩, ⟨1, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, -1⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og28] <;> norm_num
    rw [h1]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert53 : OddCert [177, 70, 126, 74] := by
  refine ⟨[og31, og2, og22, og4], !![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩],
    !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩],
    by simp [isGt_og31, isGt_og2, isGt_og22, isGt_og4], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og31 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-3, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, -2⟩, ⟨-1, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og31] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-3, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, -2⟩, ⟨-1, 1⟩]) * og2 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨-3, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨2, -2⟩, ⟨-1, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og2] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨-3, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨2, -2⟩, ⟨-1, 1⟩]) * og22 =
        !![⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨1, 0⟩, ⟨-3, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨-1, 0⟩, ⟨2, -2⟩, ⟨-1, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og22] <;> norm_num
    rw [h3]
    have h4 : (!![⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨1, 0⟩, ⟨-3, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨-1, 0⟩, ⟨2, -2⟩, ⟨-1, 0⟩]) * og4 =
        !![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨2, -2⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩;
      ⟨0, 3⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h4]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

end TwoLevel.Bounded
