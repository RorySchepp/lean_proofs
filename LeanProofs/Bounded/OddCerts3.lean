import LeanProofs.Bounded.OddCert

/-! # Odd neighbour certificates, part 3 -/

set_option linter.style.longLine false

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix Codes

theorem ocert54 : OddCert [202, 61, 201, 49] := by
  refine ⟨[og30, og2, og22, og4], !![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩],
    !![⟨0, -1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨0, -1⟩],
    by simp [isGt_og30, isGt_og2, isGt_og22, isGt_og4], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og30 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩, ⟨0, 3⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨-2, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og30] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩, ⟨0, 3⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨-2, -2⟩]) * og2 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨-1, 1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, 3⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-2, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og2] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨-1, 1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, 3⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-2, -2⟩]) * og22 =
        !![⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 1⟩, ⟨-1, 0⟩;
      ⟨0, -1⟩, ⟨-1, 1⟩, ⟨0, 1⟩, ⟨-2, 2⟩;
      ⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨1, 1⟩, ⟨0, -2⟩, ⟨-1, -1⟩, ⟨0, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og22] <;> norm_num
    rw [h3]
    have h4 : (!![⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 1⟩, ⟨-1, 0⟩;
      ⟨0, -1⟩, ⟨-1, 1⟩, ⟨0, 1⟩, ⟨-2, 2⟩;
      ⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨1, 1⟩, ⟨0, -2⟩, ⟨-1, -1⟩, ⟨0, -2⟩]) * og4 =
        !![⟨0, -1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨0, -1⟩, ⟨-1, 1⟩, ⟨0, 1⟩, ⟨-2, 2⟩;
      ⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨1, 1⟩, ⟨0, -2⟩, ⟨-1, -1⟩, ⟨0, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h4]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert55 : OddCert [225, 46, 168, 103] := by
  refine ⟨[og26, og4, og0], !![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩],
    !![⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩],
    by simp [isGt_og26, isGt_og4, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og26 =
        !![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨2, -1⟩, ⟨-1, -1⟩, ⟨-1, 2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨-1, 2⟩, ⟨1, 0⟩, ⟨-1, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og26] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨2, -1⟩, ⟨-1, -1⟩, ⟨-1, 2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨-1, 2⟩, ⟨1, 0⟩, ⟨-1, -2⟩]) * og4 =
        !![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨2, -1⟩, ⟨0, -1⟩, ⟨-1, 2⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨-1, 2⟩, ⟨0, 1⟩, ⟨-1, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨2, -1⟩, ⟨0, -1⟩, ⟨-1, 2⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨-1, 2⟩, ⟨0, 1⟩, ⟨-1, -2⟩]) * og0 =
        !![⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 2⟩, ⟨1, 1⟩, ⟨0, -1⟩, ⟨-1, 2⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨-1, -1⟩, ⟨-2, 0⟩, ⟨0, 1⟩, ⟨-1, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert56 : OddCert [225, 46, 133, 121] := by
  refine ⟨[og26, og4, og30, og0], !![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩],
    !![⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩],
    by simp [isGt_og26, isGt_og4, isGt_og30, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og26 =
        !![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨2, -1⟩, ⟨-1, -1⟩, ⟨-1, 2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨-1, 2⟩, ⟨1, 0⟩, ⟨-1, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og26] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨2, -1⟩, ⟨-1, -1⟩, ⟨-1, 2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨-1, 2⟩, ⟨1, 0⟩, ⟨-1, -2⟩]) * og4 =
        !![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨2, -1⟩, ⟨0, -1⟩, ⟨-1, 2⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨-1, 2⟩, ⟨0, 1⟩, ⟨-1, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨2, -1⟩, ⟨0, -1⟩, ⟨-1, 2⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨-1, 2⟩, ⟨0, 1⟩, ⟨-1, -2⟩]) * og30 =
        !![⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨2, -1⟩, ⟨-1, 0⟩, ⟨-2, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 1⟩, ⟨-1, 2⟩, ⟨0, -1⟩, ⟨1, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og30] <;> norm_num
    rw [h3]
    have h4 : (!![⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨2, -1⟩, ⟨-1, 0⟩, ⟨-2, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 1⟩, ⟨-1, 2⟩, ⟨0, -1⟩, ⟨1, -2⟩]) * og0 =
        !![⟨-1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨0, 2⟩, ⟨1, 1⟩, ⟨-1, 0⟩, ⟨-2, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-1, -1⟩, ⟨-2, 0⟩, ⟨0, -1⟩, ⟨1, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h4]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert57 : OddCert [30, 209, 148, 91] := by
  refine ⟨[og27, og5, og0], !![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩],
    !![⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨1, -1⟩;
      ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨-1, 1⟩],
    by simp [isGt_og27, isGt_og5, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og27 =
        !![⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, 2⟩, ⟨-1, -1⟩, ⟨2, -1⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨-1, -2⟩, ⟨1, 0⟩, ⟨-1, 2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og27] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, 2⟩, ⟨-1, -1⟩, ⟨2, -1⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨-1, -2⟩, ⟨1, 0⟩, ⟨-1, 2⟩]) * og5 =
        !![⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨-1, 2⟩, ⟨-1, 0⟩, ⟨2, -1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨0, -1⟩, ⟨-1, -2⟩, ⟨0, -1⟩, ⟨-1, 2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og5] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨-1, 2⟩, ⟨-1, 0⟩, ⟨2, -1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨0, -1⟩, ⟨-1, -2⟩, ⟨0, -1⟩, ⟨-1, 2⟩]) * og0 =
        !![⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨-1, -1⟩, ⟨-2, 0⟩, ⟨-1, 0⟩, ⟨2, -1⟩;
      ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨2, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩, ⟨-1, 2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert58 : OddCert [186, 137, 30, 226] := by
  refine ⟨[og21, og4, og30, og0], !![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩],
    !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩],
    by simp [isGt_og21, isGt_og4, isGt_og30, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og21 =
        !![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -2⟩, ⟨-1, -1⟩, ⟨2, 1⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨2, 1⟩, ⟨1, 0⟩, ⟨-2, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og21] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -2⟩, ⟨-1, -1⟩, ⟨2, 1⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨2, 1⟩, ⟨1, 0⟩, ⟨-2, 1⟩]) * og4 =
        !![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨-1, -2⟩, ⟨0, -1⟩, ⟨2, 1⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨2, 1⟩, ⟨0, 1⟩, ⟨-2, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨-1, -2⟩, ⟨0, -1⟩, ⟨2, 1⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨2, 1⟩, ⟨0, 1⟩, ⟨-2, 1⟩]) * og30 =
        !![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨-1, -2⟩, ⟨1, 1⟩, ⟨0, 2⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨2, 1⟩, ⟨-2, 0⟩, ⟨-1, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og30] <;> norm_num
    rw [h3]
    have h4 : (!![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨-1, -2⟩, ⟨1, 1⟩, ⟨0, 2⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨2, 1⟩, ⟨-2, 0⟩, ⟨-1, -1⟩]) * og0 =
        !![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨2, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨0, 2⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨-2, 1⟩, ⟨0, 1⟩, ⟨-2, 0⟩, ⟨-1, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h4]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert59 : OddCert [148, 76, 168, 112] := by
  refine ⟨[og4], !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩],
    !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩],
    by simp [isGt_og4], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og4 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨1, 0⟩, ⟨-1, -1⟩, ⟨0, -1⟩, ⟨2, 2⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨-3, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h1]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert60 : OddCert [64, 155, 124, 167] := by
  refine ⟨[og20], !![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩],
    !![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, -1⟩],
    by simp [isGt_og20], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og20 =
        !![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-2, -1⟩, ⟨-1, -1⟩, ⟨1, 2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨2, -1⟩, ⟨1, 0⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og20] <;> norm_num
    rw [h1]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert61 : OddCert [232, 76, 40, 112] := by
  refine ⟨[og6], !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩],
    !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨-1, -1⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩],
    by simp [isGt_og6], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og6 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, -1⟩, ⟨-1, -1⟩, ⟨0, -1⟩, ⟨2, 2⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-3, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og6] <;> norm_num
    rw [h1]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert62 : OddCert [232, 155, 40, 167] := by
  refine ⟨[og20, og6], !![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩],
    !![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, -1⟩, ⟨-1, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, -1⟩],
    by simp [isGt_og20, isGt_og6], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og20 =
        !![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-2, -1⟩, ⟨-1, -1⟩, ⟨1, 2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨2, -1⟩, ⟨1, 0⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og20] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-2, -1⟩, ⟨-1, -1⟩, ⟨1, 2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨2, -1⟩, ⟨1, 0⟩, ⟨-2, -1⟩]) * og6 =
        !![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, -1⟩, ⟨-2, -1⟩, ⟨0, -1⟩, ⟨1, 2⟩;
      ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨2, -1⟩, ⟨0, 0⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og6] <;> norm_num
    rw [h2]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert63 : OddCert [64, 235, 124, 43] := by
  refine ⟨[og22], !![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩],
    !![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, -1⟩],
    by simp [isGt_og22], by simp, ?_, ?_, ?_⟩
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
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert64 : OddCert [148, 235, 168, 43] := by
  refine ⟨[og22, og4], !![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩],
    !![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, -1⟩],
    by simp [isGt_og22, isGt_og4], by simp, ?_, ?_, ?_⟩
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
      ⟨1, 0⟩, ⟨-1, -1⟩, ⟨1, 0⟩, ⟨-2, -2⟩]) * og4 =
        !![⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 3⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨-1, -1⟩, ⟨0, 1⟩, ⟨-2, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h2]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert65 : OddCert [133, 182, 148, 167] := by
  refine ⟨[og20, og5, og0], !![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
    !![⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩],
    by simp [isGt_og20, isGt_og5, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og20 =
        !![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-2, -1⟩, ⟨-1, -1⟩, ⟨1, 2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨2, -1⟩, ⟨1, 0⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og20] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-2, -1⟩, ⟨-1, -1⟩, ⟨1, 2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨2, -1⟩, ⟨1, 0⟩, ⟨-2, -1⟩]) * og5 =
        !![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 1⟩, ⟨-2, -1⟩, ⟨-1, 0⟩, ⟨1, 2⟩;
      ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨2, -1⟩, ⟨0, -1⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og5] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 1⟩, ⟨-2, -1⟩, ⟨-1, 0⟩, ⟨1, 2⟩;
      ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨2, -1⟩, ⟨0, -1⟩, ⟨-2, -1⟩]) * og0 =
        !![⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨-1, -2⟩, ⟨-1, 0⟩, ⟨1, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨2, 1⟩, ⟨0, -1⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert66 : OddCert [186, 137, 168, 155] := by
  refine ⟨[og21, og4, og0], !![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
    !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩],
    by simp [isGt_og21, isGt_og4, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og21 =
        !![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -2⟩, ⟨-1, -1⟩, ⟨2, 1⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨2, 1⟩, ⟨1, 0⟩, ⟨-2, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og21] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -2⟩, ⟨-1, -1⟩, ⟨2, 1⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨2, 1⟩, ⟨1, 0⟩, ⟨-2, 1⟩]) * og4 =
        !![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨-1, -2⟩, ⟨0, -1⟩, ⟨2, 1⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨2, 1⟩, ⟨0, 1⟩, ⟨-2, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨-1, -2⟩, ⟨0, -1⟩, ⟨2, 1⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨2, 1⟩, ⟨0, 1⟩, ⟨-2, 1⟩]) * og0 =
        !![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨2, 1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨2, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨-2, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨-2, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert67 : OddCert [64, 76, 124, 112] := by
  refine ⟨[], !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩],
    !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩],
    by simp, by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert68 : OddCert [186, 137, 133, 182] := by
  refine ⟨[og21, og4, og28, og0], !![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
    !![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩],
    by simp [isGt_og21, isGt_og4, isGt_og28, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og21 =
        !![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -2⟩, ⟨-1, -1⟩, ⟨2, 1⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨2, 1⟩, ⟨1, 0⟩, ⟨-2, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og21] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -2⟩, ⟨-1, -1⟩, ⟨2, 1⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨2, 1⟩, ⟨1, 0⟩, ⟨-2, 1⟩]) * og4 =
        !![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨-1, -2⟩, ⟨0, -1⟩, ⟨2, 1⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨2, 1⟩, ⟨0, 1⟩, ⟨-2, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨-1, -2⟩, ⟨0, -1⟩, ⟨2, 1⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨2, 1⟩, ⟨0, 1⟩, ⟨-2, 1⟩]) * og28 =
        !![⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨-1, -2⟩, ⟨-1, 0⟩, ⟨1, 2⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨2, 1⟩, ⟨0, -1⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og28] <;> norm_num
    rw [h3]
    have h4 : (!![⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨-1, -2⟩, ⟨-1, 0⟩, ⟨1, 2⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨2, 1⟩, ⟨0, -1⟩, ⟨-2, -1⟩]) * og0 =
        !![⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨2, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, 2⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨-2, 1⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h4]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert69 : OddCert [81, 94, 201, 53] := by
  refine ⟨[og20, og4, og30, og0], !![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩],
    !![⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, -1⟩],
    by simp [isGt_og20, isGt_og4, isGt_og30, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og20 =
        !![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-2, -1⟩, ⟨-1, -1⟩, ⟨1, 2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨2, -1⟩, ⟨1, 0⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og20] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-2, -1⟩, ⟨-1, -1⟩, ⟨1, 2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨2, -1⟩, ⟨1, 0⟩, ⟨-2, -1⟩]) * og4 =
        !![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨-2, -1⟩, ⟨0, -1⟩, ⟨1, 2⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨2, -1⟩, ⟨0, 1⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨-2, -1⟩, ⟨0, -1⟩, ⟨1, 2⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨2, -1⟩, ⟨0, 1⟩, ⟨-2, -1⟩]) * og30 =
        !![⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨-2, -1⟩, ⟨0, 1⟩, ⟨-1, 2⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 1⟩, ⟨2, -1⟩, ⟨-1, -1⟩, ⟨0, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og30] <;> norm_num
    rw [h3]
    have h4 : (!![⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨-2, -1⟩, ⟨0, 1⟩, ⟨-1, 2⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 1⟩, ⟨2, -1⟩, ⟨-1, -1⟩, ⟨0, -2⟩]) * og0 =
        !![⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨2, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩, ⟨-1, 2⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-1, 2⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨0, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h4]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert70 : OddCert [53, 198, 148, 103] := by
  refine ⟨[og26, og5, og0], !![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩],
    !![⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 1⟩;
      ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩],
    by simp [isGt_og26, isGt_og5, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og26 =
        !![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨2, -1⟩, ⟨-1, -1⟩, ⟨-1, 2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨-1, 2⟩, ⟨1, 0⟩, ⟨-1, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og26] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨2, -1⟩, ⟨-1, -1⟩, ⟨-1, 2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨-1, 2⟩, ⟨1, 0⟩, ⟨-1, -2⟩]) * og5 =
        !![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 1⟩, ⟨2, -1⟩, ⟨-1, 0⟩, ⟨-1, 2⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨-1, 2⟩, ⟨0, -1⟩, ⟨-1, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og5] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 1⟩, ⟨2, -1⟩, ⟨-1, 0⟩, ⟨-1, 2⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨-1, 2⟩, ⟨0, -1⟩, ⟨-1, -2⟩]) * og0 =
        !![⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-1, 2⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 2⟩;
      ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨0, -2⟩, ⟨-1, 1⟩, ⟨0, -1⟩, ⟨-1, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert71 : OddCert [202, 57, 168, 91] := by
  refine ⟨[og27, og4, og0], !![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩],
    !![⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, -1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩],
    by simp [isGt_og27, isGt_og4, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og27 =
        !![⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, 2⟩, ⟨-1, -1⟩, ⟨2, -1⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨-1, -2⟩, ⟨1, 0⟩, ⟨-1, 2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og27] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, 2⟩, ⟨-1, -1⟩, ⟨2, -1⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨-1, -2⟩, ⟨1, 0⟩, ⟨-1, 2⟩]) * og4 =
        !![⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨-1, 2⟩, ⟨0, -1⟩, ⟨2, -1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨-1, -2⟩, ⟨0, 1⟩, ⟨-1, 2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨-1, 2⟩, ⟨0, -1⟩, ⟨2, -1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨-1, -2⟩, ⟨0, 1⟩, ⟨-1, 2⟩]) * og0 =
        !![⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, -1⟩, ⟨-2, 1⟩, ⟨0, -1⟩, ⟨2, -1⟩;
      ⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨0, -2⟩, ⟨0, 1⟩, ⟨-1, 2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert72 : OddCert [202, 57, 146, 110] := by
  refine ⟨[og27, og4, og30, og0], !![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩],
    !![⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩],
    by simp [isGt_og27, isGt_og4, isGt_og30, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og27 =
        !![⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, 2⟩, ⟨-1, -1⟩, ⟨2, -1⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨-1, -2⟩, ⟨1, 0⟩, ⟨-1, 2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og27] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, 2⟩, ⟨-1, -1⟩, ⟨2, -1⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨-1, -2⟩, ⟨1, 0⟩, ⟨-1, 2⟩]) * og4 =
        !![⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨-1, 2⟩, ⟨0, -1⟩, ⟨2, -1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨-1, -2⟩, ⟨0, 1⟩, ⟨-1, 2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨-1, 2⟩, ⟨0, -1⟩, ⟨2, -1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨-1, -2⟩, ⟨0, 1⟩, ⟨-1, 2⟩]) * og30 =
        !![⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨-1, 2⟩, ⟨2, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨-1, -2⟩, ⟨-2, 1⟩, ⟨-1, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og30] <;> norm_num
    rw [h3]
    have h4 : (!![⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨-1, 2⟩, ⟨2, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨-1, -2⟩, ⟨-2, 1⟩, ⟨-1, 0⟩]) * og0 =
        !![⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨-2, 1⟩, ⟨2, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨0, -2⟩, ⟨-2, 1⟩, ⟨-1, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h4]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert73 : OddCert [81, 94, 110, 97] := by
  refine ⟨[og20, og4, og28, og0], !![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩],
    !![⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨-1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩],
    by simp [isGt_og20, isGt_og4, isGt_og28, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og20 =
        !![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-2, -1⟩, ⟨-1, -1⟩, ⟨1, 2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨2, -1⟩, ⟨1, 0⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og20] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-2, -1⟩, ⟨-1, -1⟩, ⟨1, 2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨2, -1⟩, ⟨1, 0⟩, ⟨-2, -1⟩]) * og4 =
        !![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨-2, -1⟩, ⟨0, -1⟩, ⟨1, 2⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨2, -1⟩, ⟨0, 1⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨-2, -1⟩, ⟨0, -1⟩, ⟨1, 2⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨2, -1⟩, ⟨0, 1⟩, ⟨-2, -1⟩]) * og28 =
        !![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨-2, -1⟩, ⟨-1, -1⟩, ⟨0, 2⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨2, -1⟩, ⟨1, 0⟩, ⟨-1, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og28] <;> norm_num
    rw [h3]
    have h4 : (!![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨-2, -1⟩, ⟨-1, -1⟩, ⟨0, 2⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨2, -1⟩, ⟨1, 0⟩, ⟨-1, -2⟩]) * og0 =
        !![⟨1, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨2, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨0, 2⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨-1, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h4]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert74 : OddCert [148, 155, 168, 167] := by
  refine ⟨[og20, og4], !![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
    !![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, -1⟩],
    by simp [isGt_og20, isGt_og4], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og20 =
        !![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-2, -1⟩, ⟨-1, -1⟩, ⟨1, 2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨2, -1⟩, ⟨1, 0⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og20] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-2, -1⟩, ⟨-1, -1⟩, ⟨1, 2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨2, -1⟩, ⟨1, 0⟩, ⟨-2, -1⟩]) * og4 =
        !![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨-2, -1⟩, ⟨0, -1⟩, ⟨1, 2⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨2, -1⟩, ⟨0, 1⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h2]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert75 : OddCert [81, 94, 168, 167] := by
  refine ⟨[og20, og4, og0], !![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩],
    !![⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨-1, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨-1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩],
    by simp [isGt_og20, isGt_og4, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og20 =
        !![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-2, -1⟩, ⟨-1, -1⟩, ⟨1, 2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨2, -1⟩, ⟨1, 0⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og20] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-2, -1⟩, ⟨-1, -1⟩, ⟨1, 2⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨2, -1⟩, ⟨1, 0⟩, ⟨-2, -1⟩]) * og4 =
        !![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨-2, -1⟩, ⟨0, -1⟩, ⟨1, 2⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨2, -1⟩, ⟨0, 1⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨-2, -1⟩, ⟨0, -1⟩, ⟨1, 2⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨2, -1⟩, ⟨0, 1⟩, ⟨-2, -1⟩]) * og0 =
        !![⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨2, 0⟩, ⟨-1, -1⟩, ⟨0, -1⟩, ⟨1, 2⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨-1, 2⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert76 : OddCert [110, 97, 148, 155] := by
  refine ⟨[og21, og5, og0], !![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩],
    !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩],
    by simp [isGt_og21, isGt_og5, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og21 =
        !![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -2⟩, ⟨-1, -1⟩, ⟨2, 1⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨2, 1⟩, ⟨1, 0⟩, ⟨-2, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og21] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨-1, -2⟩, ⟨-1, -1⟩, ⟨2, 1⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨2, 1⟩, ⟨1, 0⟩, ⟨-2, 1⟩]) * og5 =
        !![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨-1, -2⟩, ⟨-1, 0⟩, ⟨2, 1⟩;
      ⟨0, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨0, -1⟩, ⟨2, 1⟩, ⟨0, -1⟩, ⟨-2, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og5] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨-1, -2⟩, ⟨-1, 0⟩, ⟨2, 1⟩;
      ⟨0, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨0, -1⟩, ⟨2, 1⟩, ⟨0, -1⟩, ⟨-2, 1⟩]) * og0 =
        !![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨0, -2⟩, ⟨-1, 0⟩, ⟨2, 1⟩;
      ⟨0, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨-1, 0⟩, ⟨1, 2⟩, ⟨0, -1⟩, ⟨-2, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert77 : OddCert [30, 29, 208, 211] := by
  refine ⟨[og15, og11, og0], !![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩],
    !![⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩],
    by simp [isGt_og15, isGt_og11, isGt_og0], by simp, ?_, ?_, ?_⟩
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
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-3, 0⟩]) * og11 =
        !![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨-2, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩;
      ⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨2, -2⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og11] <;> norm_num
    rw [h2]
    have h3 : (!![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨-2, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩;
      ⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨2, -2⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 1⟩]) * og0 =
        !![⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨-1, -1⟩, ⟨1, -1⟩, ⟨-2, 0⟩, ⟨2, 0⟩;
      ⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨2, 0⟩, ⟨0, 2⟩, ⟨1, -1⟩, ⟨-1, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert78 : OddCert [234, 233, 40, 43] := by
  refine ⟨[og22, og6, og0], !![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    !![⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, -1⟩],
    by simp [isGt_og22, isGt_og6, isGt_og0], by simp, ?_, ?_, ?_⟩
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
      ⟨1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-2, -2⟩]) * og0 =
        !![⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 3⟩;
      ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-2, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert79 : OddCert [57, 196, 58, 199] := by
  refine ⟨[og31, og3, og4], !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩],
    !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨1, -1⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨-1, 0⟩],
    by simp [isGt_og31, isGt_og3, isGt_og4], by simp, ?_, ?_, ?_⟩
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
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, -2⟩, ⟨-1, 1⟩]) * og3 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨-3, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨2, -2⟩, ⟨-1, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og3] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨-3, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨2, -2⟩, ⟨-1, 1⟩]) * og4 =
        !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨2, -1⟩, ⟨-1, 0⟩, ⟨-2, -1⟩, ⟨1, 0⟩;
      ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩;
      ⟨0, 2⟩, ⟨1, -1⟩, ⟨2, 0⟩, ⟨-1, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert80 : OddCert [225, 149, 30, 89] := by
  refine ⟨[og34, og0, og22, og4], !![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩],
    !![⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨-1, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, -1⟩],
    by simp [isGt_og34, isGt_og0, isGt_og22, isGt_og4], by simp, ?_, ?_, ?_⟩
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
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 2⟩, ⟨-1, -2⟩]) * og0 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨2, -1⟩, ⟨-1, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨-1, 2⟩, ⟨-1, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨2, -1⟩, ⟨-1, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨-1, 2⟩, ⟨-1, -2⟩]) * og22 =
        !![⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 1⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨2, -1⟩, ⟨-2, 1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, -1⟩, ⟨-1, 0⟩;
      ⟨0, 1⟩, ⟨0, -1⟩, ⟨-1, 2⟩, ⟨1, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og22] <;> norm_num
    rw [h3]
    have h4 : (!![⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 1⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨2, -1⟩, ⟨-2, 1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, -1⟩, ⟨-1, 0⟩;
      ⟨0, 1⟩, ⟨0, -1⟩, ⟨-1, 2⟩, ⟨1, -2⟩]) * og4 =
        !![⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩;
      ⟨0, 2⟩, ⟨-1, 0⟩, ⟨1, 1⟩, ⟨-2, 1⟩;
      ⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩;
      ⟨-1, -1⟩, ⟨0, -1⟩, ⟨-2, 0⟩, ⟨1, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h4]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

end TwoLevel.Bounded
