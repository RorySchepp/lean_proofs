import LeanProofs.Bounded.OddCert

/-! # Odd neighbour certificates, part 4 -/

set_option linter.style.longLine false

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix Codes

theorem ocert81 : OddCert [225, 136, 30, 119] := by
  refine ⟨[og34, og0, og4], !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩],
    !![⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩],
    by simp [isGt_og34, isGt_og0, isGt_og4], by simp, ?_, ?_, ?_⟩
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
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨-1, 2⟩, ⟨-1, -2⟩]) * og4 =
        !![⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, 1⟩;
      ⟨0, 2⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, 2⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 1⟩;
      ⟨-1, -1⟩, ⟨0, 1⟩, ⟨-2, 0⟩, ⟨-1, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert82 : OddCert [154, 46, 169, 226] := by
  refine ⟨[og29, og0, og22, og4], !![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩],
    !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩],
    by simp [isGt_og29, isGt_og0, isGt_og22, isGt_og4], by simp, ?_, ?_, ?_⟩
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
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 1⟩, ⟨-2, 1⟩]) * og0 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, -2⟩, ⟨2, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 1⟩, ⟨-2, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, -2⟩, ⟨2, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 1⟩, ⟨-2, 1⟩]) * og22 =
        !![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨1, 1⟩, ⟨-1, -2⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨-2, 0⟩, ⟨2, 1⟩, ⟨-1, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og22] <;> norm_num
    rw [h3]
    have h4 : (!![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨1, 1⟩, ⟨-1, -2⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨-2, 0⟩, ⟨2, 1⟩, ⟨-1, -1⟩]) * og4 =
        !![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨2, 1⟩, ⟨1, 1⟩, ⟨0, -1⟩, ⟨0, 2⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨-2, 1⟩, ⟨-2, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h4]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert83 : OddCert [46, 132, 209, 123] := by
  refine ⟨[og35, og1, og4], !![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩],
    !![⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨1, -1⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨-1, 1⟩],
    by simp [isGt_og35, isGt_og1, isGt_og4], by simp, ?_, ?_, ?_⟩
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
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, -2⟩, ⟨-1, 2⟩]) * og1 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, 2⟩, ⟨2, -1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, -1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨-1, -2⟩, ⟨-1, 2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og1] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, 2⟩, ⟨2, -1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, -1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨-1, -2⟩, ⟨-1, 2⟩]) * og4 =
        !![⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 1⟩;
      ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨-2, 0⟩, ⟨2, -1⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, -1⟩;
      ⟨2, 0⟩, ⟨0, -1⟩, ⟨1, -1⟩, ⟨-1, 2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert84 : OddCert [154, 89, 129, 189] := by
  refine ⟨[og24, og6, og30, og0], !![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩],
    !![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩, ⟨0, -1⟩],
    by simp [isGt_og24, isGt_og6, isGt_og30, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og24 =
        !![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨0, -3⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨2, 2⟩, ⟨1, 0⟩, ⟨-1, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og24] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨0, -3⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨2, 2⟩, ⟨1, 0⟩, ⟨-1, -1⟩]) * og6 =
        !![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, -1⟩, ⟨0, -3⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨2, 2⟩, ⟨0, 0⟩, ⟨-1, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og6] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, -1⟩, ⟨0, -3⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨2, 2⟩, ⟨0, 0⟩, ⟨-1, -1⟩]) * og30 =
        !![⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨0, -1⟩, ⟨0, -3⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨1, 1⟩, ⟨2, 2⟩, ⟨0, -1⟩, ⟨0, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og30] <;> norm_num
    rw [h3]
    have h4 : (!![⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨0, -1⟩, ⟨0, -3⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨1, 1⟩, ⟨2, 2⟩, ⟨0, -1⟩, ⟨0, -1⟩]) * og0 =
        !![⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨2, 1⟩, ⟨2, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-2, 1⟩, ⟨-1, 2⟩, ⟨0, -1⟩, ⟨0, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h4]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert85 : OddCert [177, 78, 86, 106] := by
  refine ⟨[og23, og6, og30, og0], !![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩],
    !![⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, -1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩],
    by simp [isGt_og23, isGt_og6, isGt_og30, isGt_og0], by simp, ?_, ?_, ?_⟩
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
      ⟨1, 0⟩, ⟨2, -2⟩, ⟨1, 0⟩, ⟨-1, 1⟩]) * og6 =
        !![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, -1⟩, ⟨-3, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨2, -2⟩, ⟨0, 0⟩, ⟨-1, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og6] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, -1⟩, ⟨-3, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨2, -2⟩, ⟨0, 0⟩, ⟨-1, 1⟩]) * og30 =
        !![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨-3, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨2, -2⟩, ⟨-1, 0⟩, ⟨-1, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og30] <;> norm_num
    rw [h3]
    have h4 : (!![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨-3, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨2, -2⟩, ⟨-1, 0⟩, ⟨-1, 0⟩]) * og0 =
        !![⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨2, -2⟩, ⟨-1, -1⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨0, 3⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h4]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert86 : OddCert [66, 189, 212, 43] := by
  refine ⟨[og22, og7, og0], !![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩],
    !![⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨-1, -1⟩],
    by simp [isGt_og22, isGt_og7, isGt_og0], by simp, ?_, ?_, ?_⟩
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
      ⟨1, 0⟩, ⟨-1, -1⟩, ⟨1, 0⟩, ⟨-2, -2⟩]) * og7 =
        !![⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 3⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩, ⟨-2, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og7] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 3⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩, ⟨-2, -2⟩]) * og0 =
        !![⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨-1, 1⟩, ⟨-1, 0⟩, ⟨0, 3⟩;
      ⟨0, 0⟩, ⟨-1, 1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨1, -1⟩, ⟨-2, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert87 : OddCert [169, 106, 212, 23] := by
  refine ⟨[og25, og7, og0], !![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩],
    !![⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, 1⟩],
    by simp [isGt_og25, isGt_og7, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og25 =
        !![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨3, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨-1, 1⟩, ⟨1, 0⟩, ⟨-2, 2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og25] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨3, 0⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨-1, 1⟩, ⟨1, 0⟩, ⟨-2, 2⟩]) * og7 =
        !![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨3, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, -1⟩, ⟨-2, 2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og7] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨3, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, -1⟩, ⟨-2, 2⟩]) * og0 =
        !![⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨3, 0⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, -1⟩, ⟨-2, 2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert88 : OddCert [177, 78, 40, 215] := by
  refine ⟨[og23, og6, og0], !![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩],
    !![⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, -1⟩, ⟨-1, -1⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩],
    by simp [isGt_og23, isGt_og6, isGt_og0], by simp, ?_, ?_, ?_⟩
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
      ⟨1, 0⟩, ⟨2, -2⟩, ⟨1, 0⟩, ⟨-1, 1⟩]) * og6 =
        !![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, -1⟩, ⟨-3, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨2, -2⟩, ⟨0, 0⟩, ⟨-1, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og6] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, -1⟩, ⟨-3, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨2, -2⟩, ⟨0, 0⟩, ⟨-1, 1⟩]) * og0 =
        !![⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨2, -2⟩, ⟨-1, -1⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert89 : OddCert [154, 89, 40, 235] := by
  refine ⟨[og24, og6, og0], !![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩],
    !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩],
    by simp [isGt_og24, isGt_og6, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og24 =
        !![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨0, -3⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨2, 2⟩, ⟨1, 0⟩, ⟨-1, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og24] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨0, -3⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨2, 2⟩, ⟨1, 0⟩, ⟨-1, -1⟩]) * og6 =
        !![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, -1⟩, ⟨0, -3⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨2, 2⟩, ⟨0, 0⟩, ⟨-1, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og6] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, -1⟩, ⟨0, -3⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨2, 2⟩, ⟨0, 0⟩, ⟨-1, -1⟩]) * og0 =
        !![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨2, 1⟩, ⟨2, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨-2, 1⟩, ⟨-1, 2⟩, ⟨0, 0⟩, ⟨-1, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert90 : OddCert [154, 136, 169, 187] := by
  refine ⟨[og29, og0, og4], !![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
    !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩],
    by simp [isGt_og29, isGt_og0, isGt_og4], by simp, ?_, ?_, ?_⟩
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
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 1⟩, ⟨-2, 1⟩]) * og0 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, -2⟩, ⟨2, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 1⟩, ⟨-2, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, -2⟩, ⟨2, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 1⟩, ⟨-2, 1⟩]) * og4 =
        !![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩;
      ⟨2, 1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨2, 1⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨-2, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨-2, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert91 : OddCert [149, 132, 166, 183] := by
  refine ⟨[og28, og1, og4], !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
    !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨-1, -1⟩],
    by simp [isGt_og28, isGt_og1, isGt_og4], by simp, ?_, ?_, ?_⟩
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
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, -1⟩, ⟨-2, -1⟩]) * og1 =
        !![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩;
      ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-2, -1⟩, ⟨1, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨2, -1⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og1] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩;
      ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-2, -1⟩, ⟨1, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨2, -1⟩, ⟨-2, -1⟩]) * og4 =
        !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, -2⟩, ⟨1, 2⟩;
      ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, -1⟩, ⟨2, 1⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og4] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert92 : OddCert [86, 89, 201, 57] := by
  refine ⟨[og12, og8, og30, og0], !![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩],
    !![⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨-1, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, 0⟩, ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨0, -1⟩],
    by simp [isGt_og12, isGt_og8, isGt_og30, isGt_og0], by simp, ?_, ?_, ?_⟩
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
    have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨-3, 0⟩]) * og8 =
        !![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-2, 0⟩, ⟨1, -1⟩, ⟨1, -1⟩, ⟨0, 2⟩;
      ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨2, -1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og8] <;> norm_num
    rw [h2]
    have h3 : (!![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-2, 0⟩, ⟨1, -1⟩, ⟨1, -1⟩, ⟨0, 2⟩;
      ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨2, -1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨-2, -1⟩]) * og30 =
        !![⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨-2, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩, ⟨-2, 1⟩;
      ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨2, -1⟩, ⟨0, 1⟩, ⟨-1, -1⟩, ⟨0, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og30] <;> norm_num
    rw [h3]
    have h4 : (!![⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨-2, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩, ⟨-2, 1⟩;
      ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨2, -1⟩, ⟨0, 1⟩, ⟨-1, -1⟩, ⟨0, -2⟩]) * og0 =
        !![⟨0, -1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨-1, 0⟩, ⟨2, -1⟩, ⟨0, 1⟩, ⟨-2, 1⟩;
      ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨-1, 2⟩, ⟨-1, -1⟩, ⟨0, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h4]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert93 : OddCert [57, 198, 108, 147] := by
  refine ⟨[og18, og9, og0], !![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩],
    !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩],
    by simp [isGt_og18, isGt_og9, isGt_og0], by simp, ?_, ?_, ?_⟩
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
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og9 =
        !![⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, -2⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 0⟩;
      ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨2, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-2, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og9] <;> norm_num
    rw [h2]
    have h3 : (!![⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, -2⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 0⟩;
      ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨2, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-2, 1⟩]) * og0 =
        !![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨2, -1⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨2, 0⟩;
      ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨0, 2⟩, ⟨-1, 1⟩, ⟨1, 0⟩, ⟨-2, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert94 : OddCert [202, 53, 92, 163] := by
  refine ⟨[og19, og8, og0], !![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩],
    !![⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩],
    by simp [isGt_og19, isGt_og8, isGt_og0], by simp, ?_, ?_, ?_⟩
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
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og8 =
        !![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨0, 2⟩;
      ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨2, -1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og8] <;> norm_num
    rw [h2]
    have h3 : (!![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨0, 2⟩;
      ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨2, -1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-2, -1⟩]) * og0 =
        !![⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, -1⟩, ⟨1, -2⟩, ⟨-1, -1⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert95 : OddCert [202, 53, 149, 101] := by
  refine ⟨[og19, og8, og30, og0], !![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩],
    !![⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨-1, -1⟩],
    by simp [isGt_og19, isGt_og8, isGt_og30, isGt_og0], by simp, ?_, ?_, ?_⟩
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
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og8 =
        !![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨0, 2⟩;
      ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨2, -1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og8] <;> norm_num
    rw [h2]
    have h3 : (!![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨0, 2⟩;
      ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨2, -1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-2, -1⟩]) * og30 =
        !![⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨-1, 2⟩;
      ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨2, -1⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og30] <;> norm_num
    rw [h3]
    have h4 : (!![⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨-1, 2⟩;
      ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨2, -1⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, -2⟩]) * og0 =
        !![⟨0, -1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
      ⟨0, -1⟩, ⟨1, -2⟩, ⟨-1, 0⟩, ⟨-1, 2⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨0, 2⟩, ⟨0, -1⟩, ⟨-1, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h4]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert96 : OddCert [154, 89, 106, 169] := by
  refine ⟨[og24, og6, og28, og0], !![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩],
    !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨0, -1⟩],
    by simp [isGt_og24, isGt_og6, isGt_og28, isGt_og0], by simp, ?_, ?_, ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← Matrix.mul_assoc]
    rw [piG_eBinv]
    have h1 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-3, 0⟩]) * og24 =
        !![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨0, -3⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨2, 2⟩, ⟨1, 0⟩, ⟨-1, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og24] <;> norm_num
    rw [h1]
    have h2 : (!![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, 0⟩, ⟨0, -3⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨2, 2⟩, ⟨1, 0⟩, ⟨-1, -1⟩]) * og6 =
        !![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, -1⟩, ⟨0, -3⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨2, 2⟩, ⟨0, 0⟩, ⟨-1, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og6] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨0, -1⟩, ⟨0, -3⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨2, 2⟩, ⟨0, 0⟩, ⟨-1, -1⟩]) * og28 =
        !![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨0, -1⟩, ⟨0, -3⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨2, 2⟩, ⟨1, 0⟩, ⟨0, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og28] <;> norm_num
    rw [h3]
    have h4 : (!![⟨0, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨0, -1⟩, ⟨0, -3⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨2, 2⟩, ⟨1, 0⟩, ⟨0, -1⟩]) * og0 =
        !![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨2, 1⟩, ⟨2, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨-2, 1⟩, ⟨-1, 2⟩, ⟨1, 0⟩, ⟨0, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h4]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert97 : OddCert [147, 156, 172, 163] := by
  refine ⟨[og12, og8], !![⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
    !![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩],
    by simp [isGt_og12, isGt_og8], by simp, ?_, ?_, ?_⟩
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
    have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨-3, 0⟩]) * og8 =
        !![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-2, 0⟩, ⟨1, -1⟩, ⟨1, -1⟩, ⟨0, 2⟩;
      ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨2, -1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og8] <;> norm_num
    rw [h2]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert98 : OddCert [132, 136, 187, 183] := by
  refine ⟨[og28, og0], !![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
    !![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 0⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, -1⟩],
    by simp [isGt_og28, isGt_og0], by simp, ?_, ?_, ?_⟩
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
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert99 : OddCert [177, 78, 129, 126] := by
  refine ⟨[og23, og6, og28, og0], !![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩],
    !![⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨1, -1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩],
    by simp [isGt_og23, isGt_og6, isGt_og28, isGt_og0], by simp, ?_, ?_, ?_⟩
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
      ⟨1, 0⟩, ⟨2, -2⟩, ⟨1, 0⟩, ⟨-1, 1⟩]) * og6 =
        !![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, -1⟩, ⟨-3, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨2, -2⟩, ⟨0, 0⟩, ⟨-1, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og6] <;> norm_num
    rw [h2]
    have h3 : (!![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, -1⟩, ⟨-3, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩;
      ⟨1, 1⟩, ⟨2, -2⟩, ⟨0, 0⟩, ⟨-1, 1⟩]) * og28 =
        !![⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨-3, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨2, -2⟩, ⟨0, -1⟩, ⟨-1, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og28] <;> norm_num
    rw [h3]
    have h4 : (!![⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨-3, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨2, -2⟩, ⟨0, -1⟩, ⟨-1, 0⟩]) * og0 =
        !![⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨2, -2⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 3⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h4]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert100 : OddCert [101, 106, 156, 147] := by
  refine ⟨[og13, og9, og0], !![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩],
    !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩],
    by simp [isGt_og13, isGt_og9, isGt_og0], by simp, ?_, ?_, ?_⟩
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
      ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨-3, 0⟩]) * og9 =
        !![⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, -2⟩, ⟨-1, 1⟩, ⟨-1, 1⟩, ⟨2, 0⟩;
      ⟨0, -1⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨2, 1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨-2, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og9] <;> norm_num
    rw [h2]
    have h3 : (!![⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, -2⟩, ⟨-1, 1⟩, ⟨-1, 1⟩, ⟨2, 0⟩;
      ⟨0, -1⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨2, 1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨-2, 1⟩]) * og0 =
        !![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, -2⟩, ⟨0, 1⟩, ⟨-1, 1⟩, ⟨2, 0⟩;
      ⟨0, -1⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
      ⟨1, 2⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-2, 1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert101 : OddCert [86, 89, 172, 163] := by
  refine ⟨[og12, og8, og0], !![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩],
    !![⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨-1, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩],
    by simp [isGt_og12, isGt_og8, isGt_og0], by simp, ?_, ?_, ?_⟩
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
    have h2 : (!![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩;
      ⟨0, 0⟩, ⟨1, -1⟩, ⟨1, -1⟩, ⟨2, 2⟩;
      ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨-3, 0⟩]) * og8 =
        !![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-2, 0⟩, ⟨1, -1⟩, ⟨1, -1⟩, ⟨0, 2⟩;
      ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨2, -1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og8] <;> norm_num
    rw [h2]
    have h3 : (!![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-2, 0⟩, ⟨1, -1⟩, ⟨1, -1⟩, ⟨0, 2⟩;
      ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨2, -1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨-2, -1⟩]) * og0 =
        !![⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩;
      ⟨-1, 0⟩, ⟨2, -1⟩, ⟨1, -1⟩, ⟨0, 2⟩;
      ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨-1, 2⟩, ⟨0, 1⟩, ⟨-2, -1⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h3]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert102 : OddCert [225, 46, 226, 45] := by
  refine ⟨[og26, og4, og28, og0], !![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩],
    !![⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩],
    by simp [isGt_og26, isGt_og4, isGt_og28, isGt_og0], by simp, ?_, ?_, ?_⟩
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
      ⟨0, 1⟩, ⟨-1, 2⟩, ⟨0, 1⟩, ⟨-1, -2⟩]) * og28 =
        !![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨2, -1⟩, ⟨0, -2⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨-1, 2⟩, ⟨1, 1⟩, ⟨0, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og28] <;> norm_num
    rw [h3]
    have h4 : (!![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨1, 0⟩, ⟨2, -1⟩, ⟨0, -2⟩, ⟨-1, 1⟩;
      ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨-1, 2⟩, ⟨1, 1⟩, ⟨0, -2⟩]) * og0 =
        !![⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩;
      ⟨0, 2⟩, ⟨1, 1⟩, ⟨0, -2⟩, ⟨-1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨-1, -1⟩, ⟨-2, 0⟩, ⟨1, 1⟩, ⟨0, -2⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h4]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert103 : OddCert [232, 235, 40, 43] := by
  refine ⟨[og22, og6], !![⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    !![⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, -1⟩],
    by simp [isGt_og22, isGt_og6], by simp, ?_, ?_, ?_⟩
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
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

theorem ocert104 : OddCert [202, 57, 201, 58] := by
  refine ⟨[og27, og4, og28, og0], !![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩;
      ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩;
      ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩],
    !![⟨0, -1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩;
      ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨-1, 0⟩],
    by simp [isGt_og27, isGt_og4, isGt_og28, isGt_og0], by simp, ?_, ?_, ?_⟩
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
      ⟨0, 1⟩, ⟨-1, -2⟩, ⟨0, 1⟩, ⟨-1, 2⟩]) * og28 =
        !![⟨0, 0⟩, ⟨-1, 1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨-1, 2⟩, ⟨0, 1⟩, ⟨2, 1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨-1, -2⟩, ⟨-1, -1⟩, ⟨-2, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og28] <;> norm_num
    rw [h3]
    have h4 : (!![⟨0, 0⟩, ⟨-1, 1⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨1, 0⟩, ⟨-1, 2⟩, ⟨0, 1⟩, ⟨2, 1⟩;
      ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨0, 1⟩, ⟨-1, -2⟩, ⟨-1, -1⟩, ⟨-2, 0⟩]) * og0 =
        !![⟨0, -1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
      ⟨0, -1⟩, ⟨-2, 1⟩, ⟨0, 1⟩, ⟨2, 1⟩;
      ⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩;
      ⟨1, 1⟩, ⟨0, -2⟩, ⟨-1, -1⟩, ⟨-2, 0⟩] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, og0] <;> norm_num
    rw [h4]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [IsInt, IsIntQ]
  · intro k; funext j; fin_cases k <;> fin_cases j <;> simp [cvec, bit, mulVec, dotProduct, Pi.single_apply] <;> decide

end TwoLevel.Bounded
