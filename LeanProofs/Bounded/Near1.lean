import LeanProofs.Bounded.Local
import LeanProofs.Bounded.Short

/-!
# Two-level unitaries are `1`-close to `E0`

A two-level unitary `G` (on wires `p, q`, with block `[[A, B], [C, D]]`) maps `E0` into
`π⁻¹ E0` (`sc_one_twoLevel`), so it is a letter `Near 1` (`near_one_of_twoLevel`), not only
`Near 3`.

The block has `π A, π B, π C, π D` integral (level one), and the column sums `A + C`, `B + D`,
the row sums `A + B`, `C + D` and `(A + B + C + D) / π` are integral, because an integral pair
`z, w` with `N z + N w` even has `z ≡ w` mod `π` (`block_facts`).  Each entry of
`eB⁻¹ (π G) eB` is an integral combination of these (`int_blk_pq`, one lemma per pair of
wires, generated with the combinations).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix

/-- A unitary on wires `p, q` with block `[[A, B], [C, D]]`. -/
def blk (p q : Fin 4) (A B C D : GaussRat) : Mat 4 := Matrix.of fun i j =>
  if i = p ∧ j = p then A else if i = p ∧ j = q then B else if i = q ∧ j = p then C
  else if i = q ∧ j = q then D else (1 : Mat 4) i j

theorem redQ_two : redQ 2 = 0 := by simpa using redQ_two_pow_succ 0

/-- An integral pair `z, w` with `N z + N w = 2` has `(z + w) / π` integral. -/
theorem isInt_add_mul_piInv {z w : GaussRat} (hz : IsInt z) (hw : IsInt w)
    (h : z.norm + w.norm = 2) : IsInt ((z + w) * piInv) := by
  refine (isInt_mul_piInv_iff (hz.add hw)).mpr ?_
  rw [red_add hz hw, ← redQ_norm hz, ← redQ_norm hw, ← redQ_add (isIntQ_norm hz) (isIntQ_norm hw),
    h, redQ_two]

/-- A pair `z, w` with `π z, π w` integral and `N z + N w = 1` has `z + w` integral. -/
theorem isInt_add_of_norm {z w : GaussRat} (hz : IsInt (piG * z)) (hw : IsInt (piG * w))
    (h : z.norm + w.norm = 1) : IsInt (z + w) := by
  have := isInt_add_mul_piInv hz hw (by rw [norm_mul, norm_mul, norm_piG, ← mul_add, h]; norm_num)
  convert this using 1
  rw [← mul_add, mul_comm, ← mul_assoc, mul_comm piInv, piG_mul_piInv, one_mul]

theorem block_facts {A B C D : GaussRat} (hA : IsInt (piG * A)) (hB : IsInt (piG * B))
    (hC : IsInt (piG * C)) (hD : IsInt (piG * D)) (h1 : A.norm + C.norm = 1)
    (h2 : B.norm + D.norm = 1) (h3 : A.norm + B.norm = 1) (h4 : C.norm + D.norm = 1)
    (h5 : star A * B + star C * D = 0) :
    IsInt (A + C) ∧ IsInt (B + D) ∧ IsInt (A + B) ∧ IsInt (C + D) ∧
      IsInt ((A + B + C + D) * piInv) := by
  have hAB := isInt_add_of_norm hA hB h3
  have hCD := isInt_add_of_norm hC hD h4
  refine ⟨isInt_add_of_norm hA hC h1, isInt_add_of_norm hB hD h2, hAB, hCD, ?_⟩
  have hn : (A + B).norm + (C + D).norm = 2 := by
    have h5' := congrArg GaussRat.re h5
    simp only [re_add, re_mul, re_star, im_star, re_zero] at h5'
    simp only [norm_apply, re_add, im_add] at h1 h2 ⊢
    linear_combination h1 + h2 + 2 * h5'
  have := isInt_add_mul_piInv hAB hCD hn
  convert this using 2; ring

theorem smul_blk_01 (A B C D : GaussRat) :
    piG • blk 0 1 A B C D = !![piG * A, piG * B, 0, 0; piG * C, piG * D, 0, 0; 0, 0, piG, 0; 0, 0, 0, piG] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [blk]

theorem smul_blk_02 (A B C D : GaussRat) :
    piG • blk 0 2 A B C D = !![piG * A, 0, piG * B, 0; 0, piG, 0, 0; piG * C, 0, piG * D, 0; 0, 0, 0, piG] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [blk]

theorem smul_blk_03 (A B C D : GaussRat) :
    piG • blk 0 3 A B C D = !![piG * A, 0, 0, piG * B; 0, piG, 0, 0; 0, 0, piG, 0; piG * C, 0, 0, piG * D] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [blk]

theorem smul_blk_12 (A B C D : GaussRat) :
    piG • blk 1 2 A B C D = !![piG, 0, 0, 0; 0, piG * A, piG * B, 0; 0, piG * C, piG * D, 0; 0, 0, 0, piG] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [blk]

theorem smul_blk_13 (A B C D : GaussRat) :
    piG • blk 1 3 A B C D = !![piG, 0, 0, 0; 0, piG * A, 0, piG * B; 0, 0, piG, 0; 0, piG * C, 0, piG * D] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [blk]

theorem smul_blk_23 (A B C D : GaussRat) :
    piG • blk 2 3 A B C D = !![piG, 0, 0, 0; 0, piG, 0, 0; 0, 0, piG * A, piG * B; 0, 0, piG * C, piG * D] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [blk]

theorem int_blk_01 {A B C D : GaussRat} (hA : IsInt (piG * A)) (hB : IsInt (piG * B))
    (hC : IsInt (piG * C)) (hD : IsInt (piG * D)) (hAC : IsInt (A + C)) (hBD : IsInt (B + D))
    (hAB : IsInt (A + B)) (hCD : IsInt (C + D)) (hS : IsInt ((A + B + C + D) * piInv)) :
    IsIntMat4 (eBinv * (piG • blk 0 1 A B C D) * eB) := by
  rw [smul_blk_01]
  intro i j
  fin_cases i <;> fin_cases j
  · convert isInt_of_den (1) (1) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (0) (0) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (0) (0) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (0) (0) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((((isInt_of_den (-1) (1)).mul hC).add ((isInt_of_den (-1) (1)).mul hD)).add ((isInt_of_den (1) (0)).mul hCD)).add (isInt_of_den (1) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert (((isInt_of_den (-1) (0)).mul hC).add ((isInt_of_den (1) (0)).mul hD)).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((isInt_of_den (-1) (0)).mul hD).add (isInt_of_den (1) (1)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((isInt_of_den (-1) (-1)).mul hC).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (0) (0) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (0) (0) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (1) (1) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (0) (0) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((isInt_of_den (1) (0)).mul hS).add (isInt_of_den (-1) (1)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert (((((isInt_of_den (-1) (1)).mul hB).add ((isInt_of_den (-1) (1)).mul hD)).add ((isInt_of_den (1) (0)).mul hAB)).add ((isInt_of_den (1) (0)).mul hCD)).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((isInt_of_den (1) (0)).mul hBD).add (isInt_of_den (-1) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert (((isInt_of_den (1) (0)).mul hA).add ((isInt_of_den (1) (0)).mul hC)).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring

theorem int_blk_02 {A B C D : GaussRat} (hA : IsInt (piG * A)) (hB : IsInt (piG * B))
    (hC : IsInt (piG * C)) (hD : IsInt (piG * D)) (hAC : IsInt (A + C)) (hBD : IsInt (B + D))
    (hAB : IsInt (A + B)) (hCD : IsInt (C + D)) (hS : IsInt ((A + B + C + D) * piInv)) :
    IsIntMat4 (eBinv * (piG • blk 0 2 A B C D) * eB) := by
  rw [smul_blk_02]
  intro i j
  fin_cases i <;> fin_cases j
  · convert isInt_of_den (1) (1) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (0) (0) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (0) (0) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (0) (0) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((((isInt_of_den (-1) (1)).mul hC).add ((isInt_of_den (-1) (1)).mul hD)).add ((isInt_of_den (1) (0)).mul hCD)).add (isInt_of_den (1) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((isInt_of_den (-1) (0)).mul hC).add (isInt_of_den (1) (1)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((isInt_of_den (1) (0)).mul hD).add (isInt_of_den (-1) (-1)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((isInt_of_den (-1) (-1)).mul hC).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((((isInt_of_den (-1) (1)).mul hC).add ((isInt_of_den (-1) (1)).mul hD)).add ((isInt_of_den (1) (0)).mul hCD)).add (isInt_of_den (1) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((isInt_of_den (-1) (0)).mul hC).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((isInt_of_den (1) (0)).mul hD).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((isInt_of_den (-1) (-1)).mul hC).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((isInt_of_den (1) (0)).mul hS).add (isInt_of_den (-1) (1)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((((((isInt_of_den (-1) (1)).mul hB).add ((isInt_of_den (-1) (1)).mul hD)).add ((isInt_of_den (1) (0)).mul hBD)).add ((isInt_of_den (1) (0)).mul hAB)).add ((isInt_of_den (1) (0)).mul hCD)).add (isInt_of_den (-1) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((((isInt_of_den (-1) (1)).mul hB).add ((isInt_of_den (-1) (1)).mul hD)).add ((isInt_of_den (1) (0)).mul hBD)).add (isInt_of_den (1) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert (((isInt_of_den (1) (0)).mul hA).add ((isInt_of_den (1) (0)).mul hC)).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring

theorem int_blk_03 {A B C D : GaussRat} (hA : IsInt (piG * A)) (hB : IsInt (piG * B))
    (hC : IsInt (piG * C)) (hD : IsInt (piG * D)) (hAC : IsInt (A + C)) (hBD : IsInt (B + D))
    (hAB : IsInt (A + B)) (hCD : IsInt (C + D)) (hS : IsInt ((A + B + C + D) * piInv)) :
    IsIntMat4 (eBinv * (piG • blk 0 3 A B C D) * eB) := by
  rw [smul_blk_03]
  intro i j
  fin_cases i <;> fin_cases j
  · convert (((isInt_of_den (1) (0)).mul hC).add ((isInt_of_den (1) (0)).mul hD)).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((isInt_of_den (1) (1)).mul hC).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (0) (0) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((isInt_of_den (0) (2)).mul hC).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert (((isInt_of_den (1) (-1)).mul hC).add ((isInt_of_den (1) (-1)).mul hD)).add (isInt_of_den (-2) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((isInt_of_den (2) (0)).mul hC).add (isInt_of_den (1) (1)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (0) (0) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((isInt_of_den (2) (2)).mul hC).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((isInt_of_den (1) (0)).mul hCD).add (isInt_of_den (-1) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((isInt_of_den (1) (0)).mul hC).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (1) (1) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((isInt_of_den (1) (1)).mul hC).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((((isInt_of_den (0) (2)).mul hC).add ((isInt_of_den (0) (2)).mul hD)).add ((isInt_of_den (1) (0)).mul hS)).add (isInt_of_den (1) (-1)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert (((((((isInt_of_den (-1) (1)).mul hB).add ((isInt_of_den (-2) (2)).mul hC)).add ((isInt_of_den (-1) (1)).mul hD)).add ((isInt_of_den (1) (0)).mul hBD)).add ((isInt_of_den (1) (0)).mul hAB)).add ((isInt_of_den (1) (0)).mul hCD)).add (isInt_of_den (-1) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (0) (0) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert (((isInt_of_den (1) (0)).mul hA).add ((isInt_of_den (-3) (0)).mul hC)).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring

theorem int_blk_12 {A B C D : GaussRat} (hA : IsInt (piG * A)) (hB : IsInt (piG * B))
    (hC : IsInt (piG * C)) (hD : IsInt (piG * D)) (hAC : IsInt (A + C)) (hBD : IsInt (B + D))
    (hAB : IsInt (A + B)) (hCD : IsInt (C + D)) (hS : IsInt ((A + B + C + D) * piInv)) :
    IsIntMat4 (eBinv * (piG • blk 1 2 A B C D) * eB) := by
  rw [smul_blk_12]
  intro i j
  fin_cases i <;> fin_cases j
  · convert isInt_of_den (1) (1) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (0) (0) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (0) (0) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (0) (0) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert (((((((isInt_of_den (-1) (1)).mul hA).add ((isInt_of_den (-1) (1)).mul hB)).add ((isInt_of_den (-1) (1)).mul hC)).add ((isInt_of_den (-1) (1)).mul hD)).add ((isInt_of_den (1) (0)).mul hAB)).add ((isInt_of_den (1) (0)).mul hCD)).add (isInt_of_den (2) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert (((isInt_of_den (1) (0)).mul hA).add ((isInt_of_den (1) (0)).mul hC)).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert (((((isInt_of_den (-1) (0)).mul hA).add ((isInt_of_den (1) (0)).mul hB)).add ((isInt_of_den (-1) (0)).mul hC)).add ((isInt_of_den (1) (0)).mul hD)).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (0) (0) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((((isInt_of_den (-1) (1)).mul hC).add ((isInt_of_den (-1) (1)).mul hD)).add ((isInt_of_den (1) (0)).mul hCD)).add (isInt_of_den (1) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((isInt_of_den (1) (0)).mul hC).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert (((isInt_of_den (-1) (0)).mul hC).add ((isInt_of_den (1) (0)).mul hD)).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (0) (0) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((isInt_of_den (1) (0)).mul hS).add (isInt_of_den (-1) (1)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((((((((isInt_of_den (-1) (1)).mul hA).add ((isInt_of_den (-1) (1)).mul hB)).add ((isInt_of_den (-1) (1)).mul hC)).add ((isInt_of_den (-1) (1)).mul hD)).add ((isInt_of_den (1) (0)).mul hBD)).add ((isInt_of_den (1) (0)).mul hAB)).add ((isInt_of_den (1) (0)).mul hCD)).add (isInt_of_den (1) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert (((((isInt_of_den (-1) (1)).mul hB).add ((isInt_of_den (-1) (1)).mul hD)).add ((isInt_of_den (1) (0)).mul hAB)).add ((isInt_of_den (1) (0)).mul hCD)).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (1) (1) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring

theorem int_blk_13 {A B C D : GaussRat} (hA : IsInt (piG * A)) (hB : IsInt (piG * B))
    (hC : IsInt (piG * C)) (hD : IsInt (piG * D)) (hAC : IsInt (A + C)) (hBD : IsInt (B + D))
    (hAB : IsInt (A + B)) (hCD : IsInt (C + D)) (hS : IsInt ((A + B + C + D) * piInv)) :
    IsIntMat4 (eBinv * (piG • blk 1 3 A B C D) * eB) := by
  rw [smul_blk_13]
  intro i j
  fin_cases i <;> fin_cases j
  · convert (((isInt_of_den (1) (0)).mul hC).add ((isInt_of_den (1) (0)).mul hD)).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((isInt_of_den (-1) (-1)).mul hC).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((isInt_of_den (1) (1)).mul hC).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (0) (0) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((((((isInt_of_den (-1) (1)).mul hA).add ((isInt_of_den (-1) (1)).mul hB)).add ((isInt_of_den (1) (-1)).mul hC)).add ((isInt_of_den (1) (-1)).mul hD)).add ((isInt_of_den (1) (0)).mul hAB)).add (isInt_of_den (-1) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert (((isInt_of_den (1) (0)).mul hA).add ((isInt_of_den (-2) (0)).mul hC)).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert (((isInt_of_den (-1) (0)).mul hA).add ((isInt_of_den (2) (0)).mul hC)).add (isInt_of_den (1) (1)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (0) (0) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((isInt_of_den (1) (0)).mul hCD).add (isInt_of_den (-1) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((isInt_of_den (-1) (0)).mul hC).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((isInt_of_den (1) (0)).mul hC).add (isInt_of_den (1) (1)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (0) (0) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((((isInt_of_den (0) (2)).mul hC).add ((isInt_of_den (0) (2)).mul hD)).add ((isInt_of_den (1) (0)).mul hS)).add (isInt_of_den (1) (-1)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((((((((isInt_of_den (-1) (1)).mul hA).add ((isInt_of_den (-1) (1)).mul hB)).add ((isInt_of_den (1) (-1)).mul hC)).add ((isInt_of_den (-1) (1)).mul hD)).add ((isInt_of_den (1) (0)).mul hBD)).add ((isInt_of_den (1) (0)).mul hAB)).add ((isInt_of_den (1) (0)).mul hCD)).add (isInt_of_den (1) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert (((((((isInt_of_den (-1) (1)).mul hB).add ((isInt_of_den (-2) (2)).mul hC)).add ((isInt_of_den (-1) (1)).mul hD)).add ((isInt_of_den (1) (0)).mul hBD)).add ((isInt_of_den (1) (0)).mul hAB)).add ((isInt_of_den (1) (0)).mul hCD)).add (isInt_of_den (-1) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (1) (1) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring

theorem int_blk_23 {A B C D : GaussRat} (hA : IsInt (piG * A)) (hB : IsInt (piG * B))
    (hC : IsInt (piG * C)) (hD : IsInt (piG * D)) (hAC : IsInt (A + C)) (hBD : IsInt (B + D))
    (hAB : IsInt (A + B)) (hCD : IsInt (C + D)) (hS : IsInt ((A + B + C + D) * piInv)) :
    IsIntMat4 (eBinv * (piG • blk 2 3 A B C D) * eB) := by
  rw [smul_blk_23]
  intro i j
  fin_cases i <;> fin_cases j
  · convert (((isInt_of_den (1) (0)).mul hC).add ((isInt_of_den (1) (0)).mul hD)).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (0) (0) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((isInt_of_den (-1) (-1)).mul hC).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (0) (0) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((((((isInt_of_den (-1) (1)).mul hA).add ((isInt_of_den (-1) (1)).mul hB)).add ((isInt_of_den (1) (-1)).mul hC)).add ((isInt_of_den (1) (-1)).mul hD)).add ((isInt_of_den (1) (0)).mul hAB)).add (isInt_of_den (-1) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (1) (1) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert (((isInt_of_den (1) (0)).mul hA).add ((isInt_of_den (-2) (0)).mul hC)).add (isInt_of_den (-1) (-1)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (0) (0) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert (((((isInt_of_den (-1) (1)).mul hA).add ((isInt_of_den (-1) (1)).mul hB)).add ((isInt_of_den (1) (0)).mul hAB)).add ((isInt_of_den (1) (0)).mul hCD)).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (0) (0) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert (((isInt_of_den (1) (0)).mul hA).add ((isInt_of_den (-1) (0)).mul hC)).add (isInt_of_den (0) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (0) (0) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((((isInt_of_den (0) (2)).mul hC).add ((isInt_of_den (0) (2)).mul hD)).add ((isInt_of_den (1) (0)).mul hS)).add (isInt_of_den (1) (-1)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (0) (0) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert ((((((((isInt_of_den (-1) (1)).mul hA).add ((isInt_of_den (-1) (1)).mul hB)).add ((isInt_of_den (1) (-1)).mul hC)).add ((isInt_of_den (-1) (1)).mul hD)).add ((isInt_of_den (1) (0)).mul hBD)).add ((isInt_of_den (1) (0)).mul hAB)).add ((isInt_of_den (1) (0)).mul hCD)).add (isInt_of_den (1) (0)) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring
  · convert isInt_of_den (1) (1) using 1
    ext <;> simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four, piG, piInv] <;> try ring

theorem pair_cover : ∀ S : Finset (Fin 4), S.card ≤ 2 → ∃ p q : Fin 4, p < q ∧ S ⊆ {p, q} := by
  decide

theorem eq_blk {G : Mat 4} {p q : Fin 4} (hpq : p ≠ q) (hS : SupportedOn G {p, q}) :
    G = blk p q (G p p) (G p q) (G q p) (G q q) := by
  refine Matrix.ext fun i j => ?_
  simp only [blk, Matrix.of_apply]
  split_ifs with h1 h2 h3 h4
  · rw [h1.1, h1.2]
  · rw [h2.1, h2.2]
  · rw [h3.1, h3.2]
  · rw [h4.1, h4.2]
  · refine hS i j ?_
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hc
    push Not at hc
    rcases hc with ⟨hi | hi, hj | hj⟩ <;> simp_all

theorem sc_one_of_int {G : Mat 4} (h : IsIntMat4 (eBinv * (piG • G) * eB)) :
    sc 1 (actM G E0) ≤ E0 := by
  rintro _ ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
  refine mem_E0.2 ?_
  have := isInt_mulVec h hy
  convert this using 1
  show eBinv *ᵥ (sM (piG ^ 1) *ᵥ (G *ᵥ (eB *ᵥ y))) = _
  rw [sM_mulVec, pow_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    smul_mulVec]

/-- **A two-level unitary maps `E0` into `π⁻¹ E0`.** -/
theorem sc_one_twoLevel {G : Mat 4} (hG : TwoLevelUnitary G) : sc 1 (actM G E0) ≤ E0 := by
  have hlev := twoLevel_levLe hG
  obtain ⟨hU, S, hS, hsupp⟩ := hG
  obtain ⟨p, q, hpq, hSpq⟩ := pair_cover S hS
  have hne : p ≠ q := ne_of_lt hpq
  have hsupp' := hsupp.mono hSpq
  have hzero : ∀ k j, k ≠ p → k ≠ q → k ≠ j → G k j = 0 := fun k j hkp hkq hkj => by
    rw [hsupp' k j (Or.inl (by simp [hkp, hkq])), Matrix.one_apply_ne hkj]
  have hzero' : ∀ k j, k ≠ p → k ≠ q → k ≠ j → G j k = 0 := fun k j hkp hkq hkj => by
    rw [hsupp' j k (Or.inr (by simp [hkp, hkq])), Matrix.one_apply_ne (Ne.symm hkj)]
  have col : ∀ j, j = p ∨ j = q → (G p j).norm + (G q j).norm = 1 := by
    intro j hj
    rw [← column_norm_sum hU j, Fintype.sum_eq_add p q hne]
    intro c ⟨hcp, hcq⟩
    rw [hzero c j hcp hcq (by rcases hj with rfl | rfl <;> assumption), norm_zero]
  have row : ∀ i, i = p ∨ i = q → (G i p).norm + (G i q).norm = 1 := by
    intro i hi
    rw [← column_norm_sum (unitary_ct_mem hU) i, Fintype.sum_eq_add p q hne]
    · simp [conjTranspose_apply, norm_star]
    intro c ⟨hcp, hcq⟩
    rw [conjTranspose_apply, norm_star, hzero' c i hcp hcq (by rcases hi with rfl | rfl <;> assumption),
      norm_zero]
  have orth : star (G p p) * G p q + star (G q p) * G q q = 0 := by
    have := congrFun (congrFun (unitary_ct_mul hU) p) q
    rw [Matrix.mul_apply, Matrix.one_apply_ne hne, Fintype.sum_eq_add p q hne] at this
    · simpa [conjTranspose_apply] using this
    intro c ⟨hcp, hcq⟩
    rw [conjTranspose_apply, hzero c p hcp hcq hcp, star_zero, zero_mul]
  have hA : IsInt (piG * G p p) := by simpa using hlev p p
  have hB : IsInt (piG * G p q) := by simpa using hlev p q
  have hC : IsInt (piG * G q p) := by simpa using hlev q p
  have hD : IsInt (piG * G q q) := by simpa using hlev q q
  obtain ⟨hAC, hBD, hAB, hCD, hSum⟩ := block_facts hA hB hC hD (col p (Or.inl rfl))
    (col q (Or.inr rfl)) (row p (Or.inl rfl)) (row q (Or.inr rfl)) orth
  refine sc_one_of_int ?_
  rw [eq_blk hne hsupp']
  fin_cases p <;> fin_cases q <;> simp at hpq
  · exact int_blk_01 hA hB hC hD hAC hBD hAB hCD hSum
  · exact int_blk_02 hA hB hC hD hAC hBD hAB hCD hSum
  · exact int_blk_03 hA hB hC hD hAC hBD hAB hCD hSum
  · exact int_blk_12 hA hB hC hD hAC hBD hAB hCD hSum
  · exact int_blk_13 hA hB hC hD hAC hBD hAB hCD hSum
  · exact int_blk_23 hA hB hC hD hAC hBD hAB hCD hSum

/-- **Two-level unitaries are letters `Near 1`.** -/
theorem near_one_of_twoLevel {G : Mat 4} (hG : TwoLevelUnitary G) : Near 1 (⟨G, hG.1⟩ : U4) := by
  refine ⟨sc_one_twoLevel hG, ?_⟩
  have := actM_mono (g := G) (sc_one_twoLevel (twoLevel_conjTranspose hG))
  rw [sc_actM, actM_inv_actM ⟨G, hG.1⟩] at this
  exact this

theorem near_XX_k {k : ℕ} {a g : U4} (h : Near k (a⁻¹ * g)) : Near k ((X a)⁻¹ * X g) := by
  rw [near_iff, pt_X, pt_X]; exact ((near_iff a g).1 h).XL

end TwoLevel.Bounded
