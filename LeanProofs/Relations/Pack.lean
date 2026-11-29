import LeanProofs.Relations.Support

/-!
# Packing mass into two coordinates

`packA m`, `packB m`: Gaussian rationals whose norms add up to `m ≥ 0` (every nonnegative
rational is a sum of four rational squares, by Lagrange's theorem); `pack q r m` places them on wires `q, r`.  Also
the mass `∑_{k ∈ R} |u k|²` of a vector on a set of wires.
-/

namespace GaussRat

open Matrix

variable {n : ℕ}

theorem exists_two_norms {m : ℚ} (hm : 0 ≤ m) : ∃ a b : GaussRat, a.norm + b.norm = m := by
  obtain ⟨α, β, γ, δ, h⟩ := Nat.sum_four_squares (m.num.natAbs * m.den)
  refine ⟨⟨α / m.den, β / m.den⟩, ⟨γ / m.den, δ / m.den⟩, ?_⟩
  have hd : (m.den : ℚ) ≠ 0 := by positivity
  have hp : ((m.num.natAbs : ℕ) : ℚ) = m.num := by
    have h0 : 0 ≤ m.num := Rat.num_nonneg.mpr hm
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast h0)]
  have hq : (α : ℚ) ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2 = (m.num.natAbs : ℚ) * m.den := by
    exact_mod_cast h
  calc GaussRat.norm ⟨α / m.den, β / m.den⟩ + GaussRat.norm ⟨γ / m.den, δ / m.den⟩
      = ((α : ℚ) ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2) / m.den ^ 2 := by
        simp only [norm_apply]; field_simp; ring
    _ = m.num / m.den := by rw [hq, hp]; field_simp
    _ = m := Rat.num_div_den m

noncomputable def packA (m : ℚ) : GaussRat :=
  if h : 0 ≤ m then (exists_two_norms h).choose else 0

noncomputable def packB (m : ℚ) : GaussRat :=
  if h : 0 ≤ m then (exists_two_norms h).choose_spec.choose else 0

theorem packA_norm_add {m : ℚ} (hm : 0 ≤ m) : (packA m).norm + (packB m).norm = m := by
  simp only [packA, packB, hm, ↓reduceDIte]
  exact (exists_two_norms hm).choose_spec.choose_spec

noncomputable def pack (q r : Fin n) (m : ℚ) : Fin n → GaussRat :=
  Pi.single q (packA m) + Pi.single r (packB m)

theorem nrmSq_add_of_disjoint {x y : Fin n → GaussRat} (h : ∀ k, x k = 0 ∨ y k = 0) :
    nrmSq (x + y) = nrmSq x + nrmSq y := by
  unfold nrmSq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases h k with h | h <;> simp [h]

theorem inner_eq_zero_of_disjoint {x y : Fin n → GaussRat} (h : ∀ k, x k = 0 ∨ y k = 0) :
    inner x y = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases h k with h | h <;> simp [h]

theorem single_disjoint {q r : Fin n} (hqr : q ≠ r) (a b : GaussRat) :
    ∀ k, (Pi.single q a : Fin n → GaussRat) k = 0 ∨ (Pi.single r b : Fin n → GaussRat) k = 0 := by
  intro k
  by_cases hk : k = q
  · subst hk; right; simp [hqr]
  · left; simp [hk]

theorem nrmSq_pack {q r : Fin n} (hqr : q ≠ r) {m : ℚ} (hm : 0 ≤ m) : nrmSq (pack q r m) = m := by
  rw [pack, nrmSq_add_of_disjoint (single_disjoint hqr _ _), nrmSq_single, nrmSq_single,
    packA_norm_add hm]

theorem pack_apply_of_ne {q r k : Fin n} (hq : k ≠ q) (hr : k ≠ r) (m : ℚ) : pack q r m k = 0 := by
  simp [pack, hq, hr]

theorem supp_pack {q r : Fin n} {m : ℚ} : supp (pack q r m) ⊆ {q, r} := by
  intro k hk
  rw [mem_supp] at hk
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_contra h
  push Not at h
  exact hk (pack_apply_of_ne h.1 h.2 m)

theorem pack_zero {q r : Fin n} : pack q r (0 : ℚ) = 0 := by
  have h := packA_norm_add (le_refl (0 : ℚ))
  have ha := norm_nonneg (packA 0)
  have hb := norm_nonneg (packB 0)
  have ha' : packA 0 = 0 := norm_eq_zero.mp (by linarith)
  have hb' : packB 0 = 0 := norm_eq_zero.mp (by linarith)
  simp [pack, ha', hb']

def mass (u : Fin n → GaussRat) (R : Finset (Fin n)) : ℚ := ∑ k ∈ R, (u k).norm

theorem mass_nonneg {u : Fin n → GaussRat} {R : Finset (Fin n)} : 0 ≤ mass u R :=
  Finset.sum_nonneg fun k _ => norm_nonneg (u k)

theorem norm_le_one {u : Fin n → GaussRat} (hu : IsUnitVec u) (k : Fin n) : (u k).norm ≤ 1 := by
  rw [← hu]
  exact Finset.single_le_sum (fun j _ => norm_nonneg (u j)) (Finset.mem_univ k)

theorem fixes_basis_of_fixes_plane {m : Mat n} {q r : Fin n} (hqr : q ≠ r) {a b : GaussRat}
    (hab : a.norm + b.norm ≠ 0)
    (hw : m *ᵥ (Pi.single q a + Pi.single r b) = Pi.single q a + Pi.single r b)
    (hz : m *ᵥ (Pi.single q (-star b) + Pi.single r (star a)) =
      Pi.single q (-star b) + Pi.single r (star a)) :
    m *ᵥ e q = e q ∧ m *ᵥ e r = e r := by
  set w : Fin n → GaussRat := Pi.single q a + Pi.single r b
  set z : Fin n → GaussRat := Pi.single q (-star b) + Pi.single r (star a)
  set N : GaussRat := ((a.norm + b.norm : ℚ) : GaussRat)
  have hN : N ≠ 0 := by
    intro h; exact hab (Rat.cast_eq_zero.mp h)
  have hNe : N = star a * a + star b * b := by
    simp only [N, star_mul_eq]; push_cast; ring
  have h1 : star a • w - b • z = N • e q := by
    funext k
    by_cases hk : k = q
    · subst hk; simp [w, z, hqr, hNe]; ring
    · by_cases hk' : k = r
      · subst hk'; simp [w, z, hk]; ring
      · simp [w, z, hk, hk']
  have h2 : star b • w + a • z = N • e r := by
    funext k
    by_cases hk : k = q
    · subst hk; simp [w, z, hqr]; ring
    · by_cases hk' : k = r
      · subst hk'; simp [w, z, hk, hNe]; ring
      · simp [w, z, hk, hk']
  have cancel : ∀ x y : Fin n → GaussRat, N • x = N • y → x = y := fun x y h =>
    funext fun k => mul_left_cancel₀ hN (by simpa using congrFun h k)
  constructor
  · apply cancel
    rw [← mulVec_smul, ← h1, mulVec_sub, mulVec_smul, mulVec_smul, hw, hz]
  · apply cancel
    rw [← mulVec_smul, ← h2, mulVec_add, mulVec_smul, mulVec_smul, hw, hz]

end GaussRat
