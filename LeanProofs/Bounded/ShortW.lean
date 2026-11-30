import LeanProofs.Bounded.Short
import LeanProofs.Generation.Weight

/-!
# Short words, counted in gates

Each move of a unit vector is a single gate (`gate x y` is a quasi-reflection along `y - x`,
supported on the two coordinates that change).  So the short words of `Short.lean` have weight
at most their number of moves plus `2` for the final two-level unitary:

* `short_level_w`: a unitary on four wires with `πˡ g` integral has a word of weight at most
  `5 ℓ + 17`.
-/

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix

theorem isGt_gate {n : ℕ} {x y : Fin n → GaussRat} (hne : x ≠ y) (hxy : inner x x = inner y y)
    (hc : (diffSet x y).card ≤ 2) : IsGt (gate x y) := by
  refine ⟨y - x, gateMu x y, star_gateMu_mul_self hne hxy, le_trans (Finset.card_le_card ?_) hc,
    rfl⟩
  intro k hk
  rw [mem_supp] at hk
  simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and]
  intro h; exact hk (by simp [h])

/-- `k` moves are a word of at most `k` gates supported on `S`. -/
theorem RN.wordG {n : ℕ} {S : Finset (Fin n)} {k : ℕ} {x y : Fin n → GaussRat} (h : RN S k x y) :
    ∃ l : List (Mat n), l.length ≤ k ∧
      (∀ G ∈ l, TwoLevelUnitary G ∧ SupportedOn G S ∧ IsGt G) ∧ l.prod *ᵥ x = y := by
  induction h with
  | refl k x => exact ⟨[], by simp, by simp, by simp⟩
  | @step k x y z hxy _ ih =>
    obtain ⟨l, hl, hG, hw⟩ := ih
    by_cases he : x = y
    · exact ⟨l, by omega, hG, he ▸ hw⟩
    obtain ⟨hx, hy, hc, hS⟩ := hxy
    have hi := inner_self_eq_of_unit hx hy
    refine ⟨l ++ [gate x y], by simp; omega, fun G hG' => ?_, ?_⟩
    · rcases List.mem_append.mp hG' with hG' | hG'
      · exact hG G hG'
      · rw [List.mem_singleton.mp hG']
        exact ⟨⟨gate_mem_unitaryGroup he hi, (gate_isLevel x y).mono hc⟩,
          (gate_supportedOn x y).mono hS, isGt_gate he hi hc⟩
    · rw [List.prod_append, List.prod_singleton, ← mulVec_mulVec, gate_mulVec he hi, hw]

theorem wlen_ct_rev {n : ℕ} (l : List (Mat n)) : wlen ((l.map (·ᴴ)).reverse) = wlen l := by
  simp [wlen, List.sum_reverse, Function.comp_def, wt_conjTranspose]

/-- **Short words, in gates.**  A unitary on four wires with `πˡ g` integral is a product of
two-level unitaries of total weight at most `5 ℓ + 17`. -/
theorem short_level_w (ℓ : ℕ) {g : Mat 4} (hU : g ∈ unitaryGroup (Fin 4) GaussRat)
    (hg : LevLe ℓ g) :
    ∃ l : List (Mat 4), wlen l ≤ 5 * ℓ + 17 ∧ (∀ G ∈ l, TwoLevelUnitary G) ∧ l.prod = g := by
  -- column `3`
  have hx : IsUnitVec (g *ᵥ GaussRat.e 3) := isUnitVec_unitary hU (isUnitVec_single 3)
  obtain ⟨W₁, hl₁, hW₁, hW₁x⟩ := (steer_level ℓ hx fun i => by
    rw [TwoLevel.Bridge.mulVec_e_apply]; simpa using hg i 3).wordG
  have hW₁' : OnW Finset.univ W₁ := fun G hG => ⟨(hW₁ G hG).1, (hW₁ G hG).2.1⟩
  have hW₁U : W₁.prod ∈ unitaryGroup (Fin 4) GaussRat := OnW.prod_mem hW₁'
  set g₁ := W₁.prod * g
  have hg₁U : g₁ ∈ unitaryGroup (Fin 4) GaussRat := Submonoid.mul_mem _ hW₁U hU
  have hfix₁ : g₁ *ᵥ GaussRat.e 3 = GaussRat.e 3 := by rw [← mulVec_mulVec, hW₁x]
  have hlev₁ : LevLe (2 * ℓ + 6 + ℓ) g₁ :=
    ((levLe_list_prod fun G hG => twoLevel_levLe (hW₁ G hG).1).mono hl₁).mul hg
  have hS₁ := TwoLevel.Bridge.supportedOn_erase hg₁U (supportedOn_univ g₁) hfix₁
  -- column `2`, on wires `0, 1, 2`
  have hx₂ : IsUnitVec (g₁ *ᵥ GaussRat.e 2) := isUnitVec_unitary hg₁U (isUnitVec_single 2)
  have h3 : (g₁ *ᵥ GaussRat.e 2) 3 = 0 := by
    rw [TwoLevel.Bridge.mulVec_e_apply, hS₁ 3 2 (Or.inl (by simp))]; rfl
  obtain ⟨W₂, hl₂, hW₂, hW₂x⟩ := (steer_three_wires (2 * ℓ + 6 + ℓ) hx₂ h3 fun i => by
    rw [TwoLevel.Bridge.mulVec_e_apply]; exact hlev₁ i 2).wordG
  have hW₂' : OnW (Finset.univ.erase 3) W₂ := fun G hG => ⟨(hW₂ G hG).1, (hW₂ G hG).2.1⟩
  have hW₂U : W₂.prod ∈ unitaryGroup (Fin 4) GaussRat := OnW.prod_mem hW₂'
  set g₂ := W₂.prod * g₁
  have hg₂U : g₂ ∈ unitaryGroup (Fin 4) GaussRat := Submonoid.mul_mem _ hW₂U hg₁U
  have hfix₂ : g₂ *ᵥ GaussRat.e 2 = GaussRat.e 2 := by rw [← mulVec_mulVec, hW₂x]
  have hS₂ := TwoLevel.Bridge.supportedOn_erase hg₂U ((OnW.prod_supportedOn hW₂').mul hS₁) hfix₂
  have hg₂ : TwoLevelUnitary g₂ := ⟨hg₂U, _, by decide, hS₂⟩
  -- assemble
  refine ⟨(W₁.map (·ᴴ)).reverse ++ (W₂.map (·ᴴ)).reverse ++ [g₂], ?_, ?_, ?_⟩
  · rw [wlen_append, wlen_append, wlen_ct_rev, wlen_ct_rev,
      wlen_of_isGt (fun G hG => (hW₁ G hG).2.2), wlen_of_isGt (fun G hG => (hW₂ G hG).2.2),
      wlen_singleton]
    have := wt_le_two g₂
    omega
  · intro G hG
    simp only [List.mem_append, List.mem_reverse, List.mem_map, List.mem_singleton] at hG
    rcases hG with (⟨G', hG', rfl⟩ | ⟨G', hG', rfl⟩) | rfl
    · exact twoLevel_conjTranspose (hW₁ G' hG').1
    · exact twoLevel_conjTranspose (hW₂ G' hG').1
    · exact hg₂
  · rw [List.prod_append, List.prod_append, List.prod_singleton, prod_ct, prod_ct]
    simp only [g₂, g₁]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ W₂.prod, unitary_ct_mul hW₂U, Matrix.mul_one,
      ← Matrix.mul_assoc, unitary_ct_mul hW₁U, Matrix.one_mul]

end TwoLevel.Bounded
