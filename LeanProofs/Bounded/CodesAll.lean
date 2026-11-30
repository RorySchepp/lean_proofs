import LeanProofs.Bounded.CodesData

/-!
# All self-dual neighbours of `E0`: the finite combinatorics

As in `Codes.lean`, but without assuming that the lattice is even: every set of codes closed
under the operations that an integral self-dual `Z` with `π E0 ≤ Z ≤ π⁻¹ E0` induces contains
the generators of one of the 46 even lattices of `nbrData` or of the 105 odd lattices of
`oddData` (`classifyAll`).
-/

namespace TwoLevel.Bounded.Codes

theorem mem_all_of_mask {T : List ℕ} (h : (allData.map Prod.fst).contains (maskOf T) = true) :
    ∃ p ∈ allData, ∀ g ∈ p.2, g ∈ T := by
  rw [List.contains_iff_mem, List.mem_map] at h
  obtain ⟨p, hp, hpT⟩ := h
  refine ⟨p, hp, fun g hg => ?_⟩
  have := check_gensA
  rw [List.all_eq_true] at this
  have h2 := this p hp
  rw [List.all_eq_true] at h2
  have h3 := h2 g hg
  rw [hpT, testBit_maskOf] at h3
  exact h3

theorem mem_goodAll {u : ℕ} (hu : u < 256) (h0 : bar u ≠ 0) (hb : BZ u u = true) :
    u ∈ goodAll := by
  rw [goodAll_eq]; simp [hu, h0, hb]

/-- **Classification of self-dual neighbours of `E0`, combinatorial form.** -/
theorem classifyAll (S : ℕ → Prop) (hlt : ∀ c, S c → c < 256)
    (hxor : ∀ c d, S c → S d → S (c ^^^ d)) (hti : ∀ c, S c → S (ti c))
    (hiso : ∀ c d, S c → S d → BZ c d = true)
    (hmax : ∀ c, c < 256 → (∀ s, S s → BZ c s = true) → S c) :
    ∃ p ∈ allData, ∀ g ∈ p.2, S g := by
  have hi : ∀ w < 16, (∀ s, S s → bb w (bar s) = true) → S (eps (liftbar w)) :=
    fun w hw h => hmax _ (eps_liftbar_lt hw) (fun s hs => by rw [bb_of_bar hw (hlt s hs)]; exact h s hs)
  by_cases hA : ∀ s, S s → bar s = 0
  · refine ⟨allData.head (by simp [allData, nbrData]), List.head_mem _, ?_⟩
    have hgen : (allData.head (by simp [allData, nbrData])).2 = [3, 12, 48, 192] := by
      decide +kernel
    rw [hgen, ← eps_liftbar_one]
    have hall : ∀ w < 16, S (eps (liftbar w)) :=
      fun w hw => hi w hw (fun s hs => by rw [hA s hs]; exact bb_zero hw)
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hall 1 (by norm_num)
    · exact hall 2 (by norm_num)
    · exact hall 4 (by norm_num)
    · exact hall 8 (by norm_num)
  push Not at hA
  obtain ⟨u, hu, hu0⟩ := hA
  have h0 : S 0 := by simpa using hxor u u hu hu
  have hsp : ∀ x ∈ [0, u, ti u, u ^^^ ti u], S x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h0
    · exact hu
    · exact hti _ hu
    · exact hxor _ _ hu (hti _ hu)
  have hgood := mem_goodAll (hlt u hu) hu0 (hiso u u hu hu)
  by_cases hB : ∀ s, S s → bar s = 0 ∨ bar s = bar u
  · have hc := check_c1A
    rw [List.all_eq_true] at hc
    obtain ⟨p, hp, hpT⟩ := mem_all_of_mask (hc u hgood)
    refine ⟨p, hp, fun g hg => ?_⟩
    have hgT := hpT g hg
    simp only [T1, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at hgT
    obtain ⟨x, hx, w, ⟨hw, hwb⟩, rfl⟩ := hgT
    refine hxor _ _ (hsp x hx) (hi w hw (fun s hs => ?_))
    rcases hB s hs with h | h
    · rw [h]; exact bb_zero hw
    · rw [h]; exact hwb
  · push Not at hB
    obtain ⟨v, hv, hv0, hvu⟩ := hB
    have hgood' := mem_goodAll (hlt v hv) hv0 (hiso v v hv hv)
    have hc := check_c2A
    rw [List.all_eq_true] at hc
    have hc' := hc u hgood
    rw [List.all_eq_true] at hc'
    have hc'' := hc' v hgood'
    have hne : (bar v != bar u) = true := bne_iff_ne.2 hvu
    rw [hiso u v hu hv, hne] at hc''
    simp only [Bool.and_true, Bool.not_true, Bool.false_or] at hc''
    obtain ⟨p, hp, hpT⟩ := mem_all_of_mask hc''
    refine ⟨p, hp, fun g hg => ?_⟩
    have hgT := hpT g hg
    simp only [T2, List.mem_flatMap, List.mem_map] at hgT
    obtain ⟨x, hx, y, hy, rfl⟩ := hgT
    refine hxor _ _ (hsp x hx) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact h0
    · exact hv
    · exact hti _ hv
    · exact hxor _ _ hv (hti _ hv)

end TwoLevel.Bounded.Codes
