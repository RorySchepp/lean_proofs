import LeanProofs.Paper.Pass

/-!
# §9 The normal form and the main theorem

* Proposition 9.1 (normal form) `Ind.normal`;
* Corollary 9.2 (induction step) `Ind.step`;
* Theorem 1.8 (main theorem) `Paper.main`: two circuits with the same matrix are congruent,
  by moves on at most four wires.
-/

namespace Paper

open GaussRat Matrix

variable {n : ℕ}

namespace Ind

variable (D : Ind n)

/-- `col(e_t) = N_{e_t}` has matrix `1` and lies on `S'` (`C_1 = ∅`). -/
theorem col_e : Circuit.On (D.col (e D.t)) D.S' ∧ ⟦D.col (e D.t)⟧ = 1 := by
  have h1 : (e D.t : Fin n → K) D.t = 1 := Pi.single_eq_same _ _
  have hC := D.C_spec (c := 1) (by simp)
  rw [D.v_one] at hC
  have hN := D.N_spec D.unitOn_e
  rw [h1, D.v_one] at hN
  have hdiff : diffSet (e D.t) (e D.t : Fin n → K) = ∅ := by simp [diffSet]
  rw [hdiff] at hC
  refine ⟨?_, ?_⟩
  · rw [col, h1]
    exact (hC.1.mono (Finset.empty_subset _)).append hN.1
  · rw [col, Circuit.mat_append, h1, hC.2, hN.2, h_self, mul_one]

/-- **Proposition 9.1 (normal form).**  If a circuit `w` on `S` sends `e_t` to `u`, then
`w ≡ L col(u)` for a circuit `L` on `S'`.

Proof: `col(e_t) = N_{e_t} ≡ ∅` by `P(S')`; then pass the gates one at a time (Lemma 8.2), with
`u_k = ⟦s₁ ⋯ s_k⟧ e_t`. -/
theorem normal {w : Circuit n} (hw : w.On D.S) :
    ∃ L : Circuit n, L.On D.S' ∧ w ≡ L ++ D.col (⟦w⟧ *ᵥ e D.t) := by
  induction w using List.reverseRecOn with
  | nil =>
    obtain ⟨hon, hm⟩ := D.col_e
    refine ⟨[], Circuit.On.nil, ?_⟩
    simp only [Circuit.mat_nil, one_mulVec, List.nil_append]
    exact D.IH _ _ Circuit.On.nil hon (by rw [hm, Circuit.mat_nil])
  | append_singleton w s ih =>
    rw [Circuit.on_append, Circuit.on_singleton] at hw
    obtain ⟨L, hL, h⟩ := ih hw.1
    have hu : D.UnitOn (⟦w⟧ *ᵥ e D.t) := D.unitOn_mulVec D.unitOn_e hw.1
    obtain ⟨L', hL', h'⟩ := D.pass hu hw.2
    refine ⟨L ++ L', hL.append hL', ?_⟩
    rw [Circuit.mat_concat, ← mulVec_mulVec]
    have h1 : w ++ [s] ≡ L ++ (D.col (⟦w⟧ *ᵥ e D.t) ++ [s]) := by
      simpa [List.append_assoc] using h.append_right [s]
    exact h1.trans (by simpa [List.append_assoc] using h'.append_left L)

/-- **Corollary 9.2 (induction step).**  If `P(S')` holds, so does `P(S)`: with `u = ⟦w⟧ e_t`,
Proposition 9.1 gives `L, L'` with `⟦L⟧ = ⟦col(u)⟧⁻¹⟦w⟧ = ⟦L'⟧`, and `P(S')` joins them. -/
theorem step : P D.S := by
  intro w w' hw hw' hm
  obtain ⟨L, hL, h⟩ := D.normal hw
  obtain ⟨L', hL', h'⟩ := D.normal hw'
  rw [← hm] at h'
  have hLL : ⟦L⟧ = ⟦L'⟧ := by
    set u := ⟦w⟧ *ᵥ e D.t
    have e1 := h.mat_eq
    have e2 := h'.mat_eq
    rw [Circuit.mat_append] at e1 e2
    have hcU := Circuit.mat_mem (D.col u)
    have e3 : ⟦D.col u⟧ * ⟦L⟧ = ⟦D.col u⟧ * ⟦L'⟧ := by rw [← e1, ← e2]; exact hm
    calc ⟦L⟧ = ⟦D.col u⟧ᴴ * (⟦D.col u⟧ * ⟦L⟧) := by
          rw [← mul_assoc, unitary_ct_mul hcU, one_mul]
      _ = ⟦D.col u⟧ᴴ * (⟦D.col u⟧ * ⟦L'⟧) := by rw [e3]
      _ = ⟦L'⟧ := by rw [← mul_assoc, unitary_ct_mul hcU, one_mul]
  have hL'' : L ≡ L' := D.IH L L' hL hL' hLL
  exact h.trans ((hL''.append_right _).trans h'.symm)

end Ind

/-- `P(S)` for `|S| ≤ 4`: one window. -/
theorem P_of_card_le {S : Finset (Fin n)} (hS : S.card ≤ 4) : P S :=
  fun _ _ hw hw' hm => Congr.window hS hw hw' hm

/-- `P(S)` for every set of wires: `P(S_4)` by window, and `P(S_{k-1}) ⇒ P(S_k)` by
Corollary 9.2. -/
theorem P_all (S : Finset (Fin n)) : P S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hS : S.card ≤ 4
    · exact P_of_card_le hS
    push_neg at hS
    obtain ⟨t, ht⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    have hS' : 4 ≤ (S.erase t).card := by rw [Finset.card_erase_of_mem ht]; omega
    obtain ⟨q, hq, r, hr, hqr⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.erase t).card)
    have hsub : ({q, r} : Finset (Fin n)) ⊆ S.erase t := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hq
      · exact hr
    have hS'' : 1 < (S.erase t \ {q, r}).card := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hqr]; omega
    obtain ⟨r₁, h₁, r₂, h₂, h₁₂⟩ := Finset.one_lt_card.mp hS''
    exact Ind.step
      { S := S, t := t, q := q, r := r, r₁ := r₁, r₂ := r₂, ht := ht, hq := hq, hr := hr,
        hqr := hqr, h₁ := h₁, h₂ := h₂, h₁₂ := h₁₂,
        IH := ih _ (Finset.erase_ssubset ht) }

/-- **Theorem 1.8 (main theorem).**  If `w, w'` are circuits on `n` wires with `⟦w⟧ = ⟦w'⟧`,
then `w ≡ w'`: they are joined by moves, each on at most four wires. -/
theorem main {w w' : Circuit n} (h : ⟦w⟧ = ⟦w'⟧) : w ≡ w' :=
  P_all Finset.univ w w' (fun _ _ => Finset.subset_univ _) (fun _ _ => Finset.subset_univ _) h

end Paper
