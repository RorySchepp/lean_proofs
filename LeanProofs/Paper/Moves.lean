import LeanProofs.Paper.FourWire

/-!
# §6 Three rules for moves

* Definition 6.1 (inverse circuit) is `Circuit.inv` (in `Paper/Tools.lean`);
* Lemma 6.2 (**slide**) `Congr.slide`: circuits on disjoint wires commute up to moves;
* Lemma 6.3 (**window**) `Congr.window`: a circuit on at most four wires can be replaced by any
  circuit on the same wires with the same matrix;
* Lemma 6.4 (**cancel**) `Congr.cancel`, `Congr.cancel'`: `M M⁻¹ ≡ ∅ ≡ M⁻¹ M`.
-/

namespace Paper

open GaussRat Matrix

variable {n : ℕ}

namespace Congr

/-- **Lemma 6.3 (window).**  One move. -/
theorem window {s s' : Circuit n} {T : Finset (Fin n)} (hT : T.card ≤ 4) (hs : s.On T)
    (hs' : s'.On T) (hm : ⟦s⟧ = ⟦s'⟧) : s ≡ s' := of_move T hT hs hs' hm

/-- Two gates on disjoint wires commute: one move on the at most four wires of the two gates. -/
theorem swap_gates {g g' : Gate n} (h : Disjoint g.wires g'.wires) : [g, g'] ≡ [g', g] := by
  have hc : (g.wires ∪ g'.wires).card ≤ 4 :=
    (Finset.card_union_le _ _).trans (by have := g.card_wires_le; have := g'.card_wires_le; omega)
  refine window hc ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  · intro x hx
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Finset.subset_union_right
    · exact Finset.subset_union_left
  · simp only [Circuit.mat_cons, Circuit.mat_nil, Matrix.one_mul]
    exact (g.supportedOn.commute g'.supportedOn h).symm

/-- **Lemma 6.2 (slide).**  Circuits `w` and `w'` on disjoint sets of wires commute up to
moves, `w w' ≡ w' w`: swap one gate of `w` past one of `w'` at a time. -/
theorem slide {A B : Finset (Fin n)} (hAB : Disjoint A B) {w w' : Circuit n} (hw : w.On A)
    (hw' : w'.On B) : w ++ w' ≡ w' ++ w := by
  -- one gate of `w` past all of `w'`
  have one : ∀ g : Gate n, g.wires ⊆ A → ∀ w' : Circuit n, w'.On B → g :: w' ≡ w' ++ [g] := by
    intro g hg w' hw'
    induction w' with
    | nil => exact .refl _
    | cons g' w' ih =>
      rw [Circuit.on_cons] at hw'
      have h1 : g :: g' :: w' ≡ g' :: g :: w' := by
        simpa using (swap_gates (Finset.disjoint_of_subset_left hg
          (Finset.disjoint_of_subset_right hw'.1 hAB))).append_right w'
      exact h1.trans (by simpa using (ih hw'.2).append_left [g'])
  induction w with
  | nil => simpa using (rfl' : w' ≡ w')
  | cons g w ih =>
    rw [Circuit.on_cons] at hw
    have h1 : g :: w ++ w' ≡ g :: (w' ++ w) := by simpa using (ih hw.2).append_left [g]
    have h2 : g :: (w' ++ w) ≡ w' ++ [g] ++ w := by
      simpa using (one g hw.1 w' hw').append_right w
    exact h1.trans (by simpa using h2)

/-- `g g⁻¹ ≡ ∅`: one move on the wires of `g`. -/
theorem cancel_gate (g : Gate n) : [g, g.inv] ≡ [] := by
  refine window (T := g.wires) (g.card_wires_le.trans (by norm_num)) ?_ Circuit.On.nil ?_
  · intro x hx
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact le_rfl
    · rw [Gate.wires_inv]
  · simp only [Circuit.mat_cons, Circuit.mat_nil, Matrix.one_mul, Gate.mat_inv]
    exact unitary_ct_mul g.mat_mem

/-- **Lemma 6.4 (cancel).**  `M M⁻¹ ≡ ∅`: erase `g g⁻¹` from the middle out. -/
theorem cancel (w : Circuit n) : w ++ w.inv ≡ [] := by
  induction w with
  | nil => exact .refl _
  | cons g w ih =>
    rw [Circuit.inv_cons]
    have h1 : g :: w ++ (Circuit.inv w ++ [g.inv]) ≡ [g] ++ [] ++ [g.inv] := by
      simpa [List.append_assoc] using ih.congr [g] [g.inv]
    exact h1.trans (by simpa using cancel_gate g)

/-- **Lemma 6.4 (cancel).**  `M⁻¹ M ≡ ∅`. -/
theorem cancel' (w : Circuit n) : w.inv ++ w ≡ [] := by
  simpa [Circuit.inv_inv] using cancel w.inv

end Congr

end Paper
