import LeanProofs.Generation.Gate

/-!
# Gate weights of two-level unitaries

A two-level unitary is at most two gates, and exactly one when it is itself a quasi-reflection
along a vector on at most two wires (`IsGt`).  Its *weight* `wt` is `1` or `2` accordingly, and
the weight of a word is `wlen`.
-/

namespace GaussRat

open Matrix

variable {n : ℕ}

/-- `G` is a single gate: a quasi-reflection along a vector on at most two wires. -/
def IsGt (G : Mat n) : Prop :=
  ∃ (d : Fin n → GaussRat) (μ : GaussRat), star μ * μ = 1 ∧ (supp d).card ≤ 2 ∧ G = quasiRefl d μ

open Classical in
/-- The weight of a two-level unitary: `1` for a gate, `2` otherwise. -/
noncomputable def wt (G : Mat n) : ℕ := if IsGt G then 1 else 2

/-- The weight of a word. -/
noncomputable def wlen (l : List (Mat n)) : ℕ := (l.map wt).sum

theorem wt_le_two (G : Mat n) : wt G ≤ 2 := by
  unfold wt; split_ifs <;> omega

theorem wt_of_isGt {G : Mat n} (h : IsGt G) : wt G = 1 := by
  simp [wt, h]

@[simp] theorem wlen_nil : wlen ([] : List (Mat n)) = 0 := rfl

@[simp] theorem wlen_cons (G : Mat n) (l : List (Mat n)) : wlen (G :: l) = wt G + wlen l := by
  simp [wlen]

@[simp] theorem wlen_append (l l' : List (Mat n)) : wlen (l ++ l') = wlen l + wlen l' := by
  simp [wlen]

theorem wlen_singleton (G : Mat n) : wlen [G] = wt G := by simp

theorem wlen_le (l : List (Mat n)) : wlen l ≤ 2 * l.length := by
  induction l with
  | nil => simp
  | cons G l ih => simp only [wlen_cons, List.length_cons]; have := wt_le_two G; omega

theorem wlen_of_isGt {l : List (Mat n)} (h : ∀ G ∈ l, IsGt G) : wlen l = l.length := by
  induction l with
  | nil => simp
  | cons G l ih =>
    rw [wlen_cons, wt_of_isGt (h G (by simp)), ih fun H hH => h H (by simp [hH])]
    simp; omega

theorem isGt_conjTranspose {G : Mat n} (h : IsGt G) : IsGt Gᴴ := by
  obtain ⟨d, μ, hμ, hd, rfl⟩ := h
  refine ⟨d, star μ, by rw [star_star, mul_comm]; exact hμ, hd, quasiRefl_conjTranspose d μ⟩

theorem isGt_conjTranspose_iff {G : Mat n} : IsGt Gᴴ ↔ IsGt G :=
  ⟨fun h => by simpa using isGt_conjTranspose h, isGt_conjTranspose⟩

theorem wt_conjTranspose (G : Mat n) : wt Gᴴ = wt G := by
  by_cases h : IsGt G
  · rw [wt_of_isGt h, wt_of_isGt (isGt_conjTranspose h)]
  · have h' : ¬ IsGt Gᴴ := fun h' => h (isGt_conjTranspose_iff.1 h')
    simp [wt, h, h']

end GaussRat
