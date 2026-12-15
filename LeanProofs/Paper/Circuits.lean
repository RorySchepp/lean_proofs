import LeanProofs.Relations.Support

/-!
# §1 Circuits and the main results

This is the first file of the paper layer, which follows
*Synthesis, and relations on four wires suffice* section by section:

| paper                         | Lean                                   |
|-------------------------------|----------------------------------------|
| §1 Circuits, main results     | `Paper/Circuits.lean`, `Paper/Main.lean` |
| §3 Three rules for matrices   | `Paper/Tools.lean`                     |
| §4 Synthesis                  | `Paper/Synthesis.lean`                 |
| §5 Four wires fixing a vector | `Paper/FourWire.lean`                  |
| §6 Three rules for moves      | `Paper/Moves.lean`                     |
| §7 The induction and pushing  | `Paper/Push.lean`                      |
| §8 Passing a gate             | `Paper/Pass.lean`                      |
| §9 Normal form, main theorem  | `Paper/Main.lean`                      |
| Appendix A Number theory      | `Paper/NumberTheory.lean`              |

Definitions 1.1–1.6 of the paper are here.

* Definition 1.1 (notation): `K = ℚ(i)` is `GaussRat`; `‖z‖²` is `GaussRat.norm z`; `⟨x|y⟩` is
  `GaussRat.inner x y = ∑ₖ x̄ₖ yₖ`; `‖x‖²` is `GaussRat.nrmSq x`; `†` is `ᴴ`; `Uₙ` is
  `unitaryGroup (Fin n) GaussRat`.
* Definition 1.2 (wires): the wires are `Fin n`, `e k = Pi.single k 1`.  A matrix supported on
  `T` is `GaussRat.SupportedOn g T` (it agrees with `1` off `T × T`; see `supportedOn_iff` for
  the paper's wording), a vector supported on `T` is `supp x ⊆ T`.
* Definition 1.3: `h x y` is `h_{x→y}`.
* Definition 1.4 (gates): `Gate`, a phase `c` on one wire or a map `h_{x→y}` on two wires.
* Definition 1.5 (circuits): `Circuit n = List (Gate n)`, read left to right; `⟦w⟧`.
* Definition 1.6 (moves): `Congr`, written `w ≡ w'`.
-/

namespace Paper

open GaussRat Matrix

variable {n : ℕ}

/-- `K = ℚ(i)` (Definition 1.1). -/
abbrev K := GaussRat

/-- **Definition 1.3.** For `x ≠ y` of equal norm, with `d = y - x`, `ζ = ‖x‖² - ⟨y|x⟩`,
`μ = -ζ̄/ζ`: `h_{x→y} = 1 + (μ - 1) |d⟩⟨d| / ⟨d|d⟩`; and `h_{x→x} = 1`. -/
noncomputable abbrev h (x y : Fin n → K) : Mat n := gate x y

theorem h_def (x y : Fin n → K) :
    h x y = 1 + ((gateMu x y - 1) / inner (y - x) (y - x)) •
      vecMulVec (y - x) (star (y - x)) := rfl

/-- `ζ = ‖x‖² - ⟨y|x⟩`. -/
theorem zeta_def (x y : Fin n → K) : gateZ x y = inner x x - inner y x := rfl

/-- `μ = -ζ̄ / ζ`. -/
theorem mu_def (x y : Fin n → K) : gateMu x y = -star (gateZ x y) / gateZ x y := rfl

/-- `h_{x→x} = 1`. -/
@[simp] theorem h_self (x : Fin n → K) : h x x = 1 := gate_self x

/-- **Definition 1.2**, in the paper's words: `g` is supported on `T` iff `g e_k = e_k` for
`k ∉ T` and `g e_j` is supported on `T` for `j ∈ T`. -/
theorem supportedOn_iff {g : Mat n} {T : Finset (Fin n)} :
    SupportedOn g T ↔ (∀ k ∉ T, g *ᵥ e k = e k) ∧ ∀ j ∈ T, supp (g *ᵥ e j) ⊆ T := by
  constructor
  · intro hg
    refine ⟨fun k hk => hg.mulVec_single hk 1 |>.trans (by simp), fun j hj => ?_⟩
    intro a ha
    by_contra haT
    apply mem_supp.mp ha
    rw [mulVec_single_one, Matrix.col_apply]
    rw [hg a j (Or.inl haT), Matrix.one_apply, if_neg]
    rintro rfl; exact haT hj
  · rintro ⟨h1, h2⟩ a b hab
    have key : g a b = (g *ᵥ e b) a := by rw [mulVec_single_one, Matrix.col_apply]
    rcases hab with ha | hb
    · by_cases hb : b ∈ T
      · rw [key, not_mem_supp.mp fun h => ha (h2 b hb h), Matrix.one_apply, if_neg]
        rintro rfl; exact ha hb
      · rw [key, h1 b hb, Matrix.one_apply]; simp [Pi.single_apply]
    · rw [key, h1 b hb, Matrix.one_apply]; simp [Pi.single_apply]

/-! ## Gates (Definition 1.4) -/

/-- The matrix `diag(1, …, c, …, 1)` of a phase `c` on wire `j`. -/
def phaseMat (j : Fin n) (c : K) : Mat n := diagonal (Function.update 1 j c)

/-- **Definition 1.4 (gates).**
* `phase j c`: a phase `c` on wire `j`, `‖c‖² = 1`;
* `map j k x y`: the map `h_{x→y}` on wires `j ≠ k`, for `x ≠ y` in `K e_j + K e_k` with
  `‖x‖ = ‖y‖`. -/
inductive Gate (n : ℕ) where
  | phase (j : Fin n) (c : K) (hc : c.norm = 1)
  | map (j k : Fin n) (hjk : j ≠ k) (x y : Fin n → K) (hx : supp x ⊆ {j, k})
      (hy : supp y ⊆ {j, k}) (hxy : x ≠ y) (hn : nrmSq x = nrmSq y)

namespace Gate

/-- The matrix of a gate. -/
noncomputable def mat : Gate n → Mat n
  | phase j c _ => phaseMat j c
  | map _ _ _ x y _ _ _ _ => h x y

/-- The wires of a gate: `{j}` for a phase on `j`, `{j, k}` for a map on `j, k`. -/
def wires : Gate n → Finset (Fin n)
  | phase j _ _ => {j}
  | map j k .. => {j, k}

theorem card_wires_le (g : Gate n) : g.wires.card ≤ 2 := by
  cases g with
  | phase j c hc => simp [wires]
  | map j k hjk x y hx hy hxy hn => simp [wires, Finset.card_pair hjk]

end Gate

/-! ## Circuits (Definition 1.5) -/

/-- **Definition 1.5.** A circuit is a word `w = g₁ ⋯ gₖ` in gates, read left to right. -/
abbrev Circuit (n : ℕ) := List (Gate n)

namespace Circuit

/-- `⟦w⟧ = gₖ ⋯ g₁` for `w = g₁ ⋯ gₖ`: the first gate acts first. -/
noncomputable def mat : Circuit n → Mat n
  | [] => 1
  | g :: w => mat w * g.mat

/-- `w` is on (supported on) `T`: all its gates are. -/
def On (w : Circuit n) (T : Finset (Fin n)) : Prop := ∀ g ∈ w, g.wires ⊆ T

end Circuit

@[inherit_doc Circuit.mat]
scoped notation:max (priority := high) "⟦" w "⟧" => Circuit.mat w

namespace Circuit

@[simp] theorem mat_nil : ⟦([] : Circuit n)⟧ = 1 := rfl

@[simp] theorem mat_cons (g : Gate n) (w : Circuit n) : ⟦g :: w⟧ = ⟦w⟧ * g.mat := rfl

theorem mat_singleton (g : Gate n) : ⟦[g]⟧ = g.mat := by simp

/-- `⟦w w'⟧ = ⟦w'⟧ ⟦w⟧`. -/
theorem mat_append (w w' : Circuit n) : ⟦w ++ w'⟧ = ⟦w'⟧ * ⟦w⟧ := by
  induction w with
  | nil => simp
  | cons g w ih => simp [ih, Matrix.mul_assoc]

theorem mat_concat (w : Circuit n) (g : Gate n) : ⟦w ++ [g]⟧ = g.mat * ⟦w⟧ := by
  rw [mat_append, mat_singleton]

variable {S T : Finset (Fin n)} {w w' : Circuit n}

theorem On.mono (h : w.On S) (hST : S ⊆ T) : w.On T := fun g hg => (h g hg).trans hST

theorem On.append (h : w.On T) (h' : w'.On T) : Circuit.On (w ++ w') T := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact h g hg
  · exact h' g hg

theorem on_append : Circuit.On (w ++ w') T ↔ w.On T ∧ w'.On T :=
  ⟨fun h => ⟨fun g hg => h g (List.mem_append_left _ hg),
    fun g hg => h g (List.mem_append_right _ hg)⟩, fun h => h.1.append h.2⟩

theorem On.nil : Circuit.On ([] : Circuit n) T := fun _ h => absurd h List.not_mem_nil

theorem on_cons {g : Gate n} : Circuit.On (g :: w) T ↔ g.wires ⊆ T ∧ w.On T := by
  simp [On]

theorem on_singleton {g : Gate n} : Circuit.On ([g] : Circuit n) T ↔ g.wires ⊆ T := by
  simp [On]

end Circuit

/-! ## Moves and congruence (Definition 1.6) -/

/-- **Definition 1.6 (moves).**  A move replaces `p s q` by `p s' q`, where `s, s'` are on one
set `T` of at most four wires and `⟦s⟧ = ⟦s'⟧`.  Congruence `≡` is the equivalence relation
generated by moves. -/
inductive Congr : Circuit n → Circuit n → Prop
  | move (p s s' q : Circuit n) (T : Finset (Fin n)) (hT : T.card ≤ 4) (hs : s.On T)
      (hs' : s'.On T) (hm : ⟦s⟧ = ⟦s'⟧) : Congr (p ++ s ++ q) (p ++ s' ++ q)
  | refl (w : Circuit n) : Congr w w
  | symm {w w' : Circuit n} : Congr w w' → Congr w' w
  | trans {w w' w'' : Circuit n} : Congr w w' → Congr w' w'' → Congr w w''

@[inherit_doc Congr]
scoped infix:50 " ≡ " => Congr

namespace Congr

variable {w w' w'' : Circuit n}

theorem of_eq (h : w = w') : w ≡ w' := h ▸ .refl w

theorem rfl' : w ≡ w := .refl w

instance : IsTrans (Circuit n) Congr := ⟨fun _ _ _ => trans⟩

/-- `w ≡ w'` implies `⟦w⟧ = ⟦w'⟧`. -/
theorem mat_eq (h : w ≡ w') : ⟦w⟧ = ⟦w'⟧ := by
  induction h with
  | move p s s' q T hT hs hs' hm => simp only [Circuit.mat_append, hm]
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

/-- `w ≡ w'` implies `p w q ≡ p w' q`. -/
theorem congr (h : w ≡ w') (p q : Circuit n) : p ++ w ++ q ≡ p ++ w' ++ q := by
  induction h with
  | move p' s s' q' T hT hs hs' hm =>
    have := Congr.move (p ++ p') s s' (q' ++ q) T hT hs hs' hm
    simpa only [List.append_assoc] using this
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

theorem append_left (h : w ≡ w') (p : Circuit n) : p ++ w ≡ p ++ w' := by
  simpa using h.congr p []

theorem append_right (h : w ≡ w') (q : Circuit n) : w ++ q ≡ w' ++ q := by
  simpa using h.congr [] q

theorem append {v v' : Circuit n} (h : w ≡ w') (h' : v ≡ v') : w ++ v ≡ w' ++ v' :=
  (h.append_right v).trans (h'.append_left w')

/-- One move with empty context. -/
theorem of_move {s s' : Circuit n} (T : Finset (Fin n)) (hT : T.card ≤ 4) (hs : s.On T)
    (hs' : s'.On T) (hm : ⟦s⟧ = ⟦s'⟧) : s ≡ s' := by
  simpa using Congr.move [] s s' [] T hT hs hs' hm

end Congr

end Paper
