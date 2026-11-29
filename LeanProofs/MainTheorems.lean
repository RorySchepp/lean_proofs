import Mathlib
import LeanProofs.Bridge.GateSys
import LeanProofs.ThreeWire.Circuits
import LeanProofs.Bridge.QuasiReflection

/-!
# Two-level unitaries generate `U_n(ℚ(i))` — main statements

**This file is frozen.**  Do not change anything in it unless the user asks.
Supporting lemmas go in other files, which this file imports.

This file contains everything needed to *state* the two main theorems of
"Two-level unitaries generate U_n(Q(i)): a diagrammatic account":

* `TwoLevel.generation`  (Theorem A): every unitary matrix over the Gaussian
  rationals is the matrix of a word in two-wire quasi-reflections ("maps") and
  one-wire phases.
* `TwoLevel.relations`   (Theorem B): any two words with the same matrix are
  related by rewrites, each of which replaces a stretch of gates on at most five
  wires by another stretch on the same wires with the same matrix.

It also states the "maps and phases" version of the main theorem of "Relations
among 3-wire gates over ℚ(i) have length at most 12" (see that paper's Remarks):

* `TwoLevel.relations_three_wires`: on three wires, any two words with the same
  matrix are related by relations of length at most 15 (`EquivLen 15`).

Finally, it states that the quasi-reflections over `ℚ(i)` on any number of wires
present `U_n(ℚ(i))` with relations of length at most 2 (no Legendre hypothesis):

* `TwoLevel.quasiRefl_generation`: every unitary is a word in quasi-reflections;
* `TwoLevel.quasiRefl_relations`: any two such words with the same matrix are
  related by the rules of `QEquiv` (merge, cancel, exchange).

Conventions.
* `ℚ(i)` is modelled inside `ℂ`: a complex number is *Gaussian rational* when its
  real and imaginary parts are rational.  `U_n(ℚ(i))` is the set of complex
  unitary `n × n` matrices all of whose entries are Gaussian rational.
* Wires are the coordinates `Fin n`.
* A gate carries its *declared* wires: a map declared on wires `j ≠ k` counts as
  using `{j, k}` (even if its matrix happens to act on fewer wires), and a phase
  on wire `j` uses `{j}`.
* Words are read left to right, as in the paper's pictures: the word
  `[g₁, g₂, …, gₖ]` applies `g₁` first, so its matrix is `gₖ * ⋯ * g₂ * g₁`.
* Legendre's three-square theorem is not used from Mathlib; it is passed to the
  theorems as the explicit hypothesis `LegendreThreeSquares`.
-/

open Matrix Complex

namespace TwoLevel

/-! ## Gaussian rationals and `U_n(ℚ(i))` -/

/-- A complex number is *Gaussian rational* (an element of `ℚ(i)`) if its real and
imaginary parts are rational. -/
def IsGaussianRat (z : ℂ) : Prop :=
  ∃ a b : ℚ, z = (a : ℂ) + (b : ℂ) * I

/-- `M ∈ U_n(ℚ(i))`: `M` is a complex unitary matrix whose entries are all
Gaussian rational. -/
def IsGaussianUnitary {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  M ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ ∀ i j, IsGaussianRat (M i j)

/-! ## Gates -/

/-- The gates on `n` wires, with their defining data.

* `map j k a b μ`: the quasi-reflection on the two wires `j ≠ k` along the
  nonzero vector `v` with `v j = a`, `v k = b` (zero elsewhere), with
  eigenvalue `μ` (`|μ| = 1`) on `v`:  `Q = I + (μ - 1) v v* / (v* v)`.
* `phase j c`: multiply wire `j` by `c` (`|c| = 1`).

All numbers involved are Gaussian rational. -/
inductive Gate (n : ℕ) where
  | map (j k : Fin n) (hjk : j ≠ k) (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0)
      (ha : IsGaussianRat a) (hb : IsGaussianRat b)
      (μ : ℂ) (hμ : IsGaussianRat μ) (hμ1 : ‖μ‖ = 1)
  | phase (j : Fin n) (c : ℂ) (hc : IsGaussianRat c) (hc1 : ‖c‖ = 1)

namespace Gate

noncomputable section

variable {n : ℕ}

/-- The vector `v` along which a map on wires `j, k` acts: `a` on `j`, `b` on `k`,
zero elsewhere. -/
def mapVector (j k : Fin n) (a b : ℂ) : Fin n → ℂ :=
  Pi.single j a + Pi.single k b

/-- The quasi-reflection `I + (μ - 1) v v* / (v* v)`. -/
def quasiReflection (v : Fin n → ℂ) (μ : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  1 + ((μ - 1) / (star v ⬝ᵥ v)) • vecMulVec v (star v)

/-- The matrix of a gate. -/
def mat : Gate n → Matrix (Fin n) (Fin n) ℂ
  | map j k _ a b _ _ _ μ _ _ => quasiReflection (mapVector j k a b) μ
  | phase j c _ _ => diagonal (Function.update (fun _ => (1 : ℂ)) j c)

/-- The declared wires of a gate. -/
def wires : Gate n → Finset (Fin n)
  | map j k .. => {j, k}
  | phase j .. => {j}

end

end Gate

/-! ## Words and their matrices -/

/-- A word is a finite row of gates, read left to right. -/
abbrev Word (n : ℕ) := List (Gate n)

namespace Word

noncomputable section

variable {n : ℕ}

/-- The matrix `⟦w⟧ₘ` of a word: the product of its gates, the first gate acting
first.  So `⟦[g₁, …, gₖ]⟧ₘ = gₖ.mat * ⋯ * g₁.mat`. -/
def mat : Word n → Matrix (Fin n) (Fin n) ℂ
  | [] => 1
  | g :: w => mat w * g.mat

/-- The word `w` uses only wires in `S`: every gate's declared wires lie in `S`. -/
def UsesOnly (S : Finset (Fin n)) (w : Word n) : Prop :=
  ∀ g ∈ w, g.wires ⊆ S

end

end Word

@[inherit_doc Word.mat]
scoped notation "⟦" w "⟧ₘ" => Word.mat w

/-! ## The relation `≡₅` -/

/-- `w ≡₅ w'`: the equivalence relation on words generated by the five-wire
rewrites, closed under concatenation on either side.

A basic rewrite (`rewrite`) replaces a word `s` by a word `s'` when both use only
wires in a common set `S` of at most five wires and `⟦s⟧ₘ = ⟦s'⟧ₘ`.  Together with
`append_left` / `append_right` this lets a stretch inside a longer word be
replaced.  (Inserting or cancelling a gate next to its inverse is a special case:
take `s = [g⁻¹, g]` and `s' = []`.) -/
inductive Equiv5 {n : ℕ} : Word n → Word n → Prop
  | rewrite {s s' : Word n} (S : Finset (Fin n)) (hS : S.card ≤ 5)
      (hs : s.UsesOnly S) (hs' : s'.UsesOnly S) (hmat : ⟦s⟧ₘ = ⟦s'⟧ₘ) :
      Equiv5 s s'
  | refl (w : Word n) : Equiv5 w w
  | symm {w w' : Word n} : Equiv5 w w' → Equiv5 w' w
  | trans {w w' w'' : Word n} : Equiv5 w w' → Equiv5 w' w'' → Equiv5 w w''
  | append_left (p : Word n) {w w' : Word n} : Equiv5 w w' → Equiv5 (p ++ w) (p ++ w')
  | append_right (q : Word n) {w w' : Word n} : Equiv5 w w' → Equiv5 (w ++ q) (w' ++ q)

@[inherit_doc Equiv5]
scoped infix:50 " ≡₅ " => Equiv5

/-! ## Legendre's three-square theorem (assumed) -/

/-- **Legendre's three-square theorem**, used as an explicit hypothesis:
a natural number that is not of the form `4^a (8b + 7)` is a sum of three
squares. -/
def LegendreThreeSquares : Prop :=
  ∀ m : ℕ, (¬ ∃ a b : ℕ, m = 4 ^ a * (8 * b + 7)) →
    ∃ x y z : ℕ, m = x ^ 2 + y ^ 2 + z ^ 2

/-! ## Main theorems -/

/-- **Theorem A (Generation).** Every `M ∈ U_n(ℚ(i))` has a representative: a word
in maps and phases whose matrix is `M`. -/
theorem generation (hL : LegendreThreeSquares) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsGaussianUnitary M) :
    ∃ w : Word n, ⟦w⟧ₘ = M := by
  exact Bridge.GateSys.generation
    (⟨Gate.mat, Gate.wires, Gate.map, by intros; rfl, by intros; rfl, Gate.phase, by intros; rfl,
      by intros; rfl⟩ : Bridge.GateSys n (Gate n))
    Word.mat rfl (fun _ _ => rfl) (fun m _ h => hL m h) M hM.1 hM.2

/-- **Theorem B (Relations).** Two words that are equal as matrices are related by
`≡₅`.  So the gates, together with all relations among gates on at most five
wires, present `U_n(ℚ(i))`. -/
theorem relations (hL : LegendreThreeSquares) {n : ℕ} (w w' : Word n)
    (h : ⟦w⟧ₘ = ⟦w'⟧ₘ) : w ≡₅ w' := by
  exact Bridge.GateSys.relations
    (⟨Gate.mat, Gate.wires, Gate.map, by intros; rfl, by intros; rfl, Gate.phase, by intros; rfl,
      by intros; rfl⟩ : Bridge.GateSys n (Gate n))
    Word.mat rfl (fun _ _ => rfl) (fun m _ h => hL m h)
    (fun g => by
      cases g with
      | map j k hjk a b hab ha hb μ hμ hμ1 =>
        exact Or.inl ⟨j, k, hjk, a, b, hab, ha, hb, μ, hμ, hμ1, rfl⟩
      | phase j c hc hc1 => exact Or.inr ⟨j, c, hc, hc1, rfl⟩)
    Equiv5 (fun _ _ T hT hs hs' hm => Equiv5.rewrite T hT hs hs' hm) Equiv5.refl
    (fun h => Equiv5.symm h) (fun h h' => Equiv5.trans h h')
    (fun p _ _ h => Equiv5.append_left p h) (fun q _ _ h => Equiv5.append_right q h) w w' h

/-! ## Three wires: relations of bounded length -/

/-- `EquivLen L`: the equivalence relation on words generated by the relations of
length at most `L`, closed under concatenation on either side.

A basic step replaces a stretch `s` by a stretch `s'` with the same matrix when
`s.length + s'.length ≤ L`, i.e. when `s · s'⁻¹` is a relator of length at most `L`.
(Inverses of gates are gates, so this is the same as saying every relator is a
consequence of relators of length at most `L`.) -/
inductive EquivLen {n : ℕ} (L : ℕ) : Word n → Word n → Prop
  | rewrite {s s' : Word n} (hlen : s.length + s'.length ≤ L) (hmat : ⟦s⟧ₘ = ⟦s'⟧ₘ) :
      EquivLen L s s'
  | refl (w : Word n) : EquivLen L w w
  | symm {w w' : Word n} : EquivLen L w w' → EquivLen L w' w
  | trans {w w' w'' : Word n} : EquivLen L w w' → EquivLen L w' w'' → EquivLen L w w''
  | append_left (p : Word n) {w w' : Word n} : EquivLen L w w' → EquivLen L (p ++ w) (p ++ w')
  | append_right (q : Word n) {w w' : Word n} : EquivLen L w w' → EquivLen L (w ++ q) (w' ++ q)

/-- **Theorem (three wires, length 15).**  On three wires, any two words in maps and
phases with the same matrix are related by relations of length at most 15. -/
theorem relations_three_wires (hL : LegendreThreeSquares) (w w' : Word 3)
    (h : ⟦w⟧ₘ = ⟦w'⟧ₘ) : EquivLen 15 w w' := by
  exact ThreeWire.relations_three
    (⟨Gate.mat, Gate.wires, Gate.map, by intros; rfl, by intros; rfl, Gate.phase, by intros; rfl,
      by intros; rfl⟩ : Bridge.GateSys 3 (Gate 3))
    Word.mat rfl (fun _ _ => rfl) (fun m _ h => hL m h) (R := EquivLen 15)
    ⟨fun _ _ hl hm => EquivLen.rewrite hl hm, EquivLen.refl, fun h => EquivLen.symm h,
      fun h h' => EquivLen.trans h h', fun p _ _ h => EquivLen.append_left p h,
      fun q _ _ h => EquivLen.append_right q h⟩
    (fun g => by
      cases g with
      | map j k hjk a b hab ha hb μ hμ hμ1 =>
        exact Or.inl ⟨j, k, hjk, a, b, hab, ha, hb, μ, hμ, hμ1, rfl⟩
      | phase j c hc hc1 => exact Or.inr ⟨j, c, hc, hc1, rfl⟩)
    w w' h

/-! ## Quasi-reflections on any number of wires -/

/-- A quasi-reflection on `n` wires: `Q_v(μ) = I + (μ - 1) v v* / (v* v)` along a nonzero
Gaussian-rational vector `v`, with eigenvalue `μ ≠ 1`, `|μ| = 1`, Gaussian rational. -/
structure QGate (n : ℕ) where
  v : Fin n → ℂ
  hv : v ≠ 0
  hvG : ∀ i, IsGaussianRat (v i)
  μ : ℂ
  hμ : IsGaussianRat μ
  hμ1 : ‖μ‖ = 1
  hμne : μ ≠ 1

/-- The matrix of a quasi-reflection. -/
noncomputable def QGate.mat {n : ℕ} (g : QGate n) : Matrix (Fin n) (Fin n) ℂ :=
  Gate.quasiReflection g.v g.μ

/-- Words in quasi-reflections, read left to right. -/
abbrev QWord (n : ℕ) := List (QGate n)

/-- The matrix of a word: `[g₁, …, gₖ] ↦ gₖ ⋯ g₁`. -/
noncomputable def QWord.mat {n : ℕ} : QWord n → Matrix (Fin n) (Fin n) ℂ
  | [] => 1
  | g :: w => QWord.mat w * g.mat

/-- The relations among quasi-reflections, all between words of length at most 2,
closed under concatenation:

* `mul`: two quasi-reflections along the same line merge,
  `Q_v(λ), Q_{cv}(μ) ~ Q_{c'v}(λμ)`;
* `inv`: `Q_v(λ), Q_{cv}(λ̄) ~ []`;
* `exchange`: two pairs with the same product are interchangeable when the first pair's
  directions are linearly independent. -/
inductive QEquiv {n : ℕ} : QWord n → QWord n → Prop
  | mul (g h k : QGate n) (hgh : ∃ c : ℂ, h.v = c • g.v) (hk : ∃ c : ℂ, k.v = c • g.v)
      (hμ : k.μ = g.μ * h.μ) : QEquiv [g, h] [k]
  | inv (g h : QGate n) (hgh : ∃ c : ℂ, h.v = c • g.v) (hμ : h.μ = star g.μ) : QEquiv [g, h] []
  | exchange (g h g' h' : QGate n) (hind : LinearIndependent ℂ ![g.v, h.v])
      (hmat : QWord.mat [g, h] = QWord.mat [g', h']) : QEquiv [g, h] [g', h']
  | refl (w : QWord n) : QEquiv w w
  | symm {w w' : QWord n} : QEquiv w w' → QEquiv w' w
  | trans {w w' w'' : QWord n} : QEquiv w w' → QEquiv w' w'' → QEquiv w w''
  | append_left (p : QWord n) {w w' : QWord n} : QEquiv w w' → QEquiv (p ++ w) (p ++ w')
  | append_right (q : QWord n) {w w' : QWord n} : QEquiv w w' → QEquiv (w ++ q) (w' ++ q)

/-- **Generation by quasi-reflections.**  Every `M ∈ U_n(ℚ(i))` is a word in
quasi-reflections. -/
theorem quasiRefl_generation {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : IsGaussianUnitary M) : ∃ w : QWord n, QWord.mat w = M := by
  exact Bridge.QSys.generation
    (⟨QGate.v, QGate.μ, QGate.hv, QGate.hvG, QGate.hμ, QGate.hμ1, QGate.hμne, QGate.mk,
      by intros; rfl, by intros; rfl⟩ : Bridge.QSys n (QGate n))
    QWord.mat rfl (fun _ _ => rfl) M hM.1 hM.2

/-- **Presentation by quasi-reflections.**  Two words in quasi-reflections with the same
matrix are related by the length-2 relations `mul`, `inv`, `exchange`. -/
theorem quasiRefl_relations {n : ℕ} (w w' : QWord n) (h : QWord.mat w = QWord.mat w') :
    QEquiv w w' := by
  exact Bridge.QSys.relations
    (⟨QGate.v, QGate.μ, QGate.hv, QGate.hvG, QGate.hμ, QGate.hμ1, QGate.hμne, QGate.mk,
      by intros; rfl, by intros; rfl⟩ : Bridge.QSys n (QGate n))
    QWord.mat rfl (fun _ _ => rfl) QEquiv QEquiv.mul QEquiv.inv QEquiv.exchange QEquiv.refl
    (fun h => QEquiv.symm h) (fun h h' => QEquiv.trans h h')
    (fun p _ _ h => QEquiv.append_left p h) (fun q _ _ h => QEquiv.append_right q h) w w' h

end TwoLevel
