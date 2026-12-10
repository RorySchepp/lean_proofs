import LeanProofs.Bounded.Peak

/-!
# Peak reduction with squares and letter costs

A refinement of `Peak.lean`.  Letters carry a *cost* `c : G → ℕ` (later: the number of gates
of a fixed short word for the letter), and a rewrite is allowed when the total cost of both
sides is at most `L`.

Instead of a detour of `T` letters around a peak, the hypothesis is a **square**: there is a
step `X g` below every point `g` of positive height, and for every point `a` one letter away
from `g` and not higher, a short word from `a` to `X g` whose intermediate points are lower
than `g`.  Around a peak `a, g, b` the rewrites are

`a g b  →  a g (X g) g b  →  a ⋯ (X g) g b  →  a ⋯ (X g) ⋯ b`

(insert the step and its inverse; the square at `a`; the inverse square at `b`).  So the only
rewrites used are the squares and the insertion of a step and its inverse (`SqHyp`), and the
merging of two letters at height `0`, which is a hypothesis of `SqHyp.engine` given as a relation
(so it may be a chain of rewrites).

The engine (`Engine`, `Engine.relations`) is the same peak reduction as in `Peak.lean`, with the
rewrite around a peak given as a hypothesis.
-/

namespace PeakReduction

variable {G : Type*} [Group G]

/-- The congruence properties of a relation on words. -/
structure Cong (R : List G → List G → Prop) : Prop where
  refl : ∀ w, R w w
  symm : ∀ {w w'}, R w w' → R w' w
  trans : ∀ {w w' w''}, R w w' → R w' w'' → R w w''
  left : ∀ (p : List G) {w w'}, R w w' → R (p ++ w) (p ++ w')
  right : ∀ (q : List G) {w w'}, R w w' → R (w ++ q) (w' ++ q)

theorem Cong.mid {R : List G → List G → Prop} (hR : Cong R) (u v : List G) {s s' : List G}
    (h : R s s') : R (u ++ s ++ v) (u ++ s' ++ v) :=
  hR.right v (hR.left u h)

/-- The hypotheses of the peak reduction engine. -/
structure Engine (H : G → ℕ) (Y : G → Prop) (R : List G → List G → Prop) : Prop where
  cong : Cong R
  h1 : H 1 = 0
  one : Y 1
  unit : R [1] []
  merge : ∀ y₁ y₂, Y y₁ → Y y₂ → H y₁ = 0 → H (y₁ * y₂) = 0 → Y (y₁ * y₂) ∧ R [y₁, y₂] [y₁ * y₂]
  peak : ∀ a g b, 0 < H g → Y (a⁻¹ * g) → Y (g⁻¹ * b) → H a ≤ H g → H b ≤ H g →
    ∃ l : List G, l ≠ [] ∧ (∀ y ∈ l, Y y) ∧ a * l.prod = b ∧
      (∀ p ∈ (pts a l).tail.dropLast, H p < H g) ∧ R [a⁻¹ * g, g⁻¹ * b] l

namespace Engine

variable {H : G → ℕ} {Y : G → Prop} {R : List G → List G → Prop} (hE : Engine H Y R)
include hE

theorem relator_base : ∀ (w : List G), (∀ y ∈ w, Y y) → w.prod = 1 →
    (∀ p ∈ pts 1 w, H p = 0) → R w []
  | [], _, _, _ => hE.cong.refl _
  | [y], _, hp, _ => by
    have : y = 1 := by simpa using hp
    subst this; exact hE.unit
  | y₁ :: y₂ :: w, hY, hp, h0 => by
    have h1 : H y₁ = 0 := h0 _ (by simp [pts, mem_pts_self])
    have h2 : H (y₁ * y₂) = 0 := h0 _ (by simp [pts, mem_pts_self])
    obtain ⟨hY12, hR12⟩ := hE.merge y₁ y₂ (hY _ (by simp)) (hY _ (by simp)) h1 h2
    have e1 : R (y₁ :: y₂ :: w) ((y₁ * y₂) :: w) := by
      have := hE.cong.right w hR12
      simpa using this
    refine hE.cong.trans e1 (relator_base _ ?_ (by simpa [mul_assoc] using hp) ?_)
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hY12
      · exact hY y (by simp [hy])
    · intro p hp'
      simp only [pts, one_mul, List.mem_cons] at hp' h0
      rcases hp' with rfl | hp'
      · exact hE.h1
      · exact h0 p (Or.inr (Or.inr (by simpa [mul_assoc] using hp')))

/-- One pass: remove all points of height `M + 1`. -/
theorem reduce (M : ℕ) : ∀ (c : ℕ) (w : List G), (∀ y ∈ w, Y y) → w.prod = 1 →
    (∀ p ∈ pts 1 w, H p ≤ M + 1) → (pts 1 w).countP (fun p => H p = M + 1) = c →
    ∃ w', (∀ y ∈ w', Y y) ∧ w'.prod = 1 ∧ (∀ p ∈ pts 1 w', H p ≤ M) ∧ R w w' := by
  intro c
  induction c with
  | zero =>
    intro w hY hp hle hc
    refine ⟨w, hY, hp, fun p hp' => ?_, hE.cong.refl _⟩
    have := hle p hp'
    have hne : H p ≠ M + 1 := by
      intro h
      have : 0 < (pts 1 w).countP (fun p => decide (H p = M + 1)) :=
        List.countP_pos_iff.mpr ⟨p, hp', decide_eq_true h⟩
      omega
    omega
  | succ c ih =>
    intro w hY hp hle hc
    have hex : ∃ p ∈ pts 1 w, H p = M + 1 := by
      obtain ⟨p, hp', hpe⟩ := List.countP_pos_iff.mp (by rw [hc]; omega)
      exact ⟨p, hp', by simpa using hpe⟩
    obtain ⟨u, y₁, y₂, v, rfl, hpk⟩ := exists_first_peak (N := M + 1) _ 1 hle
      (by rw [hE.h1]; omega) (by rw [hp, mul_one, hE.h1]; omega) hex
    simp only [one_mul] at hpk
    set a := u.prod
    set g := a * y₁
    set b := g * y₂
    have hYu : ∀ y ∈ u, Y y := fun y hy => hY y (by simp [hy])
    have hY₁ : Y y₁ := hY y₁ (by simp)
    have hY₂ : Y y₂ := hY y₂ (by simp)
    have hYv : ∀ y ∈ v, Y y := fun y hy => hY y (by simp [hy])
    have hptsw : pts 1 (u ++ y₁ :: y₂ :: v) = pts 1 u ++ g :: pts b v := by
      rw [pts_append]; simp [pts, a, g, b]
    rw [hptsw] at hle hc
    have hb : H b ≤ M + 1 := hle b (by simp [mem_pts_self])
    have ha : H a ≤ M + 1 := hle a (List.mem_append_left _ (by simpa using mem_pts_last 1 u))
    obtain ⟨l, hl, hYl, hab, hlow, hRl⟩ := hE.peak a g b (by omega)
      (by simpa [g] using hY₁) (by simpa [b] using hY₂) (by omega) (by omega)
    have e₁ : a⁻¹ * g = y₁ := by simp [g]
    have e₂ : g⁻¹ * b = y₂ := by simp [b]
    rw [e₁, e₂] at hRl
    have hrw : R (u ++ y₁ :: y₂ :: v) (u ++ l ++ v) := by
      have := hE.cong.mid u v hRl
      simpa using this
    have hs : pts a l = a :: ((pts a l).tail.dropLast ++ [b]) := by
      conv_lhs => rw [pts_split a hl, hab]
    have hptsw' : pts 1 (u ++ l ++ v) = pts 1 u ++ ((pts a l).tail.dropLast ++ pts b v) := by
      rw [List.append_assoc, pts_append, one_mul, pts_append, hab]
      congr 1
      generalize hm : (pts a l).tail.dropLast = mid at hs
      rw [hs]
      simp only [List.cons_append, List.tail_cons, List.append_assoc, List.nil_append]
      rw [← pts_eq_cons]
    rw [hpk] at hlow
    obtain ⟨w', hY', hp', hle', hR'⟩ := ih (u ++ l ++ v)
      (by
        intro y hy
        simp only [List.mem_append] at hy
        rcases hy with (hy | hy) | hy
        · exact hYu y hy
        · exact hYl y hy
        · exact hYv y hy)
      (by
        have : (u ++ y₁ :: y₂ :: v).prod = a * (y₁ * y₂) * v.prod := by simp [a, mul_assoc]
        rw [List.prod_append, List.prod_append, ← hp, this]
        congr 1
        rw [hab]; simp [b, g, mul_assoc])
      (by
        rw [hptsw']
        intro p hp''
        simp only [List.mem_append] at hp''
        rcases hp'' with hp'' | hp'' | hp''
        · exact hle p (List.mem_append_left _ hp'')
        · have := hlow p hp''; omega
        · exact hle p (List.mem_append_right _ (List.mem_cons_of_mem _ hp'')))
      (by
        rw [hptsw']
        simp only [List.countP_append, List.countP_cons] at hc ⊢
        have hz : ((pts a l).tail.dropLast).countP (fun p => H p = M + 1) = 0 := by
          rw [List.countP_eq_zero]
          intro p hp''
          have := hlow p hp''
          simp only [decide_eq_true_eq]; omega
        rw [hz]
        simp only [hpk, decide_true, ite_true] at hc
        omega)
    exact ⟨w', hY', hp', hle', hE.cong.trans hrw hR'⟩

theorem relator (w : List G) (hY : ∀ y ∈ w, Y y) (hp : w.prod = 1) : R w [] := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ p ∈ pts 1 w, H p ≤ M :=
    ⟨((pts 1 w).map H).sum, fun p hp' => List.le_sum_of_mem (List.mem_map_of_mem hp')⟩
  induction M generalizing w with
  | zero => exact hE.relator_base w hY hp (fun p hp' => by have := hM p hp'; omega)
  | succ M ih =>
    obtain ⟨w', hY', hp', hle', hR'⟩ := hE.reduce M _ w hY hp hM rfl
    exact hE.cong.trans hR' (ih w' hY' hp' hle')

/-- **Peak reduction.**  Two words in the letters with the same product are related. -/
theorem relations (hinv : ∀ y, Y y → Y y⁻¹) (w w' : List G) (hY : ∀ y ∈ w, Y y)
    (hY' : ∀ y ∈ w', Y y) (h : w.prod = w'.prod) : R w w' := by
  set iw : List G := (w'.map (·⁻¹)).reverse
  have hiY : ∀ y ∈ iw, Y y := by
    intro y hy
    simp only [iw, List.mem_reverse, List.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact hinv z (hY' z hz)
  have hip : iw.prod = (w'.prod)⁻¹ := by
    simp only [iw, List.prod_inv_reverse]
  have e1 : R (iw ++ w') [] :=
    hE.relator _ (by intro y hy; rcases List.mem_append.mp hy with h | h <;> simp_all)
      (by rw [List.prod_append, hip, inv_mul_cancel])
  have e2 : R (w ++ iw) [] :=
    hE.relator _ (by intro y hy; rcases List.mem_append.mp hy with h | h <;> simp_all)
      (by rw [List.prod_append, hip, h, mul_inv_cancel])
  have s1 : R w (w ++ (iw ++ w')) := by
    have := hE.cong.left w (hE.cong.symm e1); simpa using this
  have s2 : R ((w ++ iw) ++ w') w' := by
    have := hE.cong.right w' e2; simpa using this
  exact hE.cong.trans s1 (by simpa [List.append_assoc] using s2)

end Engine

/-! ## Squares -/

/-- Invert and reverse a word. -/
def irev (l : List G) : List G := (l.map (·⁻¹)).reverse

theorem irev_prod (l : List G) : (irev l).prod = l.prod⁻¹ := by
  simp [irev, List.prod_inv_reverse]

theorem irev_cons (y : G) (l : List G) : irev (y :: l) = irev l ++ [y⁻¹] := by
  simp [irev]

/-- The points of an inverted word are those of the word, in reverse order. -/
theorem pts_irev (a : G) (l : List G) : pts (a * l.prod) (irev l) = (pts a l).reverse := by
  induction l generalizing a with
  | nil => simp [irev, pts]
  | cons y l ih =>
    rw [irev_cons, pts_append, List.prod_cons, ← mul_assoc, ih (a * y), irev_prod]
    simp [pts]

theorem dropLast_tail_reverse (l : List G) :
    l.reverse.tail.dropLast = l.tail.dropLast.reverse := by
  rcases l with _ | ⟨x, l⟩
  · simp
  · rcases l.eq_nil_or_concat with rfl | ⟨m, z, rfl⟩
    · simp
    · simp [List.dropLast_append_of_ne_nil]

theorem mem_mid_irev {a : G} {l : List G} {p : G} (h : p ∈ (pts (a * l.prod) (irev l)).tail.dropLast) :
    p ∈ (pts a l).tail.dropLast := by
  rw [pts_irev, dropLast_tail_reverse, List.mem_reverse] at h
  exact h


theorem mem_mid_append {a p : G} {u v : List G} (h : p ∈ (pts a (u ++ v)).tail.dropLast) :
    p ∈ (pts a u).tail.dropLast ∨ p = a * u.prod ∨ p ∈ (pts (a * u.prod) v).tail.dropLast := by
  rcases eq_or_ne u [] with rfl | hu
  · simp at h; simp [h]
  rcases eq_or_ne v [] with rfl | hv
  · simp at h; simp [h]
  rw [pts_append] at h
  have e1 := pts_split a hu
  have e2 := pts_split (a * u.prod) hv
  generalize (pts a u).tail.dropLast = A at e1
  generalize (pts (a * u.prod) v).tail.dropLast = B at e2
  rw [e1, e2] at h
  simp only [List.tail_cons, List.cons_append] at h
  rw [show A ++ [a * u.prod] ++ (B ++ [a * u.prod * v.prod]) =
    (A ++ [a * u.prod] ++ B) ++ [a * u.prod * v.prod] by simp, List.dropLast_concat] at h
  simp only [List.mem_append, List.mem_singleton] at h
  tauto

/-- The hypotheses of square peak reduction, with letter costs `c` and rewrites of total cost at
most `L`. -/
structure SqHyp (H : G → ℕ) (Y : G → Prop) (c : G → ℕ) (L : ℕ) (X : G → G) : Prop where
  h1 : H 1 = 0
  one : Y 1
  c_one : c 1 ≤ L
  inv : ∀ y, Y y → Y y⁻¹
  c_inv : ∀ y, c y⁻¹ = c y
  base : ∀ g, H g = 0 → Y g
  stepY : ∀ g, 0 < H g → Y (g⁻¹ * X g)
  stepH : ∀ g, 0 < H g → H (X g) < H g
  step_cost : ∀ g, 0 < H g → 2 * c (g⁻¹ * X g) ≤ L
  square : ∀ a g, 0 < H g → Y (a⁻¹ * g) → H a ≤ H g →
    ∃ l : List G, (∀ y ∈ l, Y y) ∧ a * l.prod = X g ∧ (∀ p ∈ (pts a l).tail.dropLast, H p < H g) ∧
      c (a⁻¹ * g) + c (g⁻¹ * X g) + (l.map c).sum ≤ L

/-- Rewrites of total cost at most `L`, closed under congruence. -/
structure CostClosed (Y : G → Prop) (c : G → ℕ) (L : ℕ) (R : List G → List G → Prop) : Prop where
  cong : Cong R
  rw : ∀ s s' : List G, (∀ y ∈ s, Y y) → (∀ y ∈ s', Y y) → (s.map c).sum + (s'.map c).sum ≤ L →
    s.prod = s'.prod → R s s'

theorem sum_irev {c : G → ℕ} (hc : ∀ y, c y⁻¹ = c y) (l : List G) :
    ((irev l).map c).sum = (l.map c).sum := by
  simp [irev, List.sum_reverse, Function.comp_def, hc]

theorem mem_irev {Y : G → Prop} (hinv : ∀ y, Y y → Y y⁻¹) {l : List G} (hl : ∀ y ∈ l, Y y) :
    ∀ y ∈ irev l, Y y := by
  intro y hy
  simp only [irev, List.mem_reverse, List.mem_map] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  exact hinv z (hl z hz)

namespace SqHyp

variable {H : G → ℕ} {Y : G → Prop} {c : G → ℕ} {L : ℕ} {X : G → G} {R : List G → List G → Prop}

/-- The engine, given the merges at height `0` as relations (`hB`), which may be chains of
rewrites rather than a single one. -/
theorem engine (hS : SqHyp H Y c L X) (hR : CostClosed Y c L R)
    (hB : ∀ y₁ y₂, Y y₁ → Y y₂ → H y₁ = 0 → H (y₁ * y₂) = 0 → R [y₁, y₂] [y₁ * y₂]) :
    Engine H Y R where
  cong := hR.cong
  h1 := hS.h1
  one := hS.one
  unit := hR.rw [1] [] (by simp [hS.one]) (by simp) (by simpa using hS.c_one) (by simp)
  merge y₁ y₂ hy₁ hy₂ h₁ h₂ := ⟨hS.base _ h₂, hB y₁ y₂ hy₁ hy₂ h₁ h₂⟩
  peak a g b hg hag hgb ha hb := by
    obtain ⟨la, hYa, hpa, hlowa, hca⟩ := hS.square a g hg hag ha
    have hbg : Y (b⁻¹ * g) := by simpa using hS.inv _ hgb
    obtain ⟨lb, hYb, hpb, hlowb, hcb⟩ := hS.square b g hg hbg hb
    set s := g⁻¹ * X g
    have hs : Y s := hS.stepY g hg
    have hsi : Y s⁻¹ := hS.inv _ hs
    have hYlb' := mem_irev hS.inv hYb
    -- the combined detour
    set l := la ++ irev lb
    have hpl : a * l.prod = b := by
      rw [List.prod_append, irev_prod, ← mul_assoc, hpa, ← hpb]; group
    have hXg : H (X g) < H g := hS.stepH g hg
    -- step 1: insert `s s⁻¹`
    have r1 : R [a⁻¹ * g, g⁻¹ * b] [a⁻¹ * g, s, s⁻¹, g⁻¹ * b] := by
      have := hR.cong.mid [a⁻¹ * g] [g⁻¹ * b]
        (hR.rw [] [s, s⁻¹] (by simp) (by simp [hs, hsi])
          (by have h2 : 2 * c s ≤ L := hS.step_cost g hg
              simp [hS.c_inv]; omega) (by simp))
      simpa using this
    -- step 2: the square at `a`
    have r2 : R [a⁻¹ * g, s, s⁻¹, g⁻¹ * b] (la ++ [s⁻¹, g⁻¹ * b]) := by
      have := hR.cong.right [s⁻¹, g⁻¹ * b]
        (hR.rw [a⁻¹ * g, s] la (by simp [hag, hs]) hYa (by simpa [add_assoc] using hca)
          (by rw [← mul_left_cancel_iff (a := a)]; simp [hpa, s, mul_assoc]))
      simpa using this
    -- step 3: the inverse square at `b`
    have r3 : R (la ++ [s⁻¹, g⁻¹ * b]) (la ++ irev lb) := by
      refine hR.cong.left la (hR.rw _ _ (by simp [hsi, hgb]) hYlb' ?_ ?_)
      · rw [sum_irev hS.c_inv]
        have : c s⁻¹ = c s := hS.c_inv _
        have h2 : c (g⁻¹ * b) = c (b⁻¹ * g) := by rw [← hS.c_inv]; simp
        simp [this, h2]; omega
      · rw [irev_prod, ← mul_left_cancel_iff (a := b * lb.prod)]
        rw [hpb]; simp [s, mul_assoc, ← hpb]
    have hR' : R [a⁻¹ * g, g⁻¹ * b] l := hR.cong.trans r1 (hR.cong.trans r2 r3)
    by_cases hl0 : l = []
    · refine ⟨[1], by simp, by simp [hS.one], ?_, by simp [pts], ?_⟩
      · rw [← hpl, hl0]; simp
      · refine hR.cong.trans hR' ?_
        rw [hl0]
        exact hR.cong.symm (hR.rw [1] [] (by simp [hS.one]) (by simp) (by simpa using hS.c_one)
          (by simp))
    refine ⟨l, hl0, ?_, hpl, ?_, hR'⟩
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hYa y hy
      · exact hYlb' y hy
    · intro p hp
      rcases mem_mid_append hp with hp | rfl | hp
      · exact hlowa p hp
      · rw [hpa]; exact hXg
      · rw [hpa, ← hpb] at hp
        exact hlowb p (mem_mid_irev hp)

end SqHyp

end PeakReduction
