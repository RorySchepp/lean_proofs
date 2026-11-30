import Mathlib

/-!
# Peak reduction: a bounded presentation from a local lemma

An abstract group-theoretic tool.  `G` is a group, `Y` a set of *letters* (elements of `G`)
and `H : G → ℕ` a *height*.  A word `w` (a list of letters) visits the points
`1, w₁, w₁w₂, …` (`pts 1 w`).

Assume:

* `H 1 = 0`, and two points of height `0` differ by a letter (`Hyp.base`);
* **peak lemma** (`Hyp.peak`): if `g` has positive height and `a`, `b` are one letter away
  from `g` (`a⁻¹g`, `g⁻¹b` letters) with `H a, H b ≤ H g`, then `a` and `b` are joined by
  a word of at most `T` letters all of whose intermediate points are strictly lower than `g`.

Then (`relator`, `relations`) every relation among letters follows from relations of length
at most `T + 3`: repeatedly replace the two letters around a highest point by the detour
given by the peak lemma; this lowers the number of points at the top height.
-/

namespace PeakReduction

variable {G : Type*} [Group G]

/-- The points visited by a word started at `a`: `a, a w₁, a w₁ w₂, …, a w₁ ⋯ wₖ`. -/
def pts : G → List G → List G
  | a, [] => [a]
  | a, y :: l => a :: pts (a * y) l

theorem pts_ne_nil (a : G) (l : List G) : pts a l ≠ [] := by
  cases l <;> simp [pts]

theorem pts_head (a : G) (l : List G) : (pts a l).head (pts_ne_nil a l) = a := by
  cases l <;> simp [pts]

theorem pts_eq_cons (a : G) (l : List G) : pts a l = a :: (pts a l).tail := by
  cases l <;> simp [pts]

theorem pts_getLast (a : G) (l : List G) : (pts a l).getLast (pts_ne_nil a l) = a * l.prod := by
  induction l generalizing a with
  | nil => simp [pts]
  | cons y l ih =>
    simp only [pts, List.prod_cons]
    rw [List.getLast_cons (pts_ne_nil _ _), ih, mul_assoc]

theorem pts_length (a : G) (l : List G) : (pts a l).length = l.length + 1 := by
  induction l generalizing a with
  | nil => simp [pts]
  | cons y l ih => simp [pts, ih]

theorem pts_append (a : G) (u v : List G) :
    pts a (u ++ v) = pts a u ++ (pts (a * u.prod) v).tail := by
  induction u generalizing a with
  | nil => simp only [List.nil_append, List.prod_nil, mul_one, pts]; exact pts_eq_cons a v
  | cons y u ih => simp [pts, ih, mul_assoc]

theorem mem_pts_self (a : G) (l : List G) : a ∈ pts a l := by
  cases l <;> simp [pts]

theorem mem_pts_last (a : G) (l : List G) : a * l.prod ∈ pts a l := by
  rw [← pts_getLast a l]; exact List.getLast_mem _

/-- A nonempty word: its points are the start, the intermediate points, and the end. -/
theorem pts_split (a : G) {l : List G} (hl : l ≠ []) :
    pts a l = a :: ((pts a l).tail.dropLast ++ [a * l.prod]) := by
  have ht : (pts a l).tail ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_tail, pts_length] at this
    exact hl (List.length_eq_zero_iff.mp (by simpa using this))
  conv_lhs => rw [pts_eq_cons a l, ← List.dropLast_append_getLast ht]
  congr 3
  rw [List.getLast_tail, pts_getLast]

/-- The hypotheses of peak reduction, with detours of at most `T` letters. -/
structure Hyp (H : G → ℕ) (Y : G → Prop) (T : ℕ) : Prop where
  h1 : H 1 = 0
  base : ∀ g g', H g = 0 → H g' = 0 → Y (g⁻¹ * g')
  peak : ∀ g a b, 0 < H g → Y (a⁻¹ * g) → Y (g⁻¹ * b) → H a ≤ H g → H b ≤ H g →
    ∃ l : List G, (∀ y ∈ l, Y y) ∧ l.length ≤ T ∧ a * l.prod = b ∧
      ∀ p ∈ (pts a l).tail.dropLast, H p < H g

/-- The closure properties of "follows from relations of length at most `L`" for words in the
letters `Y`. -/
structure Closed (Y : G → Prop) (L : ℕ) (R : List G → List G → Prop) : Prop where
  rw : ∀ s s' : List G, (∀ y ∈ s, Y y) → (∀ y ∈ s', Y y) → s.length + s'.length ≤ L →
    s.prod = s'.prod → R s s'
  refl : ∀ w, R w w
  symm : ∀ {w w'}, R w w' → R w' w
  trans : ∀ {w w' w''}, R w w' → R w' w'' → R w w''
  left : ∀ (p : List G) {w w'}, R w w' → R (p ++ w) (p ++ w')
  right : ∀ (q : List G) {w w'}, R w w' → R (w ++ q) (w' ++ q)

variable {H : G → ℕ} {Y : G → Prop} {T L : ℕ} {R : List G → List G → Prop}

theorem Closed.mid (hR : Closed Y L R) (u v : List G) {s s' : List G} (h : R s s') :
    R (u ++ s ++ v) (u ++ s' ++ v) :=
  hR.right v (hR.left u h)

/-- The first highest point of a word whose ends are lower. -/
theorem exists_first_peak {N : ℕ} :
    ∀ (w : List G) (a : G), (∀ p ∈ pts a w, H p ≤ N) → H a < N → H (a * w.prod) < N →
      (∃ p ∈ pts a w, H p = N) →
      ∃ u y₁ y₂ v, w = u ++ y₁ :: y₂ :: v ∧ H (a * u.prod * y₁) = N
  | [], a, _, ha, _, ⟨p, hp, hpN⟩ => by
    simp only [pts, List.mem_singleton] at hp; subst hp; omega
  | y :: w, a, hle, ha, hend, ⟨p, hp, hpN⟩ => by
    by_cases hy : H (a * y) = N
    · cases w with
      | nil => simp at hend; omega
      | cons y₂ v => exact ⟨[], y, y₂, v, rfl, by simpa using hy⟩
    · simp only [pts, List.mem_cons] at hp hle
      rcases hp with rfl | hp
      · omega
      obtain ⟨u, y₁, y₂, v, rfl, hu⟩ := exists_first_peak w (a * y)
        (fun q hq => hle q (Or.inr hq))
        (lt_of_le_of_ne (hle _ (Or.inr (mem_pts_self _ _))) hy)
        (by simpa [mul_assoc] using hend) ⟨p, hp, hpN⟩
      exact ⟨y :: u, y₁, y₂, v, rfl, by simpa [mul_assoc] using hu⟩

section Main

variable (hH : Hyp H Y T) (hR : Closed Y (T + 3) R)
include hH hR

/-- Relators all of whose points have height `0` are trivial. -/
theorem relator_base : ∀ (w : List G), (∀ y ∈ w, Y y) → w.prod = 1 →
    (∀ p ∈ pts 1 w, H p = 0) → R w []
  | [], _, _, _ => hR.refl _
  | [y], hY, hp, _ => hR.rw _ _ hY (by simp) (by simp) (by simpa using hp)
  | y₁ :: y₂ :: w, hY, hp, h0 => by
    have h2 : H (y₁ * y₂) = 0 := h0 _ (by simp [pts, mem_pts_self])
    have hY12 : Y (y₁ * y₂) := by simpa using hH.base 1 (y₁ * y₂) hH.h1 h2
    have e1 : R (y₁ :: y₂ :: w) ((y₁ * y₂) :: w) := by
      have := hR.right w (hR.rw [y₁, y₂] [y₁ * y₂] (by simp_all) (by simp [hY12]) (by simp)
        (by simp))
      simpa using this
    refine hR.trans e1 (relator_base _ ?_ (by simpa [mul_assoc] using hp) ?_)
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hY12
      · exact hY y (by simp [hy])
    · intro p hp'
      simp only [pts, one_mul, List.mem_cons] at hp' h0
      rcases hp' with rfl | hp'
      · exact hH.h1
      · exact h0 p (Or.inr (Or.inr (by simpa [mul_assoc] using hp')))

/-- One peak-reduction pass: remove all points of height `M + 1`. -/
theorem reduce (M : ℕ) : ∀ (c : ℕ) (w : List G), (∀ y ∈ w, Y y) → w.prod = 1 →
    (∀ p ∈ pts 1 w, H p ≤ M + 1) → (pts 1 w).countP (fun p => H p = M + 1) = c →
    ∃ w', (∀ y ∈ w', Y y) ∧ w'.prod = 1 ∧ (∀ p ∈ pts 1 w', H p ≤ M) ∧ R w w' := by
  intro c
  induction c with
  | zero =>
    intro w hY hp hle hc
    refine ⟨w, hY, hp, fun p hp' => ?_, hR.refl _⟩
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
    obtain ⟨u, y₁, y₂, v, rfl, hpk⟩ := exists_first_peak (N := M + 1) _ 1 hle (by rw [hH.h1]; omega)
      (by rw [hp, mul_one, hH.h1]; omega) hex
    simp only [one_mul] at hpk
    set a := u.prod
    set g := a * y₁
    set b := g * y₂
    have hYu : ∀ y ∈ u, Y y := fun y hy => hY y (by simp [hy])
    have hY₁ : Y y₁ := hY y₁ (by simp)
    have hY₂ : Y y₂ := hY y₂ (by simp)
    have hYv : ∀ y ∈ v, Y y := fun y hy => hY y (by simp [hy])
    -- the points of `w`
    have hptsw : pts 1 (u ++ y₁ :: y₂ :: v) = pts 1 u ++ g :: pts b v := by
      rw [pts_append]; simp [pts, a, g, b]
    rw [hptsw] at hle hc
    have hb : H b ≤ M + 1 := hle b (by simp [mem_pts_self])
    have ha : H a ≤ M + 1 := hle a (List.mem_append_left _ (by simpa using mem_pts_last 1 u))
    obtain ⟨l₀, hYl₀, hl₀, hab₀, hlow₀⟩ := hH.peak g a b (by omega)
      (by simpa [g] using hY₁) (by simpa [b] using hY₂) (by omega) (by omega)
    -- make the detour nonempty
    obtain ⟨l, hYl, hlT, hl, hab, hlow⟩ : ∃ l : List G, (∀ y ∈ l, Y y) ∧ l.length ≤ T + 1 ∧
        l ≠ [] ∧ a * l.prod = b ∧ ∀ p ∈ (pts a l).tail.dropLast, H p < M + 1 := by
      by_cases hl0 : l₀ = []
      · subst hl0
        refine ⟨[1], fun y hy => ?_, by simp, by simp, by simpa using hab₀, by simp [pts]⟩
        simp only [List.mem_singleton] at hy; subst hy
        simpa using hH.base 1 1 hH.h1 hH.h1
      · exact ⟨l₀, hYl₀, by omega, hl0, hab₀, by simpa [hpk] using hlow₀⟩
    -- the rewrite
    have hrw : R (u ++ y₁ :: y₂ :: v) (u ++ l ++ v) := by
      have := hR.mid u v (hR.rw [y₁, y₂] l (by simp [hY₁, hY₂]) hYl (by simp; omega)
        (by
          have : a * (y₁ * y₂) = a * l.prod := by rw [hab]; simp [b, g, mul_assoc]
          simpa using this))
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
        · exact (hlow p hp'').le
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
    exact ⟨w', hY', hp', hle', hR.trans hrw hR'⟩

/-- **Peak reduction.**  Every relator (a word with product `1`) follows from relations of
length at most `T + 3`. -/
theorem relator (w : List G) (hY : ∀ y ∈ w, Y y) (hp : w.prod = 1) : R w [] := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ p ∈ pts 1 w, H p ≤ M :=
    ⟨((pts 1 w).map H).sum, fun p hp' => List.le_sum_of_mem (List.mem_map_of_mem hp')⟩
  induction M generalizing w with
  | zero => exact relator_base hH hR w hY hp (fun p hp' => by have := hM p hp'; omega)
  | succ M ih =>
    obtain ⟨w', hY', hp', hle', hR'⟩ := reduce hH hR M _ w hY hp hM rfl
    exact hR.trans hR' (ih w' hY' hp' hle')

/-- **Peak reduction.**  Two words in the letters with the same product are related by
relations of length at most `T + 3`. -/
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
    relator hH hR _ (by intro y hy; rcases List.mem_append.mp hy with h | h <;> simp_all)
      (by rw [List.prod_append, hip, inv_mul_cancel])
  have e2 : R (w ++ iw) [] :=
    relator hH hR _ (by intro y hy; rcases List.mem_append.mp hy with h | h <;> simp_all)
      (by rw [List.prod_append, hip, h, mul_inv_cancel])
  -- `w ~ w ++ iw ++ w' ~ w'`
  have s1 : R w (w ++ (iw ++ w')) := by
    have := hR.left w (hR.symm e1); simpa using this
  have s2 : R ((w ++ iw) ++ w') w' := by
    have := hR.right w' e2; simpa using this
  exact hR.trans s1 (by simpa [List.append_assoc] using s2)

end Main

end PeakReduction
