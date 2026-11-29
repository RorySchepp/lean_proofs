import LeanProofs.ThreeWire.CosetCorollary

/-!
# Ping-pong: alternating products of letters from `A ∖ C` and `B ∖ C` are never `1`

This is the injectivity half of the paper's Theorem "`G = A *_C B`".  Instead of lattices
we track, for a unitary `M`, the invariant `Good M d`:

  for some `k ≥ 1`, `πᵏ M` is integral and every column of its reduction mod `π` is
  `0` or `d`, some column is `d`, and `d` is a nonzero isotropic vector of `𝔽₂³`.

(`k` is the height of the lattice `M R³` and `d` its direction.)
-/

namespace TwoLevel.ThreeWire

open GaussRat Matrix

/-- Column `j` of the reduction of `N` mod `π`. -/
def colRed (N : Mat 3) (j : Fin 3) : Fin 3 → ZMod 2 := fun i => red (N i j)

/-- The ping-pong invariant (height `≥ 1`, direction `d`). -/
def Good (M : Mat 3) (d : Fin 3 → ZMod 2) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ IsIntMat ((piG ^ k) • M) ∧
    (∀ j, colRed ((piG ^ k) • M) j = 0 ∨ colRed ((piG ^ k) • M) j = d) ∧
    (∃ j, colRed ((piG ^ k) • M) j = d) ∧ d ⬝ᵥ d = 0 ∧ d ≠ 0

/-! ## Small facts -/

theorem isInt_piG_pow (k : ℕ) : IsInt (piG ^ k) := by
  induction k with
  | zero => simpa using isInt_one
  | succ k ih => rw [pow_succ]; exact ih.mul isInt_piG

theorem red_piG_pow {k : ℕ} (hk : 1 ≤ k) : red (piG ^ k) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, pow_one, red_mul isInt_piG (isInt_piG_pow _), red_piG, zero_mul]

theorem colRed_mul {g N : Mat 3} (hg : IsIntMat g) (hN : IsIntMat N) (j : Fin 3) :
    colRed (g * N) j = redMat g *ᵥ colRed N j := by
  funext i
  simp only [colRed, Matrix.mul_apply, Fin.sum_univ_three, mulVec, dotProduct, redMat]
  rw [red_add3 ((hg i 0).mul (hN 0 j)) ((hg i 1).mul (hN 1 j)) ((hg i 2).mul (hN 2 j)),
    red_mul (hg i 0) (hN 0 j), red_mul (hg i 1) (hN 1 j), red_mul (hg i 2) (hN 2 j)]

theorem orth_dot {M : Matrix (Fin 3) (Fin 3) (ZMod 2)} (h : Mᵀ * M = 1) (v : Fin 3 → ZMod 2) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, one_mulVec, dotProduct_comm]

theorem orth_ne_zero {M : Matrix (Fin 3) (Fin 3) (ZMod 2)} (h : Mᵀ * M = 1) {v : Fin 3 → ZMod 2}
    (hv : v ≠ 0) : M *ᵥ v ≠ 0 := by
  intro h0
  apply hv
  have := congrArg (fun w => Mᵀ *ᵥ w) h0
  simpa [mulVec_mulVec, h] using this

theorem f2_dot_l12 : ∀ d : Fin 3 → ZMod 2, d ⬝ᵥ d = 0 → d ≠ 0 → d ≠ l12 → d ⬝ᵥ l12 = 1 := by
  decide

theorem f2_eq_l12 : ∀ d : Fin 3 → ZMod 2, d ⬝ᵥ d = 0 → d ≠ 0 → d ⬝ᵥ l12 = 0 → d = l12 := by
  decide

/-! ## Integral steps -/

/-- An integral unitary keeps the height and moves the direction by its reduction. -/
theorem good_int_step {g M : Mat 3} {d : Fin 3 → ZMod 2} (hU : g ∈ unitaryGroup (Fin 3) GaussRat)
    (hg : IsIntMat g) (h : Good M d) : Good (g * M) (redMat g *ᵥ d) := by
  obtain ⟨k, hk, hint, hcol, ⟨j0, hj0⟩, hiso, hne⟩ := h
  have hO := redMat_transpose_mul hU hg
  have e : (piG ^ k) • (g * M) = g * ((piG ^ k) • M) := (Matrix.mul_smul _ _ _).symm
  refine ⟨k, hk, by rw [e]; exact hg.mul hint, fun j => ?_, ⟨j0, ?_⟩, ?_, orth_ne_zero hO hne⟩
  · rw [e, colRed_mul hg hint]
    rcases hcol j with h | h
    · left; rw [h, mulVec_zero]
    · right; rw [h]
  · rw [e, colRed_mul hg hint, hj0]
  · rw [orth_dot hO, hiso]

theorem redMat_Dd : redMat Dd = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [redMat, Dd]

theorem isIntMat_Dd : IsIntMat Dd := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [Dd, isInt_zero, isInt_one, isInt_I]

/-- Elements of `C` fix `ℓ₁₂` mod `π`. -/
theorem redMat_C_l12 {c : Mat 3} (hU : c ∈ unitaryGroup (Fin 3) GaussRat) (hc : IsIntMat c)
    (hb : InB c) : redMat c *ᵥ l12 = l12 := by
  have hO := redMat_transpose_mul hU hc
  have hv := (hb _ inV_11).1
  have hi : ∀ i, IsInt ((c *ᵥ ![1, 1, 0]) i) := hv.entry
  have e : ∀ i, (c *ᵥ ![1, 1, 0]) i = c i 0 + c i 1 := fun i => by
    simp [mulVec, dotProduct, Fin.sum_univ_three]
  have hdot : (redMat c *ᵥ l12) ⬝ᵥ l12 = 0 := by
    have h4 := hv.2.2.2
    rw [red_add (hi 0) (hi 1), e, e, red_add (hc 0 0) (hc 0 1), red_add (hc 1 0) (hc 1 1)] at h4
    simpa [mulVec, dotProduct, Fin.sum_univ_three, redMat, l12] using h4
  exact f2_eq_l12 _ (by rw [orth_dot hO]; decide) (orth_ne_zero hO (by decide)) hdot

/-- A letter `a ∈ A ∖ C` moves the direction `ℓ₁₂` away from `ℓ₁₂`. -/
theorem good_A_step {a M : Mat 3} (hU : a ∈ unitaryGroup (Fin 3) GaussRat) (ha : IsIntMat a)
    (hnot : ¬ InB a) (h : Good M l12) : ∃ d, Good (a * M) d ∧ d ≠ l12 := by
  refine ⟨_, good_int_step hU ha h, fun he => hnot (inB_of_red hU ha ?_)⟩
  have hO := redMat_transpose_mul hU ha
  conv_lhs => rw [← he, mulVec_mulVec, hO, one_mulVec]

/-! ## The Hadamard step -/

/-- `π H`. -/
def HdPi : Mat 3 := !![1, 1, 0; 1, -1, 0; 0, 0, piG]

theorem piG_smul_Hd : piG • Hd = HdPi := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Hd, HdPi, piG_mul_piInv]

theorem HdPi_mul_apply (N : Mat 3) (j : Fin 3) :
    (HdPi * N) 0 j = N 0 j + N 1 j ∧ (HdPi * N) 1 j = N 0 j - N 1 j ∧
      (HdPi * N) 2 j = piG * N 2 j := by
  simp [HdPi, Matrix.mul_apply, Fin.sum_univ_three, sub_eq_add_neg]

/-- From height `k` (integral `πᵏ M`) whose columns have some `s = y₀ + y₁ ≢ 0`, the
Hadamard reaches height `k + 1` with direction `ℓ₁₂`. -/
theorem good_H_of {M : Mat 3} {k : ℕ} (hint : IsIntMat ((piG ^ k) • M))
    (hs : ∃ j, colRed ((piG ^ k) • M) j ⬝ᵥ l12 = 1) : Good (Hd * M) l12 := by
  have e : (piG ^ (k + 1)) • (Hd * M) = HdPi * ((piG ^ k) • M) := by
    rw [← piG_smul_Hd, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ']
  generalize (piG ^ k) • M = N at hint hs e
  have hi : IsIntMat (HdPi * N) := by
    intro i j
    obtain ⟨h0, h1, h2⟩ := HdPi_mul_apply N j
    fin_cases i
    · show IsInt ((HdPi * N) 0 j); rw [h0]; exact (hint 0 j).add (hint 1 j)
    · show IsInt ((HdPi * N) 1 j); rw [h1]; exact (hint 0 j).sub (hint 1 j)
    · show IsInt ((HdPi * N) 2 j); rw [h2]; exact isInt_piG.mul (hint 2 j)
  have hcol : ∀ j, colRed (HdPi * N) j = (colRed N j ⬝ᵥ l12) • l12 := by
    intro j
    obtain ⟨h0, h1, h2⟩ := HdPi_mul_apply N j
    funext i
    fin_cases i
    · show red ((HdPi * N) 0 j) = _
      rw [h0, red_add (hint 0 j) (hint 1 j)]
      simp [colRed, dotProduct, Fin.sum_univ_three, l12]
    · show red ((HdPi * N) 1 j) = _
      rw [h1, red_sub (hint 0 j) (hint 1 j)]
      simp [colRed, dotProduct, Fin.sum_univ_three, l12]
    · show red ((HdPi * N) 2 j) = _
      rw [h2, red_mul isInt_piG (hint 2 j), red_piG, zero_mul]
      simp [l12]
  obtain ⟨j0, hj0⟩ := hs
  refine ⟨k + 1, by omega, by rw [e]; exact hi, fun j => ?_, ⟨j0, ?_⟩, by decide, by decide⟩
  · rw [e, hcol]
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (colRed N j ⬝ᵥ l12) with h | h
    · left; rw [h, zero_smul]
    · right; rw [h, one_smul]
  · rw [e, hcol, hj0, one_smul]

/-- The Hadamard step, from an integral unitary. -/
theorem good_H_int {M : Mat 3} (hU : M ∈ unitaryGroup (Fin 3) GaussRat) (hM : IsIntMat M) :
    Good (Hd * M) l12 := by
  refine good_H_of (k := 0) (by simpa using hM) ?_
  by_contra hcon
  push_neg at hcon
  have h0 : (redMat M)ᵀ *ᵥ l12 = 0 := by
    funext j
    have := hcon j
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide)
      (colRed ((piG ^ 0) • M) j ⬝ᵥ l12) with h | h
    · simpa [colRed, dotProduct, Fin.sum_univ_three, mulVec, redMat, l12, mul_comm] using h
    · exact absurd h this
  have := congrArg (fun w => redMat M *ᵥ w) h0
  simp only [mulVec_mulVec, redMat_mul_transpose hU hM, one_mulVec, mulVec_zero] at this
  exact absurd (congrFun this 0) (by decide)

/-- The Hadamard step, from a direction other than `ℓ₁₂`. -/
theorem good_H_good {M : Mat 3} {d : Fin 3 → ZMod 2} (h : Good M d) (hd : d ≠ l12) :
    Good (Hd * M) l12 := by
  obtain ⟨k, -, hint, -, ⟨j0, hj0⟩, hiso, hne⟩ := h
  exact good_H_of hint ⟨j0, by rw [hj0]; exact f2_dot_l12 d hiso hne hd⟩

/-! ## Letters of `B ∖ C` -/

/-- A letter `b ∈ B ∖ C` applied to an integral unitary, or to a lattice with direction
`≠ ℓ₁₂`, gives direction `ℓ₁₂`. -/
theorem good_B_step {b M : Mat 3} (hU : b ∈ unitaryGroup (Fin 3) GaussRat) (hb : InB b)
    (hnot : ¬ IsIntMat b) (hMU : M ∈ unitaryGroup (Fin 3) GaussRat)
    (hM : IsIntMat M ∨ ∃ d, Good M d ∧ d ≠ l12) : Good (b * M) l12 := by
  obtain ⟨k, ⟨hkI, hkB⟩, -⟩ := B_decomp hU hb
  set c := (repB k)ᴴ * b with hc
  have hcU : c ∈ unitaryGroup (Fin 3) GaussRat :=
    Submonoid.mul_mem _ (unitary_ct_mem (repB_mem k)) hU
  have hbx : b = repB k * c := by
    rw [hc, ← Matrix.mul_assoc, unitary_mul_ct (repB_mem k), Matrix.one_mul]
  -- `c M` is integral, or has a direction `≠ ℓ₁₂`
  have hcM : (IsIntMat (c * M) ∧ c * M ∈ unitaryGroup (Fin 3) GaussRat) ∨
      ∃ d, Good (c * M) d ∧ d ≠ l12 := by
    rcases hM with hM | ⟨d, hd, hne⟩
    · exact Or.inl ⟨hkI.mul hM, Submonoid.mul_mem _ hcU hMU⟩
    · refine Or.inr ⟨_, good_int_step hcU hkI hd, fun he => hne ?_⟩
      have hl := redMat_C_l12 hcU hkI hkB
      have hO := redMat_transpose_mul hcU hkI
      have := congrArg (fun w => (redMat c)ᵀ *ᵥ w) (he.trans hl.symm)
      simpa [mulVec_mulVec, hO] using this
  have hH : Good (Hd * (c * M)) l12 := by
    rcases hcM with ⟨h1, h2⟩ | ⟨d, hd, hne⟩
    · exact good_H_int h2 h1
    · exact good_H_good hd hne
  rw [hbx, Matrix.mul_assoc]
  fin_cases k
  · rw [hc] at hkI; exact absurd (by simpa [repB] using hkI) hnot
  · simpa [repB] using hH
  · have := good_int_step Dd_mem isIntMat_Dd hH
    rw [redMat_Dd, one_mulVec] at this
    simpa [repB, Matrix.mul_assoc] using this

theorem good_ne_one {M : Mat 3} {d : Fin 3 → ZMod 2} (h : Good M d) : M ≠ 1 := by
  rintro rfl
  obtain ⟨k, hk, -, -, ⟨j, hj⟩, -, hne⟩ := h
  apply hne
  rw [← hj]
  funext i
  simp only [colRed, Matrix.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [red_mul (isInt_piG_pow k) (isIntMat_one i j), red_piG_pow hk, zero_mul]

/-! ## The ping-pong theorem -/

/-- A letter of the amalgam: `(false, a)` with `a ∈ A ∖ C`, or `(true, b)` with `b ∈ B ∖ C`. -/
def IsLetter : Bool × Mat 3 → Prop
  | (false, a) => a ∈ unitaryGroup (Fin 3) GaussRat ∧ IsIntMat a ∧ ¬ InB a
  | (true, b) => b ∈ unitaryGroup (Fin 3) GaussRat ∧ InB b ∧ ¬ IsIntMat b

theorem IsLetter.mem {x : Bool × Mat 3} (h : IsLetter x) : x.2 ∈ unitaryGroup (Fin 3) GaussRat := by
  rcases x with ⟨_ | _, g⟩
  · exact h.1
  · exact h.1

theorem prod_mem {l : List (Bool × Mat 3)} (hl : ∀ x ∈ l, IsLetter x) :
    (l.map Prod.snd).prod ∈ unitaryGroup (Fin 3) GaussRat :=
  Submonoid.list_prod_mem _ fun g hg => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
    exact (hl x hx).mem

/-- An alternating list with no `B`-letter has at most one letter, which is an `A`-letter. -/
theorem no_B_letter {l : List (Bool × Mat 3)} (halt : List.IsChain (fun x y : Bool × Mat 3 => x.1 ≠ y.1) l)
    (hno : ∀ y ∈ l, y.1 = false) : l = [] ∨ ∃ x, l = [x] ∧ x.1 = false := by
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨x, rfl, hno x (by simp)⟩
  · exfalso
    have hxy := (List.isChain_cons_cons.mp halt).1
    rw [hno x (by simp), hno y (by simp)] at hxy
    exact hxy rfl

theorem pingpong_inv : ∀ l : List (Bool × Mat 3), (∀ x ∈ l, IsLetter x) →
    List.IsChain (fun x y : Bool × Mat 3 => x.1 ≠ y.1) l → (∃ y ∈ l, y.1 = true) →
    ∃ d, Good (l.map Prod.snd).prod d ∧ ∀ x l', l = x :: l' → (x.1 = true ↔ d = l12)
  | [], _, _, ⟨_, hy, _⟩ => absurd hy (List.not_mem_nil)
  | x :: l', hl, halt, hB => by
    have hl' : ∀ y ∈ l', IsLetter y := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have halt' : List.IsChain (fun x y : Bool × Mat 3 => x.1 ≠ y.1) l' := halt.tail
    have hxL := hl x List.mem_cons_self
    simp only [List.map_cons, List.prod_cons]
    by_cases hB' : ∃ y ∈ l', y.1 = true
    · obtain ⟨d', hd', hhead⟩ := pingpong_inv l' hl' halt' hB'
      obtain ⟨y, l'', rfl⟩ : ∃ y l'', l' = y :: l'' := by
        rcases l' with _ | ⟨y, l''⟩
        · obtain ⟨_, hy, _⟩ := hB'; exact absurd hy List.not_mem_nil
        · exact ⟨y, l'', rfl⟩
      have hxy : x.1 ≠ y.1 := (List.isChain_cons_cons.mp halt).1
      have hy := hhead y l'' rfl
      rcases x with ⟨_ | _, g⟩
      · -- `A`-letter in front of a `B`-letter
        have hyB : y.1 = true := by simpa using hxy.symm
        obtain ⟨d, hd, hne⟩ := good_A_step hxL.1 hxL.2.1 hxL.2.2 (by rwa [← hy.mp hyB])
        exact ⟨d, hd, fun x l h => by
          obtain ⟨rfl, -⟩ := List.cons.inj h; simpa using hne⟩
      · -- `B`-letter in front of an `A`-letter
        have hyA : y.1 = false := by simpa using hxy.symm
        have hne : d' ≠ l12 := fun h => by simp [hy.mpr h] at hyA
        refine ⟨l12, good_B_step hxL.1 hxL.2.1 hxL.2.2 (prod_mem hl') (Or.inr ⟨d', hd', hne⟩),
          fun x l h => ?_⟩
        obtain ⟨rfl, -⟩ := List.cons.inj h; simp
    · push_neg at hB'
      have hxB : x.1 = true := by
        obtain ⟨y, hy, hyB⟩ := hB
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hyB
        · exact absurd hyB (by simp [hB' y hy])
      have hM : IsIntMat (l'.map Prod.snd).prod := by
        rcases no_B_letter halt' (fun y hy => by simpa using hB' y hy) with rfl | ⟨a, rfl, ha⟩
        · simpa using isIntMat_one
        · have := hl' a (by simp)
          rcases a with ⟨_ | _, g⟩
          · simpa using this.2.1
          · simp at ha
      rcases x with ⟨_ | _, g⟩
      · simp at hxB
      · refine ⟨l12, good_B_step hxL.1 hxL.2.1 hxL.2.2 (prod_mem hl') (Or.inl hM), fun x l h => ?_⟩
        obtain ⟨rfl, -⟩ := List.cons.inj h; simp

/-- **Ping-pong.**  A nonempty alternating product of letters from `A ∖ C` and `B ∖ C`
is not the identity. -/
theorem pingpong {l : List (Bool × Mat 3)} (hl : ∀ x ∈ l, IsLetter x)
    (halt : List.IsChain (fun x y : Bool × Mat 3 => x.1 ≠ y.1) l) (hne : l ≠ []) : (l.map Prod.snd).prod ≠ 1 := by
  by_cases hB : ∃ y ∈ l, y.1 = true
  · obtain ⟨d, hd, -⟩ := pingpong_inv l hl halt hB
    exact good_ne_one hd
  · push_neg at hB
    rcases no_B_letter halt (fun y hy => by simpa using hB y hy) with rfl | ⟨a, rfl, ha⟩
    · exact absurd rfl hne
    · have := hl a (by simp)
      rcases a with ⟨_ | _, g⟩
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        rintro rfl
        exact this.2.2 inB_one
      · simp at ha

end TwoLevel.ThreeWire
