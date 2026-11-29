import LeanProofs.ThreeWire.PingPong

/-!
# The layered normal form of a 3-wire unitary

Every `U ∈ U₃(ℚ(i))` will be written as

  `U = t₁ t₂ ⋯ t_m · c`,

where each layer `tᵢ` is a *swap layer* `(13)`, `(23)` (type `false`) or a *Hadamard
layer* `H`, `DH` (type `true`), consecutive layers have different types, and `c ∈ C`
(an integral unitary preserving `V`).  This file proves the matrix-level facts:

* every letter is a layer times an element of `C` (`dec_letter`);
* the normal form is unique (`nf_unique`), by ping-pong.
-/

namespace TwoLevel.ThreeWire

open GaussRat Matrix

/-! ## The group `C` and letters -/

/-- `c ∈ C = A ∩ B`. -/
def IsC (c : Mat 3) : Prop := c ∈ unitaryGroup (Fin 3) GaussRat ∧ IsIntMat c ∧ InB c

theorem IsC.mul {c d : Mat 3} (hc : IsC c) (hd : IsC d) : IsC (c * d) :=
  ⟨Submonoid.mul_mem _ hc.1 hd.1, hc.2.1.mul hd.2.1, hc.2.2.mul hd.2.2⟩

theorem IsC.ct {c : Mat 3} (hc : IsC c) : IsC cᴴ :=
  ⟨unitary_ct_mem hc.1, hc.2.1.conjTranspose, hc.2.2.conjTranspose⟩

theorem isC_one : IsC 1 := ⟨Submonoid.one_mem _, isIntMat_one, inB_one⟩

theorem mul_ct_cancel {g c : Mat 3} (hc : c ∈ unitaryGroup (Fin 3) GaussRat) : g * c * cᴴ = g := by
  rw [Matrix.mul_assoc, unitary_mul_ct hc, Matrix.mul_one]

theorem ct_mul_cancel {g c : Mat 3} (hc : c ∈ unitaryGroup (Fin 3) GaussRat) : cᴴ * (c * g) = g := by
  rw [← Matrix.mul_assoc, unitary_ct_mul hc, Matrix.one_mul]

theorem letter_mul_right {τ : Bool} {g c : Mat 3} (hg : IsLetter (τ, g)) (hc : IsC c) :
    IsLetter (τ, g * c) := by
  rcases τ with _ | _
  · obtain ⟨hU, hI, hB⟩ := hg
    exact ⟨Submonoid.mul_mem _ hU hc.1, hI.mul hc.2.1, fun h => hB (by
      have := h.mul hc.2.2.conjTranspose; rwa [mul_ct_cancel hc.1] at this)⟩
  · obtain ⟨hU, hB, hI⟩ := hg
    exact ⟨Submonoid.mul_mem _ hU hc.1, hB.mul hc.2.2, fun h => hI (by
      have := h.mul hc.2.1.conjTranspose; rwa [mul_ct_cancel hc.1] at this)⟩

theorem letter_mul_left {τ : Bool} {g c : Mat 3} (hg : IsLetter (τ, g)) (hc : IsC c) :
    IsLetter (τ, c * g) := by
  rcases τ with _ | _
  · obtain ⟨hU, hI, hB⟩ := hg
    exact ⟨Submonoid.mul_mem _ hc.1 hU, hc.2.1.mul hI, fun h => hB (by
      have := hc.2.2.conjTranspose.mul h; rwa [ct_mul_cancel hc.1] at this)⟩
  · obtain ⟨hU, hB, hI⟩ := hg
    exact ⟨Submonoid.mul_mem _ hc.1 hU, hc.2.2.mul hB, fun h => hI (by
      have := hc.2.1.conjTranspose.mul h; rwa [ct_mul_cancel hc.1] at this)⟩

theorem letter_ct {τ : Bool} {g : Mat 3} (hg : IsLetter (τ, g)) : IsLetter (τ, gᴴ) := by
  rcases τ with _ | _
  · obtain ⟨hU, hI, hB⟩ := hg
    exact ⟨unitary_ct_mem hU, hI.conjTranspose, fun h => hB (by
      simpa using h.conjTranspose)⟩
  · obtain ⟨hU, hB, hI⟩ := hg
    exact ⟨unitary_ct_mem hU, hB.conjTranspose, fun h => hI (by
      simpa using h.conjTranspose)⟩

/-- An element of `A ∪ B` lies in `C`, or is a letter of `A ∖ C` or `B ∖ C`. -/
theorem classify {X : Mat 3} (hU : X ∈ unitaryGroup (Fin 3) GaussRat)
    (h : IsIntMat X ∨ InB X) : IsC X ∨ IsLetter (false, X) ∨ IsLetter (true, X) := by
  by_cases hi : IsIntMat X
  · by_cases hb : InB X
    · exact Or.inl ⟨hU, hi, hb⟩
    · exact Or.inr (Or.inl ⟨hU, hi, hb⟩)
  · exact Or.inr (Or.inr ⟨hU, h.resolve_left hi, hi⟩)

/-- Two letters of the same type multiply into `C` or into a letter of that type. -/
theorem same_type_mul {τ : Bool} {g h : Mat 3} (hg : IsLetter (τ, g)) (hh : IsLetter (τ, h)) :
    IsC (g * h) ∨ IsLetter (τ, g * h) := by
  rcases τ with _ | _
  · have hU := Submonoid.mul_mem _ hg.1 hh.1
    have hI := hg.2.1.mul hh.2.1
    by_cases hb : InB (g * h)
    · exact Or.inl ⟨hU, hI, hb⟩
    · exact Or.inr ⟨hU, hI, hb⟩
  · have hU := Submonoid.mul_mem _ hg.1 hh.1
    have hB := hg.2.1.mul hh.2.1
    by_cases hi : IsIntMat (g * h)
    · exact Or.inl ⟨hU, hi, hB⟩
    · exact Or.inr ⟨hU, hB, hi⟩

/-! ## Layers -/

/-- The layers: swap layers `(13), (23)` and Hadamard layers `H, DH`. -/
def IsRep : Bool × Mat 3 → Prop
  | (false, t) => t = P13 ∨ t = P23
  | (true, t) => t = Hd ∨ t = Dd * Hd

theorem P13_ct : P13ᴴ = P13 := by
  refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [P13]

theorem P23_ct : P23ᴴ = P23 := by
  refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [P23]

theorem isIntMat_P13 : IsIntMat P13 := by simpa [repA] using repA_int 1

theorem isIntMat_P23 : IsIntMat P23 := by simpa [repA] using repA_int 2

theorem IsRep.letter {x : Bool × Mat 3} (h : IsRep x) : IsLetter x := by
  rcases x with ⟨_ | _, t⟩
  · rcases h with rfl | rfl
    · exact ⟨P13_mem, isIntMat_P13, not_inB_P13⟩
    · exact ⟨P23_mem, isIntMat_P23, not_inB_P23⟩
  · rcases h with rfl | rfl
    · exact ⟨Hd_mem, inB_Hd, not_isIntMat_Hd⟩
    · exact ⟨Submonoid.mul_mem _ Dd_mem Hd_mem, inB_DdHd, not_isIntMat_DdHd⟩

/-- Every letter is a layer of its type times an element of `C`. -/
theorem dec_letter {τ : Bool} {g : Mat 3} (hg : IsLetter (τ, g)) :
    ∃ t, IsRep (τ, t) ∧ IsC (tᴴ * g) := by
  rcases τ with _ | _
  · obtain ⟨hU, hI, hB⟩ := hg
    obtain ⟨k, ⟨hkI, hkB⟩, -⟩ := A_decomp hU hI
    have hkU := Submonoid.mul_mem _ (unitary_ct_mem (repA_mem k)) hU
    fin_cases k
    · exact absurd (by simpa [repA] using hkB) hB
    · exact ⟨P13, Or.inl rfl, by simpa [repA] using hkU, by simpa [repA] using hkI,
        by simpa [repA] using hkB⟩
    · exact ⟨P23, Or.inr rfl, by simpa [repA] using hkU, by simpa [repA] using hkI,
        by simpa [repA] using hkB⟩
  · obtain ⟨hU, hB, hI⟩ := hg
    obtain ⟨k, ⟨hkI, hkB⟩, -⟩ := B_decomp hU hB
    have hkU := Submonoid.mul_mem _ (unitary_ct_mem (repB_mem k)) hU
    fin_cases k
    · exact absurd (by simpa [repB] using hkI) hI
    · exact ⟨Hd, Or.inl rfl, by simpa [repB] using hkU, by simpa [repB] using hkI,
        by simpa [repB] using hkB⟩
    · exact ⟨Dd * Hd, Or.inr rfl, by simpa [repB] using hkU, by simpa [repB] using hkI,
        by simpa [repB] using hkB⟩

/-- Two different layers of the same type differ by a letter. -/
theorem reps_distinct {τ : Bool} {t t' : Mat 3} (ht : IsRep (τ, t)) (ht' : IsRep (τ, t'))
    (hne : t ≠ t') : IsLetter (τ, t'ᴴ * t) := by
  have hU : t'ᴴ * t ∈ unitaryGroup (Fin 3) GaussRat :=
    Submonoid.mul_mem _ (unitary_ct_mem ht'.letter.mem) ht.letter.mem
  rcases τ with _ | _
  · refine ⟨hU, isIntMat_of_rep ht' |>.conjTranspose.mul (isIntMat_of_rep ht), ?_⟩
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
    · exact absurd rfl hne
    · rw [P23_ct]
      intro h
      have := h.conjTranspose
      rw [conjTranspose_mul, P13_ct, P23_ct] at this
      exact not_inB_P13P23 this
    · rw [P13_ct]; exact not_inB_P13P23
    · exact absurd rfl hne
  · refine ⟨hU, (inB_of_rep ht').conjTranspose.mul (inB_of_rep ht), ?_⟩
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
    · exact absurd rfl hne
    · intro h
      have := h.conjTranspose
      rw [conjTranspose_mul, conjTranspose_conjTranspose] at this
      exact not_isIntMat_HdDdHd this
    · exact not_isIntMat_HdDdHd
    · exact absurd rfl hne
where
  isIntMat_of_rep {t : Mat 3} (h : IsRep (false, t)) : IsIntMat t := by
    rcases h with rfl | rfl
    · exact isIntMat_P13
    · exact isIntMat_P23
  inB_of_rep {t : Mat 3} (h : IsRep (true, t)) : InB t := by
    rcases h with rfl | rfl
    · exact inB_Hd
    · exact inB_DdHd

/-! ## Alternation -/

/-- Consecutive entries have different types. -/
abbrev Alt (l : List (Bool × Mat 3)) : Prop := List.IsChain (fun x y : Bool × Mat 3 => x.1 ≠ y.1) l

theorem alt_iff (l : List (Bool × Mat 3)) : Alt l ↔ List.IsChain (· ≠ ·) (l.map Prod.fst) :=
  (List.isChain_map Prod.fst).symm

theorem alt_of_fst_eq {l l' : List (Bool × Mat 3)} (h : l.map Prod.fst = l'.map Prod.fst)
    (hl : Alt l) : Alt l' := by
  rw [alt_iff] at hl ⊢; rwa [← h]

/-- Inverse of a list of letters, as a list of letters. -/
def invRev (l : List (Bool × Mat 3)) : List (Bool × Mat 3) :=
  (l.map fun x => (x.1, x.2ᴴ)).reverse

theorem invRev_prod (l : List (Bool × Mat 3)) :
    ((invRev l).map Prod.snd).prod = ((l.map Prod.snd).prod)ᴴ := by
  induction l with
  | nil => simp [invRev]
  | cons x l ih =>
    simp only [invRev, List.map_cons, List.reverse_cons, List.map_append, List.prod_append,
      List.map_reverse, List.map_map] at ih ⊢
    simp only [Function.comp_def] at ih ⊢
    rw [ih]; simp [conjTranspose_mul]

theorem invRev_letters {l : List (Bool × Mat 3)} (hl : ∀ x ∈ l, IsLetter x) :
    ∀ x ∈ invRev l, IsLetter x := by
  intro x hx
  simp only [invRev, List.mem_reverse, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact letter_ct (hl y hy)

theorem invRev_fst (l : List (Bool × Mat 3)) :
    (invRev l).map Prod.fst = (l.map Prod.fst).reverse := by
  simp [invRev, List.map_reverse, Function.comp_def]

theorem alt_invRev {l : List (Bool × Mat 3)} (hl : Alt l) : Alt (invRev l) := by
  rw [alt_iff, invRev_fst, List.isChain_reverse]
  rw [alt_iff] at hl
  exact hl.imp fun a b h => Ne.symm h

/-- Ping-pong with a trailing element of `C`. -/
theorem pingpong_C {l : List (Bool × Mat 3)} (hl : ∀ x ∈ l, IsLetter x) (halt : Alt l)
    (hne : l ≠ []) {d : Mat 3} (hd : IsC d) : (l.map Prod.snd).prod * d ≠ 1 := by
  rcases l.eq_nil_or_concat with rfl | ⟨l0, z, rfl⟩
  · exact absurd rfl hne
  simp only [List.concat_eq_append] at hl halt ⊢
  have hz := hl z (by simp)
  set l' := l0 ++ [(z.1, z.2 * d)]
  have hl' : ∀ x ∈ l', IsLetter x := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hl x (by simp [h])
    · rw [List.mem_singleton.mp h]; exact letter_mul_right hz hd
  have halt' : Alt l' := alt_of_fst_eq (by simp [l']) halt
  have hp : (l'.map Prod.snd).prod = ((l0 ++ [z]).map Prod.snd).prod * d := by
    simp [l', Matrix.mul_assoc]
  rw [← hp]
  exact pingpong hl' halt' (by simp [l'])

/-! ## Uniqueness of the normal form -/

/-- Normal-form data: layers alternate and `c ∈ C`. -/
def IsNF (l : List (Bool × Mat 3)) (c : Mat 3) : Prop :=
  (∀ x ∈ l, IsRep x) ∧ Alt l ∧ IsC c

/-- The matrix of normal-form data. -/
def nfMat (l : List (Bool × Mat 3)) (c : Mat 3) : Mat 3 := (l.map Prod.snd).prod * c

theorem prod_mem_of_letters {l : List (Bool × Mat 3)} (hl : ∀ x ∈ l, IsLetter x) :
    (l.map Prod.snd).prod ∈ unitaryGroup (Fin 3) GaussRat := prod_mem hl

theorem alt_append_junction {a b : List (Bool × Mat 3)} (ha : Alt a) (hb : Alt b)
    (hj : ∀ x ∈ a.getLast?, ∀ y ∈ b.head?, x.1 ≠ y.1) : Alt (a ++ b) :=
  List.isChain_append.mpr ⟨ha, hb, hj⟩

theorem getLast?_invRev (l : List (Bool × Mat 3)) :
    (invRev l).getLast? = l.head?.map (fun x => (x.1, x.2ᴴ)) := by
  simp [invRev, List.getLast?_reverse, List.head?_map]

/-- The two products in the contradiction case. -/
theorem key_eq {Px Py c c' : Mat 3} (hPy : Py ∈ unitaryGroup (Fin 3) GaussRat)
    (hc' : c' ∈ unitaryGroup (Fin 3) GaussRat) (hE : Px * c = Py * c') :
    Pyᴴ * Px * (c * c'ᴴ) = 1 := by
  calc Pyᴴ * Px * (c * c'ᴴ) = Pyᴴ * (Px * c) * c'ᴴ := by simp only [Matrix.mul_assoc]
    _ = Pyᴴ * (Py * c') * c'ᴴ := by rw [hE]
    _ = 1 := by rw [← Matrix.mul_assoc, unitary_ct_mul hPy, Matrix.one_mul, unitary_mul_ct hc']

/-- **Uniqueness of the normal form.** -/
theorem nf_unique (l : List (Bool × Mat 3)) : ∀ (l' : List (Bool × Mat 3)) (c c' : Mat 3),
    IsNF l c → IsNF l' c' → nfMat l c = nfMat l' c' → l = l' ∧ c = c' := by
  induction l with
  | nil =>
    intro l' c c' hn hn' h
    rcases l' with _ | ⟨y, l'0⟩
    · simp only [nfMat, List.map_nil, List.prod_nil, Matrix.one_mul] at h
      exact ⟨rfl, h⟩
    · exfalso
      obtain ⟨hr', ha', hc'⟩ := hn'
      have hl : ∀ x ∈ y :: l'0, IsLetter x := fun x hx => (hr' x hx).letter
      apply pingpong_C hl ha' (List.cons_ne_nil _ _) (hc'.mul hn.2.2.ct)
      have h' : ((y :: l'0).map Prod.snd).prod * c' = c := by
        simpa [nfMat] using h.symm
      rw [← Matrix.mul_assoc, h', unitary_mul_ct hn.2.2.1]
  | cons x l0 ih =>
    intro l' c c' hn hn' h
    obtain ⟨hr, ha, hc⟩ := hn
    have hlx : ∀ z ∈ x :: l0, IsLetter z := fun z hz => (hr z hz).letter
    rcases l' with _ | ⟨y, l'0⟩
    · exfalso
      apply pingpong_C hlx ha (List.cons_ne_nil _ _) (hc.mul hn'.2.2.ct)
      have h' : ((x :: l0).map Prod.snd).prod * c = c' := by simpa [nfMat] using h
      rw [← Matrix.mul_assoc, h', unitary_mul_ct hn'.2.2.1]
    obtain ⟨hr', ha', hc'⟩ := hn'
    have hly : ∀ z ∈ y :: l'0, IsLetter z := fun z hz => (hr' z hz).letter
    by_cases hxy : x = y
    · subst hxy
      have hx := (hlx x (by simp)).mem
      have h0 : nfMat l0 c = nfMat l'0 c' := by
        have := congrArg (fun M => x.2ᴴ * M) h
        simp only [nfMat, List.map_cons, List.prod_cons, Matrix.mul_assoc] at this
        rwa [← Matrix.mul_assoc x.2ᴴ, unitary_ct_mul hx, Matrix.one_mul, ← Matrix.mul_assoc x.2ᴴ,
          unitary_ct_mul hx, Matrix.one_mul] at this
      obtain ⟨rfl, rfl⟩ := ih l'0 c c' ⟨fun z hz => hr z (by simp [hz]), ha.tail, hc⟩
        ⟨fun z hz => hr' z (by simp [hz]), ha'.tail, hc'⟩ h0
      exact ⟨rfl, rfl⟩
    exfalso
    have hPy := prod_mem hly
    have hE : ((x :: l0).map Prod.snd).prod * c = ((y :: l'0).map Prod.snd).prod * c' := h
    have key := key_eq hPy hc'.1 hE
    have hl0 : ∀ z ∈ l0, IsLetter z := fun z hz => hlx z (by simp [hz])
    have hl'0 : ∀ z ∈ l'0, IsLetter z := fun z hz => hly z (by simp [hz])
    by_cases hτ : x.1 = y.1
    · have hne2 : x.2 ≠ y.2 := fun h2 => hxy (Prod.ext hτ h2)
      have hz : IsLetter (x.1, y.2ᴴ * x.2) :=
        reps_distinct (hr x (by simp) : IsRep (x.1, x.2))
          (by rw [hτ]; exact (hr' y (by simp) : IsRep (y.1, y.2))) hne2
      set L := invRev l'0 ++ ((x.1, y.2ᴴ * x.2) :: l0)
      have hL : ∀ z ∈ L, IsLetter z := by
        intro z hzL
        rcases List.mem_append.mp hzL with h1 | h1
        · exact invRev_letters hl'0 z h1
        · rcases List.mem_cons.mp h1 with rfl | h1
          · exact hz
          · exact hl0 z h1
      have hA : Alt L := by
        refine alt_append_junction (alt_invRev ha'.tail)
          (alt_of_fst_eq (by simp) ha) ?_
        intro a haL b hbL
        rw [getLast?_invRev] at haL
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hbL
        subst hbL
        rcases l'0 with _ | ⟨w, l'1⟩
        · simp at haL
        · simp only [List.head?_cons, Option.map_some, Option.mem_def, Option.some.injEq] at haL
          subst haL
          have := (List.isChain_cons_cons.mp ha').1
          simp only [hτ]
          exact Ne.symm this
      have hp : (L.map Prod.snd).prod = ((y :: l'0).map Prod.snd).prodᴴ *
          ((x :: l0).map Prod.snd).prod := by
        simp only [L, List.map_append, List.prod_append, invRev_prod, List.map_cons,
          List.prod_cons, conjTranspose_mul, Matrix.mul_assoc]
      exact pingpong_C hL hA (by simp [L]) (hc.mul hc'.ct) (by rw [hp]; exact key)
    · set L := invRev (y :: l'0) ++ (x :: l0)
      have hL : ∀ z ∈ L, IsLetter z := by
        intro z hzL
        rcases List.mem_append.mp hzL with h1 | h1
        · exact invRev_letters hly z h1
        · exact hlx z h1
      have hA : Alt L := by
        refine alt_append_junction (alt_invRev ha') ha ?_
        intro a haL b hbL
        rw [getLast?_invRev] at haL
        simp only [List.head?_cons, Option.map_some, Option.mem_def, Option.some.injEq] at haL hbL
        subst haL hbL
        exact Ne.symm hτ
      have hp : (L.map Prod.snd).prod = ((y :: l'0).map Prod.snd).prodᴴ *
          ((x :: l0).map Prod.snd).prod := by
        simp only [L, List.map_append, List.prod_append, invRev_prod]
      exact pingpong_C hL hA (by simp [L]) (hc.mul hc'.ct) (by rw [hp]; exact key)

end TwoLevel.ThreeWire
