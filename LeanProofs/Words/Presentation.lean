import LeanProofs.Words.Basic

/-!
# Presentations of the unitary group

`IsPresentation P R` packages the facts that the letters satisfying `P` generate
`unitaryGroup (Fin n) GaussRat` and that the relation `R` is complete for it.  From such a
structure we build the group isomorphism `PresentedGroup (rels P R) ≃* unitaryGroup`.
-/

namespace GaussRat

open Matrix

variable {n : ℕ}

section

variable (P : Mat n → Prop)

open Classical in
noncomputable def letter (G : Mat n) : FreeGroup {G // P G} :=
  if h : P G then FreeGroup.of ⟨G, h⟩ else 1

noncomputable def freeWord (w : List (Mat n)) : FreeGroup {G // P G} := (w.map (letter P)).prod

def rels (R : List (Mat n) → List (Mat n) → Prop) : Set (FreeGroup {G // P G}) :=
  {r | ∃ v w, R v w ∧ r = freeWord P v * (freeWord P w)⁻¹}

@[simp] theorem freeWord_nil : freeWord P [] = 1 := rfl

theorem freeWord_cons (G : Mat n) (w : List (Mat n)) :
    freeWord P (G :: w) = letter P G * freeWord P w := by
  simp [freeWord]

theorem freeWord_append (v w : List (Mat n)) :
    freeWord P (v ++ w) = freeWord P v * freeWord P w := by
  simp [freeWord]

theorem letter_of {G : Mat n} (h : P G) : letter P G = FreeGroup.of ⟨G, h⟩ := by
  simp [letter, h]

end

structure IsPresentation (P : Mat n → Prop) (R : List (Mat n) → List (Mat n) → Prop) :
    Prop where
  unitary : ∀ G, P G → G ∈ unitaryGroup (Fin n) GaussRat
  rel_on : ∀ v w : List (Mat n), R v w → (∀ G ∈ v, P G) ∧ (∀ G ∈ w, P G)
  sound : ∀ v w : List (Mat n), R v w → v.prod = w.prod
  cancel : ∀ G, P G → R [Gᴴ, G] []
  surj : ∀ M ∈ unitaryGroup (Fin n) GaussRat, ∃ w : List (Mat n), (∀ G ∈ w, P G) ∧ w.prod = M
  complete : ∀ v w : List (Mat n), (∀ G ∈ v, P G) → (∀ G ∈ w, P G) → v.prod = w.prod → WordEquiv R v w

namespace IsPresentation

variable {P : Mat n → Prop} {R : List (Mat n) → List (Mat n) → Prop} (h : IsPresentation P R)
include h

theorem star_mem {G : Mat n} (hG : P G) : P Gᴴ :=
  (h.rel_on _ _ (h.cancel G hG)).1 _ List.mem_cons_self

def gen (x : {G // P G}) : unitaryGroup (Fin n) GaussRat := ⟨x.1, h.unitary x.1 x.2⟩

theorem lift_freeWord {w : List (Mat n)} (hw : ∀ G ∈ w, P G) :
    ((FreeGroup.lift h.gen (freeWord P w) : unitaryGroup (Fin n) GaussRat) : Mat n) = w.prod := by
  induction w with
  | nil => simp
  | cons G w ih =>
    rw [freeWord_cons, letter_of P (hw G List.mem_cons_self), map_mul, Submonoid.coe_mul,
      FreeGroup.lift_apply_of, ih fun H hH => hw H (List.mem_cons_of_mem _ hH), List.prod_cons]
    rfl

theorem lift_rels : ∀ r ∈ rels P R, FreeGroup.lift h.gen r = 1 := by
  rintro _ ⟨v, w, hvw, rfl⟩
  obtain ⟨hv, hw⟩ := h.rel_on v w hvw
  rw [map_mul, map_inv, mul_inv_eq_one]
  exact Subtype.ext ((h.lift_freeWord hv).trans ((h.sound v w hvw).trans (h.lift_freeWord hw).symm))

noncomputable def toUnitary : PresentedGroup (rels P R) →* unitaryGroup (Fin n) GaussRat :=
  PresentedGroup.toGroup h.lift_rels

theorem toUnitary_mk {w : List (Mat n)} (hw : ∀ G ∈ w, P G) :
    ((h.toUnitary (PresentedGroup.mk _ (freeWord P w)) : unitaryGroup (Fin n) GaussRat) :
      Mat n) = w.prod :=
  h.lift_freeWord hw

omit h in
theorem mk_eq_of_wordEquiv {v w : List (Mat n)} (hvw : WordEquiv R v w) :
    PresentedGroup.mk (rels P R) (freeWord P v) = PresentedGroup.mk (rels P R) (freeWord P w) := by
  induction hvw with
  | rel hr => exact PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨_, _, hr, rfl⟩
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | append _ _ ih₁ ih₂ => rw [freeWord_append, freeWord_append, map_mul, map_mul, ih₁, ih₂]

theorem exists_word (x : PresentedGroup (rels P R)) :
    ∃ w, (∀ G ∈ w, P G) ∧ x = PresentedGroup.mk _ (freeWord P w) := by
  obtain ⟨g, rfl⟩ := PresentedGroup.mk_surjective _ x
  induction g using FreeGroup.induction_on with
  | one => exact ⟨[], by simp, by simp⟩
  | of y => exact ⟨[y.1], by simpa using y.2, by simp [freeWord, letter_of P y.2]⟩
  | inv_of y _ =>
    refine ⟨[y.1ᴴ], by simpa using h.star_mem y.2, ?_⟩
    have hc := mk_eq_of_wordEquiv (P := P) (WordEquiv.rel (h.cancel y.1 y.2))
    rw [show [y.1ᴴ, y.1] = [y.1ᴴ] ++ [y.1] from rfl, freeWord_append, map_mul] at hc
    have hy : freeWord P [y.1] = FreeGroup.of y := by simp [freeWord, letter_of P y.2]
    rw [hy, freeWord_nil, map_one] at hc
    rw [map_inv, eq_comm, ← mul_eq_one_iff_eq_inv, hc]
  | mul a b iha ihb =>
    obtain ⟨v, hv, hva⟩ := iha
    obtain ⟨w, hw, hwb⟩ := ihb
    refine ⟨v ++ w, fun G hG => ?_, by rw [map_mul, hva, hwb, freeWord_append, map_mul]⟩
    rcases List.mem_append.mp hG with hG | hG
    · exact hv G hG
    · exact hw G hG

theorem toUnitary_bijective : Function.Bijective h.toUnitary := by
  constructor
  · intro x y hxy
    obtain ⟨v, hv, rfl⟩ := h.exists_word x
    obtain ⟨w, hw, rfl⟩ := h.exists_word y
    have := congrArg Subtype.val hxy
    rw [h.toUnitary_mk hv, h.toUnitary_mk hw] at this
    exact mk_eq_of_wordEquiv (P := P) (h.complete v w hv hw this)
  · intro M
    obtain ⟨w, hw, hM⟩ := h.surj M M.2
    exact ⟨_, Subtype.ext ((h.toUnitary_mk hw).trans hM)⟩

noncomputable def equiv : PresentedGroup (rels P R) ≃* unitaryGroup (Fin n) GaussRat :=
  MulEquiv.ofBijective h.toUnitary h.toUnitary_bijective

theorem equiv_mk {w : List (Mat n)} (hw : ∀ G ∈ w, P G) :
    ((h.equiv (PresentedGroup.mk _ (freeWord P w)) : unitaryGroup (Fin n) GaussRat) : Mat n) =
      w.prod :=
  h.toUnitary_mk hw

end IsPresentation

end GaussRat
