import LeanProofs.QuasiReflection.Front
import LeanProofs.QuasiReflection.Generate
import LeanProofs.Words.Presentation

/-!
# Quasi-reflections present the unitary group

Two words of quasi-reflections with the same product are `TEquiv`-related
(`tequiv_of_prod_eq`), so quasi-reflections with the relations `Table1` present
`unitaryGroup (Fin n) GaussRat` (`qrPresentationEquiv`).
-/

namespace GaussRat

open Matrix

variable {n : ℕ}

theorem tequiv_of_prod_eq {w w' : List (Mat n)} (hw : ∀ G ∈ w, IsQuasiReflection G)
    (hw' : ∀ G ∈ w', IsQuasiReflection G) (h : w.prod = w'.prod) : TEquiv w w' :=
  WordEquiv.of_inv_cancel_and_trivial (P := IsQuasiReflection)
    (fun _ hG => hG.mem_unitaryGroup) (fun _ hG => hG.conjTranspose)
    (fun _ hG => .rel (Table1.cancel hG))
    (fun W hW hp => tequiv_nil_of_prod_eq_one _ W rfl hW hp) hw hw' h

theorem tequiv_iff_prod_eq {w w' : List (Mat n)} (hw : ∀ G ∈ w, IsQuasiReflection G)
    (hw' : ∀ G ∈ w', IsQuasiReflection G) : TEquiv w w' ↔ w.prod = w'.prod :=
  ⟨TEquiv.prod_eq, tequiv_of_prod_eq hw hw'⟩

theorem isPresentation_qr : IsPresentation (IsQuasiReflection (n := n)) Table1 where
  unitary _ hG := hG.mem_unitaryGroup
  rel_on _ _ h := h.rel_on
  sound _ _ h := h.prod_eq
  cancel _ hG := Table1.cancel hG
  surj _ hM := exists_qr_word hM
  complete _ _ hv hw h := tequiv_of_prod_eq hv hw h

noncomputable def qrPresentationEquiv :
    PresentedGroup (rels (IsQuasiReflection (n := n)) Table1) ≃* unitaryGroup (Fin n) GaussRat :=
  isPresentation_qr.equiv

theorem qrPresentationEquiv_mk {w : List (Mat n)} (hw : ∀ G ∈ w, IsQuasiReflection G) :
    ((qrPresentationEquiv (PresentedGroup.mk _ (freeWord IsQuasiReflection w)) :
      unitaryGroup (Fin n) GaussRat) : Mat n) = w.prod :=
  isPresentation_qr.equiv_mk hw

end GaussRat
