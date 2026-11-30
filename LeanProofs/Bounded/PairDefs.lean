import LeanProofs.Bounded.PairGates
import LeanProofs.Bounded.Realize
import LeanProofs.Bounded.OddRealize

/-!
# Near-one certificates: definitions

For each of the `46` even neighbours `Y E0` and each of the `105` odd neighbours `w Lstd` of
`E0`, `PairData` asks for a word `V` of at most six gates with `Vᴴ Y w` integral: then
`Y w Lstd = V Lstd`.  `pairOK_of` reduces this to a kernel computation in the model
(`PairModel.lean`) over the gates `pgl` (`PairGates.lean`).
-/

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix Codes

/-- The `n`-th gate of `pgl`. -/
def gm (n : ℕ) : Mat 4 := pgl.getD n 1

/-- The `n`-th gate of `pgl`, doubled, in the model. -/
def gz (n : ℕ) : ZM := pzl.getD n []

/-- The model check of a certificate: `oi`, `vi` index gates, and `(V)ᴴ Y w` is integral, for
`Y = YZ / 4`, `w` the word `oi` and `V` the word `vi`. -/
def pchk (YZ : ZM) (oi vi : List ℕ) : Bool :=
  decide (vi.length ≤ 6) && oi.all (· < 48) && vi.all (· < 48) &&
    zdiv (vi.length + 2 + oi.length) (zmul (zmul (zct (zprod (vi.map gz))) YZ) (zprod (oi.map gz)))

theorem gm_spec {n : ℕ} (h : n < 48) : IsGt (gm n) ∧ gm n = toMatS 1 (gz n) := by
  refine ⟨pgl_isGt _ ?_, ?_⟩
  · unfold gm
    rw [List.getD_eq_getElem _ _ (by rw [pgl_length]; exact h)]
    exact List.getElem_mem _
  · have := List.all_eq_true.1 pzl_eq n (List.mem_range.2 h)
    exact of_decide_eq_true this

theorem forall₂_map {is : List ℕ} (h : is.all (· < 48) = true) :
    List.Forall₂ (fun G A => G = toMatS 1 A) (is.map gm) (is.map gz) := by
  induction is with
  | nil => exact .nil
  | cons n is ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .cons (gm_spec h.1).2 (ih h.2)

theorem isGt_map {is : List ℕ} (h : is.all (· < 48) = true) : ∀ G ∈ is.map gm, IsGt G := by
  intro G hG
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hG
  exact (gm_spec (by simpa using List.all_eq_true.1 h n hn)).1

/-- The near-one certificates for the even neighbour with codes `g`. -/
def PairData (g : List ℕ) : Prop :=
  ∃ Y, NbrCertY g Y ∧ ∀ q ∈ oddData, ∃ l, OddCertL q.2 l ∧
    ∃ V : List (Mat 4), (∀ G ∈ V, IsGt G) ∧ V.length ≤ 6 ∧ IsIntMat4 ((V.prod)ᴴ * Y * l.prod)

theorem pairOK_of {Y : Mat 4} {YZ : ZM} {l : List (Mat 4)} (oi vi : List ℕ)
    (hl : l = oi.map gm) (hYZ : Y = toMatS 2 YZ) (hc : pchk YZ oi vi = true) :
    ∃ V : List (Mat 4), (∀ G ∈ V, IsGt G) ∧ V.length ≤ 6 ∧
      IsIntMat4 ((V.prod)ᴴ * Y * l.prod) := by
  simp only [pchk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨h6, ho⟩, hv⟩, hz⟩ := hc
  refine ⟨vi.map gm, isGt_map hv, by simpa using h6, ?_⟩
  rw [prod_toMatS (forall₂_map hv), hl, prod_toMatS (forall₂_map ho), hYZ, toMatS_ct,
    toMatS_mul, toMatS_mul]
  simp only [List.length_map]
  exact isIntMat4_of_zdiv hz

end TwoLevel.Bounded
