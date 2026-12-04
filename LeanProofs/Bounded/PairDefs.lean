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
def gz (n : ℕ) : ZM := pzf n

/-- `l.all (· < 48)`, by `List.rec` (the kernel evaluates it faster). -/
def allLt48 (l : List ℕ) : Bool := List.rec true (fun n _ ih => Nat.blt n 48 && ih) l

/-- `l.length`, by `List.rec`. -/
def lenR (l : List ℕ) : ℕ := List.rec 0 (fun _ _ ih => ih + 1) l

/-- The product of the gates `gz n` for `n ∈ l`, by `List.rec`, without a trailing identity. -/
def wprod (l : List ℕ) : ZM :=
  List.rec zone (fun n t ih => List.rec (gz n) (fun _ _ _ => zmul (gz n) ih) t) l

/-- `wprod l` mod `MR`. -/
def wprodR (l : List ℕ) : ZR :=
  List.rec (zred zone) (fun n t ih => List.rec (zred (gz n)) (fun _ _ _ => rmul (zred (gz n)) ih) t) l

/-- The model check of a certificate: `oi`, `vi` index gates, and `(V)ᴴ Y w` is integral, for
`Y = YZ / 4`, `w` the word `oi` and `V` the word `vi`.  The product is computed mod `MR`. -/
def pchk (YZ : ZM) (oi vi : List ℕ) : Bool :=
  Nat.ble (lenR vi) 6 && Nat.ble (lenR vi + 2 + lenR oi) 16 && allLt48 oi && allLt48 vi &&
    rdiv (lenR vi + 2 + lenR oi) (rmul (rmul (rct (wprodR vi)) (zred YZ)) (wprodR oi))

theorem relM_wprod (l : List ℕ) : RelM (wprod l) (wprodR l) := by
  induction l with
  | nil => exact relM_red _
  | cons n t ih =>
    cases t with
    | nil => exact relM_red _
    | cons m t => exact (relM_red _).mul ih

theorem lenR_eq (l : List ℕ) : lenR l = l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [lenR] at ih ⊢; rw [ih]; rfl

theorem allLt48_iff {l : List ℕ} : allLt48 l = true ↔ ∀ n ∈ l, n < 48 := by
  induction l with
  | nil => simp [allLt48]
  | cons n l ih =>
    simp only [allLt48] at ih ⊢
    simp [ih, Nat.blt_eq]

theorem gm_spec {n : ℕ} (h : n < 48) : IsGt (gm n) ∧ gm n = toMatS 1 (gz n) := by
  refine ⟨pgl_isGt _ ?_, ?_⟩
  · unfold gm
    rw [List.getD_eq_getElem _ _ (by rw [pgl_length]; exact h)]
    exact List.getElem_mem _
  · have := List.all_eq_true.1 pzl_eq n (List.mem_range.2 h)
    exact of_decide_eq_true this

theorem prod_wprod {l : List ℕ} (h : ∀ n ∈ l, n < 48) :
    (l.map gm).prod = toMatS l.length (wprod l) := by
  induction l with
  | nil => simp [wprod, toMatS_one]
  | cons n t ih =>
    have hn := (gm_spec (h n (by simp))).2
    cases t with
    | nil => simp [wprod, hn]
    | cons m t =>
      rw [List.map_cons, List.prod_cons, ih (fun k hk => h k (by simp [hk])), hn, toMatS_mul,
        List.length_cons, add_comm]
      rfl

theorem isGt_map {is : List ℕ} (h : ∀ n ∈ is, n < 48) : ∀ G ∈ is.map gm, IsGt G := by
  intro G hG
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hG
  exact (gm_spec (h n hn)).1

/-- The near-one certificates for the even neighbour with codes `g`. -/
def PairData (g : List ℕ) : Prop :=
  ∃ Y, NbrCertY g Y ∧ ∀ q ∈ oddData, ∃ l, OddCertL q.2 l ∧
    ∃ V : List (Mat 4), (∀ G ∈ V, IsGt G) ∧ V.length ≤ 6 ∧ IsIntMat4 ((V.prod)ᴴ * Y * l.prod)

theorem pairOK_of {Y : Mat 4} {YZ : ZM} {l : List (Mat 4)} (oi vi : List ℕ)
    (hl : l = oi.map gm) (hYZ : Y = toMatS 2 YZ) (hc : pchk YZ oi vi = true) :
    ∃ V : List (Mat 4), (∀ G ∈ V, IsGt G) ∧ V.length ≤ 6 ∧
      IsIntMat4 ((V.prod)ᴴ * Y * l.prod) := by
  simp only [pchk, Bool.and_eq_true, Nat.ble_eq, allLt48_iff, lenR_eq] at hc
  obtain ⟨⟨⟨⟨h6, he⟩, ho⟩, hv⟩, hz⟩ := hc
  refine ⟨vi.map gm, isGt_map hv, by simpa using h6, ?_⟩
  rw [prod_wprod hv, hl, prod_wprod ho, hYZ, toMatS_ct, toMatS_mul, toMatS_mul]
  exact isIntMat4_of_rdiv he
    ((((relM_wprod vi).ct).mul (relM_red YZ)).mul (relM_wprod oi)) hz

end TwoLevel.Bounded
