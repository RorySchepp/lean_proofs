import LeanProofs.Bounded.E0

/-!
# A computable model of dyadic Gaussian matrices

`ZM` is a `4 × 4` matrix of Gaussian integers, as a list of `16` pairs (row-major); `toMatS e A`
is the matrix `A / 2ᵉ` over `GaussRat`.  Products and conjugate transposes are computed on the
model (`zmul`, `zct`), so that integrality of long products can be checked by the kernel
(`zdiv`).
-/

namespace TwoLevel.Bounded

open GaussRat Matrix TwoLevel.ThreeWire

/-- A `4 × 4` Gaussian-integer matrix, row-major. -/
abbrev ZM := List (ℤ × ℤ)

def zget (A : ZM) (i j : ℕ) : ℤ × ℤ := A.getD (4 * i + j) (0, 0)

def zmulE (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def zaddE (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)

def zentry (A B : ZM) (i j : ℕ) : ℤ × ℤ :=
  zaddE (zaddE (zmulE (zget A i 0) (zget B 0 j)) (zmulE (zget A i 1) (zget B 1 j)))
    (zaddE (zmulE (zget A i 2) (zget B 2 j)) (zmulE (zget A i 3) (zget B 3 j)))

def zmul (A B : ZM) : ZM := (List.range 16).map fun t => zentry A B (t / 4) (t % 4)

def zct (A : ZM) : ZM :=
  (List.range 16).map fun t => ((zget A (t % 4) (t / 4)).1, -(zget A (t % 4) (t / 4)).2)

def zone : ZM := (List.range 16).map fun t => if t / 4 = t % 4 then (1, 0) else (0, 0)

/-- All entries of `A` are divisible by `2ᵉ`. -/
def zdiv (e : ℕ) (A : ZM) : Bool := A.all fun a => a.1 % 2 ^ e == 0 && a.2 % 2 ^ e == 0

/-- The matrix `A / 2ᵉ`. -/
def toMatS (e : ℕ) (A : ZM) : Mat 4 :=
  fun i j => ⟨((zget A i j).1 : ℚ) / 2 ^ e, ((zget A i j).2 : ℚ) / 2 ^ e⟩

theorem zget_map (f : ℕ → ℤ × ℤ) (i j : Fin 4) :
    zget ((List.range 16).map f) i j = f (4 * i + j) := by
  have h : 4 * (i : ℕ) + j < 16 := by omega
  simp [zget, List.getD_eq_getElem?_getD, h]

theorem div4 (i j : Fin 4) : (4 * (i : ℕ) + j) / 4 = i := by omega

theorem mod4 (i j : Fin 4) : (4 * (i : ℕ) + j) % 4 = j := by omega

theorem toMatS_mul (a b : ℕ) (A B : ZM) :
    toMatS a A * toMatS b B = toMatS (a + b) (zmul A B) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [toMatS, zmul, zget_map, div4, mod4, zentry, zaddE, zmulE]
  ext <;> simp [pow_add] <;> field_simp <;> ring

theorem toMatS_ct (a : ℕ) (A : ZM) : (toMatS a A)ᴴ = toMatS a (zct A) := by
  refine Matrix.ext fun i j => ?_
  simp only [conjTranspose_apply, toMatS, zct, zget_map, div4, mod4]
  ext <;> simp [neg_div]

theorem toMatS_one : toMatS 0 zone = 1 := by
  refine Matrix.ext fun i j => ?_
  simp only [toMatS, zone, zget_map, div4, mod4]
  fin_cases i <;> fin_cases j <;> ext <;> simp

theorem isIntMat4_of_zdiv {e : ℕ} {A : ZM} (h : zdiv e A = true) : IsIntMat4 (toMatS e A) := by
  intro i j
  have hmem : zget A i j ∈ A ∨ zget A i j = (0, 0) := by
    unfold zget
    rcases Nat.lt_or_ge (4 * (i : ℕ) + j) A.length with hl | hl
    · left; rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem _
    · right; rw [List.getD_eq_default _ _ hl]
  have hd : (zget A i j).1 % 2 ^ e = 0 ∧ (zget A i j).2 % 2 ^ e = 0 := by
    rcases hmem with hm | hm
    · have := List.all_eq_true.1 h _ hm
      simpa using this
    · rw [hm]; simp
  obtain ⟨⟨c, hc⟩, ⟨d, hd'⟩⟩ := And.intro (Int.dvd_of_emod_eq_zero hd.1)
    (Int.dvd_of_emod_eq_zero hd.2)
  have h2 : (2 : ℚ) ^ e ≠ 0 := pow_ne_zero _ two_ne_zero
  refine ⟨?_, ?_⟩
  · show IsIntQ (((zget A i j).1 : ℚ) / 2 ^ e)
    rw [hc]; push_cast; rw [mul_div_cancel_left₀ _ h2]; exact isIntQ_intCast c
  · show IsIntQ (((zget A i j).2 : ℚ) / 2 ^ e)
    rw [hd']; push_cast; rw [mul_div_cancel_left₀ _ h2]; exact isIntQ_intCast d

/-- The product of a word, in the model. -/
def zprod (l : List ZM) : ZM := l.foldr zmul zone

theorem prod_toMatS {l : List (Mat 4)} {lz : List ZM} (h : List.Forall₂ (fun G A => G = toMatS 1 A) l lz) :
    l.prod = toMatS l.length (zprod lz) := by
  induction h with
  | nil => simp [zprod, toMatS_one]
  | cons hGA _ ih =>
    rw [List.prod_cons, hGA, ih, toMatS_mul, List.length_cons, add_comm]
    rfl

end TwoLevel.Bounded
