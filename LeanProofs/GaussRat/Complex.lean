import LeanProofs.GaussRat.InnerProduct

/-!
# The embedding `GaussRat → ℂ`

`toComplex` is the ring embedding `re + im·i ↦ re + im·I`.  It is injective, commutes with
conjugation, carries `norm` to `Complex.normSq`, its range is the set of complex numbers with
rational real and imaginary parts, and a matrix is unitary iff its image in `ℂ` is.
-/

namespace GaussRat

open Matrix ComplexConjugate

variable {n : ℕ}

def toComplex : GaussRat →+* ℂ where
  toFun z := ⟨z.re, z.im⟩
  map_one' := by apply Complex.ext <;> simp
  map_mul' z w := by apply Complex.ext <;> simp
  map_zero' := by apply Complex.ext <;> simp
  map_add' z w := by apply Complex.ext <;> simp

@[simp] theorem toComplex_re (z : GaussRat) : (toComplex z).re = z.re := rfl

@[simp] theorem toComplex_im (z : GaussRat) : (toComplex z).im = z.im := rfl

theorem toComplex_injective : Function.Injective toComplex := fun z w h => by
  ext
  · have h1 : ((z.re : ℚ) : ℝ) = w.re := congrArg Complex.re h
    exact_mod_cast h1
  · have h1 : ((z.im : ℚ) : ℝ) = w.im := congrArg Complex.im h
    exact_mod_cast h1

theorem toComplex_star (z : GaussRat) : toComplex (star z) = conj (toComplex z) := by
  apply Complex.ext <;> simp

theorem toComplex_I : toComplex I = Complex.I := by
  apply Complex.ext <;> simp

theorem toComplex_ratCast (q : ℚ) : toComplex q = q := by
  apply Complex.ext <;> simp

theorem toComplex_norm (z : GaussRat) : ((z.norm : ℚ) : ℝ) = Complex.normSq (toComplex z) := by
  simp [norm, Complex.normSq_apply]

theorem range_toComplex :
    Set.range toComplex = {w : ℂ | ∃ a b : ℚ, w = a + b * Complex.I} := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z.re, z.im, by apply Complex.ext <;> simp⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨⟨a, b⟩, by apply Complex.ext <;> simp⟩

theorem toComplex_semiconj : Function.Semiconj toComplex star star := toComplex_star

theorem map_toComplex_mem_unitaryGroup_iff {M : Mat n} :
    M.map toComplex ∈ unitaryGroup (Fin n) ℂ ↔ M ∈ unitaryGroup (Fin n) GaussRat := by
  rw [mem_unitaryGroup_iff, mem_unitaryGroup_iff, star_eq_conjTranspose, star_eq_conjTranspose,
    ← conjTranspose_map _ toComplex_semiconj, ← Matrix.map_mul,
    ← Matrix.map_one toComplex (map_zero _) (map_one _)]
  exact (map_injective toComplex_injective).eq_iff

end GaussRat
