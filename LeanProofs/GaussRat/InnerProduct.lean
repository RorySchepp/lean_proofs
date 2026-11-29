import LeanProofs.GaussRat.Basic

/-!
# Vectors and matrices over `GaussRat`

`Mat n` is the type of `n × n` matrices over `GaussRat` and `e t` the `t`-th basis vector.
We define the Hermitian inner product `inner x y = ∑ star (x k) * y k`, the rational squared
norm `nrmSq`, unit vectors `IsUnitVec` and the support `supp` of a vector, and prove the
basic algebra of these together with standard facts about unitary matrices.
-/

namespace GaussRat

open Matrix

variable {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) GaussRat

abbrev e (t : Fin n) : Fin n → GaussRat := Pi.single t 1

def inner (x y : Fin n → GaussRat) : GaussRat := ∑ k, star (x k) * y k

def nrmSq (x : Fin n → GaussRat) : ℚ := ∑ k, (x k).norm

def IsUnitVec (x : Fin n → GaussRat) : Prop := nrmSq x = 1

instance (x : Fin n → GaussRat) : Decidable (IsUnitVec x) :=
  inferInstanceAs (Decidable (nrmSq x = 1))

def supp (x : Fin n → GaussRat) : Finset (Fin n) := Finset.univ.filter (fun k => x k ≠ 0)

theorem mem_supp {x : Fin n → GaussRat} {k : Fin n} : k ∈ supp x ↔ x k ≠ 0 := by
  simp [supp]

theorem not_mem_supp {x : Fin n → GaussRat} {k : Fin n} : k ∉ supp x ↔ x k = 0 := by
  simp [supp]

theorem unitary_ct_mul {M : Mat n} (hM : M ∈ unitaryGroup (Fin n) GaussRat) : Mᴴ * M = 1 := by
  rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff').mp hM

theorem unitary_mul_ct {M : Mat n} (hM : M ∈ unitaryGroup (Fin n) GaussRat) : M * Mᴴ = 1 := by
  rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff).mp hM

theorem unitary_ct_mem {M : Mat n} (hM : M ∈ unitaryGroup (Fin n) GaussRat) :
    Mᴴ ∈ unitaryGroup (Fin n) GaussRat := by
  rw [← star_eq_conjTranspose]; exact Unitary.star_mem hM

theorem ct_mulVec_of_mulVec {M : Mat n} (hM : M ∈ unitaryGroup (Fin n) GaussRat)
    {x y : Fin n → GaussRat} (h : M *ᵥ x = y) : Mᴴ *ᵥ y = x := by
  rw [← h, mulVec_mulVec, unitary_ct_mul hM, one_mulVec]

theorem mat_ext_mulVec {M N : Mat n} (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N := by
  ext i j : 1
  simpa [mulVec_single_one] using congrFun (h (Pi.single j 1)) i

theorem eq_one_of_mulVec_single {C : Mat n} (h : ∀ i, C *ᵥ e i = e i) : C = 1 := by
  ext a b : 1
  have := congrFun (h b) a
  rw [mulVec_single_one] at this
  rw [Matrix.one_apply]
  simpa [Pi.single_apply, eq_comm] using this

theorem inner_eq_dotProduct (x y : Fin n → GaussRat) : inner x y = star x ⬝ᵥ y := rfl

theorem inner_self (x : Fin n → GaussRat) : inner x x = (nrmSq x : GaussRat) := by
  simp only [inner, nrmSq, star_mul_eq]
  push_cast
  rfl

theorem nrmSq_nonneg (x : Fin n → GaussRat) : 0 ≤ nrmSq x :=
  Finset.sum_nonneg fun k _ => norm_nonneg (x k)

theorem nrmSq_eq_zero {x : Fin n → GaussRat} : nrmSq x = 0 ↔ x = 0 := by
  rw [nrmSq, Finset.sum_eq_zero_iff_of_nonneg fun k _ => norm_nonneg (x k)]
  simp only [Finset.mem_univ, true_implies, norm_eq_zero]
  exact ⟨fun h => funext h, fun h k => by simp [h]⟩

theorem inner_self_eq_zero {x : Fin n → GaussRat} : inner x x = 0 ↔ x = 0 := by
  rw [inner_self, ← Rat.cast_zero, ratCast_inj, nrmSq_eq_zero]

theorem inner_self_ne_zero {a : Fin n → GaussRat} (ha : a ≠ 0) : inner a a ≠ 0 :=
  fun h => ha (inner_self_eq_zero.mp h)

theorem star_inner (x y : Fin n → GaussRat) : star (inner x y) = inner y x := by
  simp only [inner, star_sum, star_mul, star_star, mul_comm]

theorem star_inner_self (x : Fin n → GaussRat) : star (inner x x) = inner x x := star_inner x x

theorem inner_eq_zero_symm {x y : Fin n → GaussRat} (h : inner x y = 0) : inner y x = 0 := by
  rw [← star_inner, h, star_zero]

theorem inner_zero_right (x : Fin n → GaussRat) : inner x 0 = 0 := by simp [inner]

theorem inner_zero_left (x : Fin n → GaussRat) : inner 0 x = 0 := by simp [inner]

theorem inner_add_left (x y z : Fin n → GaussRat) : inner (x + y) z = inner x z + inner y z := by
  simp only [inner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

theorem inner_add_right (x y z : Fin n → GaussRat) : inner x (y + z) = inner x y + inner x z := by
  simp only [inner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem inner_sub_left (x y z : Fin n → GaussRat) :
    inner (x - y) z = inner x z - inner y z := by
  simp only [inner, Pi.sub_apply, star_sub, sub_mul, Finset.sum_sub_distrib]

theorem inner_sub_right (x y z : Fin n → GaussRat) :
    inner x (y - z) = inner x y - inner x z := by
  simp only [inner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem inner_smul_left (k : GaussRat) (x y : Fin n → GaussRat) :
    inner (k • x) y = star k * inner x y := by
  simp only [inner, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem inner_smul_right (k : GaussRat) (x y : Fin n → GaussRat) :
    inner x (k • y) = k * inner x y := by
  simp only [inner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem inner_smul_self (k : GaussRat) (a : Fin n → GaussRat) :
    inner (k • a) (k • a) = star k * k * inner a a := by
  rw [inner_smul_left, inner_smul_right]; ring

theorem inner_single_left (j : Fin n) (c : GaussRat) (v : Fin n → GaussRat) :
    inner (Pi.single j c) v = star c * v j := by
  rw [inner, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem inner_single_one_left (i : Fin n) (w : Fin n → GaussRat) : inner (e i) w = w i := by
  rw [inner_single_left, star_one, one_mul]

theorem inner_pair_left {q r : Fin n} (x y : GaussRat) (v : Fin n → GaussRat) :
    inner (Pi.single q x + Pi.single r y) v = star x * v q + star y * v r := by
  rw [inner_add_left, inner_single_left, inner_single_left]

theorem inner_mulVec_left (A : Mat n) (x y : Fin n → GaussRat) :
    inner (A *ᵥ x) y = inner x (Aᴴ *ᵥ y) := by
  rw [inner_eq_dotProduct, inner_eq_dotProduct, star_mulVec, dotProduct_mulVec]

theorem inner_mulVec_right (A : Mat n) (x y : Fin n → GaussRat) :
    inner x (A *ᵥ y) = inner (Aᴴ *ᵥ x) y := by
  rw [inner_mulVec_left, conjTranspose_conjTranspose]

theorem inner_unitary {M : Mat n} (hM : M ∈ unitaryGroup (Fin n) GaussRat)
    (x y : Fin n → GaussRat) : inner (M *ᵥ x) (M *ᵥ y) = inner x y := by
  rw [inner_mulVec_left, mulVec_mulVec, unitary_ct_mul hM, one_mulVec]

theorem nrmSq_eq_of_inner {x y : Fin n → GaussRat} (h : inner x x = inner y y) :
    nrmSq x = nrmSq y := by
  rwa [inner_self, inner_self, ratCast_inj] at h

theorem isUnitVec_unitary {M : Mat n} (hM : M ∈ unitaryGroup (Fin n) GaussRat)
    {x : Fin n → GaussRat} (hx : IsUnitVec x) : IsUnitVec (M *ᵥ x) := by
  unfold IsUnitVec at *
  rw [← hx]
  exact nrmSq_eq_of_inner (inner_unitary hM x x)

theorem unitary_mulVec_single_apply {C : Mat n} (hC : C ∈ unitaryGroup (Fin n) GaussRat)
    {i j : Fin n} (hij : i ≠ j) (hfix : C *ᵥ e i = e i) : (C *ᵥ e j) i = 0 := by
  rw [← inner_single_one_left i (C *ᵥ e j), ← hfix, inner_unitary hC, inner_single_one_left]
  simp [Ne.symm hij]

theorem nrmSq_single (j : Fin n) (c : GaussRat) : nrmSq (Pi.single j c) = c.norm := by
  rw [nrmSq, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem isUnitVec_single (j : Fin n) : IsUnitVec (e j) := by
  simp [IsUnitVec, nrmSq_single]

theorem nrmSq_eq_sum_supp (x : Fin n → GaussRat) : nrmSq x = ∑ k ∈ supp x, (x k).norm := by
  rw [nrmSq, supp, Finset.sum_filter]
  exact Finset.sum_congr rfl fun k _ => by split_ifs with h <;> simp_all

theorem supp_eq_empty {x : Fin n → GaussRat} : supp x = ∅ ↔ x = 0 := by
  rw [supp, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, true_implies, not_not]
  exact ⟨fun h => funext h, fun h k => by simp [h]⟩

theorem supp_nonempty_of_isUnitVec {x : Fin n → GaussRat} (hx : IsUnitVec x) :
    (supp x).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty, Ne, supp_eq_empty]
  rintro rfl
  simp [IsUnitVec, nrmSq] at hx

theorem supp_single_subset (j : Fin n) (c : GaussRat) : supp (Pi.single j c) ⊆ {j} := by
  intro k hk
  rw [mem_supp] at hk
  rw [Finset.mem_singleton]
  by_contra h
  exact hk (by simp [h])

theorem supp_subset_of {x : Fin n → GaussRat} {A : Finset (Fin n)} (h : ∀ k ∉ A, x k = 0) :
    supp x ⊆ A := by
  intro k hk
  by_contra h'
  exact mem_supp.mp hk (h k h')

theorem eq_zero_of_not_mem_supp {x : Fin n → GaussRat} {A : Finset (Fin n)} (hx : supp x ⊆ A)
    {k : Fin n} (hk : k ∉ A) : x k = 0 :=
  not_mem_supp.mp fun h => hk (hx h)

end GaussRat
