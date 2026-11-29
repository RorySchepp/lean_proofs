import LeanProofs.QuasiReflection.Data

/-!
# Linear algebra in the plane of two vectors

`InPlane a b v`: `v` is a combination of `a, b`; `IsIndep a b`: they are linearly
independent.  The vector `perp a b y` is orthogonal to `y` and lies in the plane; it is used
to find orthogonal pairs inside a plane and to show two matrices that agree on such a pair
agree on the plane.
-/

namespace GaussRat

open Matrix

variable {n : ℕ}

def InPlane (a b v : Fin n → GaussRat) : Prop := ∃ s t : GaussRat, v = s • a + t • b

def IsIndep (a b : Fin n → GaussRat) : Prop :=
  ∀ s t : GaussRat, s • a + t • b = 0 → s = 0 ∧ t = 0

variable {a b c u v w x y d q : Fin n → GaussRat}

theorem isIndep_iff : IsIndep a b ↔ LinearIndependent GaussRat ![a, b] :=
  LinearIndependent.pair_iff.symm

theorem IsIndep.left_ne_zero (h : IsIndep a b) : a ≠ 0 := by
  rintro rfl
  exact one_ne_zero (h 1 0 (by simp)).1

theorem IsIndep.right_ne_zero (h : IsIndep a b) : b ≠ 0 := by
  rintro rfl
  exact one_ne_zero (h 0 1 (by simp)).2

theorem inPlane_left : InPlane a b a := ⟨1, 0, by simp⟩

theorem inPlane_right : InPlane a b b := ⟨0, 1, by simp⟩

theorem InPlane.sub (hv : InPlane a b v) (hw : InPlane a b w) : InPlane a b (v - w) := by
  obtain ⟨s, t, rfl⟩ := hv
  obtain ⟨s', t', rfl⟩ := hw
  exact ⟨s - s', t - t', by module⟩

theorem InPlane.smul (hv : InPlane a b v) (r : GaussRat) : InPlane a b (r • v) := by
  obtain ⟨s, t, rfl⟩ := hv
  exact ⟨r * s, r * t, by module⟩

theorem InPlane.map_quasiRefl (hu : InPlane a b u) (hv : InPlane a b v) (μ : GaussRat) :
    InPlane a b (quasiRefl u μ *ᵥ v) := by
  rw [quasiRefl_mulVec]
  generalize (μ - 1) / inner u u * inner u v = κ
  obtain ⟨s, t, rfl⟩ := hv
  obtain ⟨s', t', rfl⟩ := hu
  exact ⟨s + κ * s', t + κ * t', by module⟩

theorem eq_zero_of_inPlane_of_orth (hx : InPlane a b x) (ha : inner x a = 0)
    (hb : inner x b = 0) : x = 0 := by
  obtain ⟨s, t, hxe⟩ := hx
  apply inner_self_eq_zero.mp
  rw [show inner x x = inner x (s • a + t • b) from congrArg (inner x) hxe, inner_add_right, inner_smul_right, inner_smul_right, ha, hb]; ring

def perp (a b y : Fin n → GaussRat) : Fin n → GaussRat := inner y b • a - inner y a • b

theorem inner_perp (a b y : Fin n → GaussRat) : inner y (perp a b y) = 0 := by
  rw [perp, inner_sub_right, inner_smul_right, inner_smul_right]; ring

theorem perp_inPlane (a b y : Fin n → GaussRat) : InPlane a b (perp a b y) :=
  ⟨inner y b, -inner y a, by rw [perp, neg_smul, sub_eq_add_neg]⟩

theorem coeffs_zero_of_perp_eq_zero (ind : IsIndep a b) (h : perp a b y = 0) :
    inner y b = 0 ∧ inner y a = 0 := by
  have := ind _ _ (show inner y b • a + (-inner y a) • b = 0 by
    rw [neg_smul, ← sub_eq_add_neg]; exact h)
  exact ⟨this.1, neg_eq_zero.mp this.2⟩

theorem perp_ne_zero (ind : IsIndep a b) (hy : InPlane a b y) (hy0 : y ≠ 0) :
    perp a b y ≠ 0 := fun h =>
  have hc := coeffs_zero_of_perp_eq_zero ind h
  hy0 (eq_zero_of_inPlane_of_orth hy hc.2 hc.1)

theorem eq_smul_perp (hy : InPlane a b y) (hy0 : y ≠ 0) (hv : InPlane a b v)
    (hyv : inner y v = 0) : ∃ γ : GaussRat, v = γ • perp a b y := by
  obtain ⟨s, t, rfl⟩ := hv
  rw [inner_add_right, inner_smul_right, inner_smul_right] at hyv
  by_cases hb : inner y b = 0
  · have ha : inner y a ≠ 0 := fun ha => hy0 (eq_zero_of_inPlane_of_orth hy ha hb)
    have hs : s = 0 := by
      rw [hb, mul_zero, add_zero] at hyv
      exact (mul_eq_zero.mp hyv).resolve_right ha
    refine ⟨-t / inner y a, ?_⟩
    funext i
    simp only [perp, hb, hs, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  · refine ⟨s / inner y b, ?_⟩
    funext i
    simp only [perp, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination (b i) * hyv

theorem exists_inPlane_orth (ind : IsIndep a b) (f : Fin n → GaussRat) :
    ∃ x, InPlane a b x ∧ x ≠ 0 ∧ inner f x = 0 := by
  by_cases hfa : inner f a = 0
  · exact ⟨a, inPlane_left, ind.left_ne_zero, hfa⟩
  exact ⟨perp a b f, perp_inPlane a b f,
    fun h => hfa (coeffs_zero_of_perp_eq_zero ind h).2, inner_perp a b f⟩

theorem parallel_of_orth (hy : InPlane a b y) (hy0 : y ≠ 0) (hw : InPlane a b w)
    (hyw : inner y w = 0) (hc : InPlane a b c) (hyc : inner y c = 0) (hc0 : c ≠ 0) :
    ∃ κ : GaussRat, w = κ • c := by
  obtain ⟨γ, hγ⟩ := eq_smul_perp hy hy0 hw hyw
  obtain ⟨γ', hγ'⟩ := eq_smul_perp hy hy0 hc hyc
  have hγ0 : γ' ≠ 0 := by rintro rfl; exact hc0 (by rw [hγ', zero_smul])
  exact ⟨γ / γ', by rw [hγ', smul_smul, div_mul_cancel₀ γ hγ0, hγ]⟩

theorem orth_plane_of_orth_pair (hx : InPlane a b x) (hx0 : x ≠ 0)
    (hd : ∀ w, InPlane a b w → inner x w = 0 → ∃ γ : GaussRat, w = γ • d)
    (hxq : inner x q = 0) (hdq : inner d q = 0) (hv : InPlane a b v) : inner v q = 0 := by
  have hr : inner x (v - (inner x v / inner x x) • x) = 0 := by
    rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ (inner_self_ne_zero hx0), sub_self]
  obtain ⟨β, hβ⟩ := hd _ (hv.sub (hx.smul _)) hr
  rw [(sub_eq_iff_eq_add').mp hβ, inner_add_left, inner_smul_left, inner_smul_left, hxq, hdq]
  ring

theorem eq_of_agree_on_orth_pair {A B : Mat n} (hx0 : x ≠ 0) (hd0 : d ≠ 0) (hxd : inner x d = 0)
    (hAx : A *ᵥ x = B *ᵥ x) (hAd : A *ᵥ d = B *ᵥ d)
    (hq : ∀ q, inner x q = 0 → inner d q = 0 → A *ᵥ q = B *ᵥ q) : A = B := by
  have hX := inner_self_ne_zero hx0
  have hD := inner_self_ne_zero hd0
  have hdx := inner_eq_zero_symm hxd
  refine mat_ext_mulVec fun y => ?_
  set α := inner x y / inner x x
  set β := inner d y / inner d d
  have h1 : inner x (y - α • x - β • d) = 0 := by
    simp only [α, β, inner_sub_right, inner_smul_right, hxd]
    field_simp
    ring
  have h2 : inner d (y - α • x - β • d) = 0 := by
    simp only [α, β, inner_sub_right, inner_smul_right, hdx]
    field_simp
    ring
  have hy : y = α • x + β • d + (y - α • x - β • d) := by abel
  rw [hy, mulVec_add, mulVec_add, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul,
    mulVec_smul, hAx, hAd, hq _ h1 h2]

end GaussRat
