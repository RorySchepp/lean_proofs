import LeanProofs.GaussRat.Level

/-!
# Quasi-reflections and the Householder-type gate

* `quasiRefl d μ = 1 + (μ - 1)/⟨d,d⟩ · d d*`: the quasi-reflection along `d` with
  eigenvalue `μ`; its algebra (products, inverse, unitarity, support).
* `gate x y`: for `⟨x,x⟩ = ⟨y,y⟩`, `x ≠ y`, a quasi-reflection along `y - x` sending `x` to
  `y` and supported on the coordinates where `x` and `y` differ (`gate_mulVec`,
  `gate_supportedOn`).
-/

namespace GaussRat

open Matrix

variable {n : ℕ}

def quasiRefl (d : Fin n → GaussRat) (μ : GaussRat) : Mat n :=
  1 + ((μ - 1) / inner d d) • vecMulVec d (star d)

def gateZ (x y : Fin n → GaussRat) : GaussRat := inner x x - inner y x

def gateMu (x y : Fin n → GaussRat) : GaussRat := -star (gateZ x y) / gateZ x y

def gate (x y : Fin n → GaussRat) : Mat n :=
  quasiRefl (y - x) (gateMu x y)

def diffSet (x y : Fin n → GaussRat) : Finset (Fin n) := Finset.univ.filter (fun k => x k ≠ y k)

theorem vecMulVec_star_mulVec (d v : Fin n → GaussRat) :
    vecMulVec d (star d) *ᵥ v = inner d v • d := by
  funext a
  simp only [mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
    inner, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem vecMulVec_star_mul_self (d : Fin n → GaussRat) :
    vecMulVec d (star d) * vecMulVec d (star d) = inner d d • vecMulVec d (star d) := by
  ext a b : 1
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, smul_eq_mul, inner,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem quasiRefl_mulVec (d : Fin n → GaussRat) (μ : GaussRat) (v : Fin n → GaussRat) :
    quasiRefl d μ *ᵥ v = v + ((μ - 1) / inner d d * inner d v) • d := by
  rw [quasiRefl, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_star_mulVec, smul_smul]

theorem quasiRefl_mul (d : Fin n → GaussRat) (μ ν : GaussRat) :
    quasiRefl d μ * quasiRefl d ν = quasiRefl d (μ * ν) := by
  have hs : (μ - 1) / inner d d + (ν - 1) / inner d d +
      (μ - 1) / inner d d * ((ν - 1) / inner d d) * inner d d = (μ * ν - 1) / inner d d := by
    by_cases hD : inner d d = 0
    · simp [hD]
    · field_simp; ring
  simp only [quasiRefl, add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm,
    vecMulVec_star_mul_self, smul_smul]
  rw [← hs, add_smul, add_smul]
  abel

theorem quasiRefl_one (d : Fin n → GaussRat) : quasiRefl d 1 = 1 := by
  simp [quasiRefl]

theorem quasiRefl_conjTranspose (d : Fin n → GaussRat) (μ : GaussRat) :
    (quasiRefl d μ)ᴴ = quasiRefl d (star μ) := by
  have hD : star (inner d d) = inner d d := star_inner_self d
  ext a b : 1
  simp only [quasiRefl, conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, smul_eq_mul, star_add, star_mul, star_div₀, star_sub, star_one, star_star,
    Matrix.one_apply]
  rw [hD]
  by_cases hab : a = b
  · subst hab; simp only [ite_true, star_one]; ring
  · simp only [hab, Ne.symm hab, ite_false, star_zero]; ring

theorem quasiRefl_mem_unitaryGroup (d : Fin n → GaussRat) {μ : GaussRat}
    (hμ : star μ * μ = 1) : quasiRefl d μ ∈ unitaryGroup (Fin n) GaussRat := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, quasiRefl_conjTranspose, quasiRefl_mul, hμ,
    quasiRefl_one]

theorem quasiRefl_supportedOn (d : Fin n → GaussRat) (μ : GaussRat) :
    SupportedOn (quasiRefl d μ) (supp d) := by
  intro a b hab
  simp only [quasiRefl, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    smul_eq_mul]
  rcases hab with ha | hb
  · rw [not_mem_supp] at ha; simp [ha]
  · rw [not_mem_supp] at hb; simp [hb]

theorem quasiRefl_apply (d : Fin n → GaussRat) (μ : GaussRat) (i j : Fin n) :
    quasiRefl d μ i j = (1 : Mat n) i j + (μ - 1) / inner d d * (d i * star (d j)) := by
  simp [quasiRefl, Matrix.vecMulVec_apply]

theorem quasiRefl_scales {a : Fin n → GaussRat} (ha : a ≠ 0) (μ : GaussRat) :
    quasiRefl a μ *ᵥ a = μ • a := by
  rw [quasiRefl_mulVec, div_mul_cancel₀ _ (inner_self_ne_zero ha), sub_smul, one_smul,
    add_sub_cancel]

theorem quasiRefl_fixes {a v : Fin n → GaussRat} (μ : GaussRat) (h : inner a v = 0) :
    quasiRefl a μ *ᵥ v = v := by
  rw [quasiRefl_mulVec, h, mul_zero, zero_smul, add_zero]

theorem quasiRefl_smul_dir {a : Fin n → GaussRat} (ha : a ≠ 0) {k : GaussRat} (hk : k ≠ 0)
    (μ : GaussRat) : quasiRefl (k • a) μ = quasiRefl a μ := by
  have hD := inner_self_ne_zero ha
  have hk' : star k ≠ 0 := by rwa [Ne, star_eq_zero]
  ext i j : 1
  rw [quasiRefl_apply, quasiRefl_apply, inner_smul_self]
  simp only [Pi.smul_apply, smul_eq_mul, star_mul]
  field_simp

theorem gate_fixes {x y v : Fin n → GaussRat} (hv : inner (y - x) v = 0) : gate x y *ᵥ v = v :=
  quasiRefl_fixes _ hv

theorem supp_sub_eq_diffSet (x y : Fin n → GaussRat) : supp (y - x) = diffSet x y := by
  ext k
  simp [supp, diffSet, sub_eq_zero, eq_comm]

section TheoremA

variable {x y : Fin n → GaussRat}

theorem inner_diff_self (hxy : inner x x = inner y y) :
    inner (y - x) (y - x) = gateZ x y + star (gateZ x y) := by
  simp only [gateZ, inner_sub_left, inner_sub_right, star_sub, star_inner]
  rw [← hxy]; ring

theorem inner_diff_self_ne_zero (hne : x ≠ y) : inner (y - x) (y - x) ≠ 0 := by
  rw [Ne, inner_self_eq_zero, sub_eq_zero]
  exact fun h => hne h.symm

theorem gateZ_add_star_ne_zero (hne : x ≠ y) (hxy : inner x x = inner y y) :
    gateZ x y + star (gateZ x y) ≠ 0 := by
  rw [← inner_diff_self hxy]
  exact inner_diff_self_ne_zero hne

theorem gateZ_ne_zero (hne : x ≠ y) (hxy : inner x x = inner y y) : gateZ x y ≠ 0 := by
  intro h
  apply gateZ_add_star_ne_zero hne hxy
  simp [h]

theorem star_gateMu_mul_self (hne : x ≠ y) (hxy : inner x x = inner y y) :
    star (gateMu x y) * gateMu x y = 1 := by
  have hz := gateZ_ne_zero hne hxy
  have hz' : star (gateZ x y) ≠ 0 := by rwa [Ne, star_eq_zero]
  simp only [gateMu, star_div₀, star_neg, star_star]
  field_simp

theorem gate_mem_unitaryGroup (hne : x ≠ y) (hxy : inner x x = inner y y) :
    gate x y ∈ unitaryGroup (Fin n) GaussRat :=
  quasiRefl_mem_unitaryGroup _ (star_gateMu_mul_self hne hxy)

theorem gate_mulVec (hne : x ≠ y) (hxy : inner x x = inner y y) : gate x y *ᵥ x = y := by
  have hz := gateZ_ne_zero hne hxy
  have hD := gateZ_add_star_ne_zero hne hxy
  have hdx : inner (y - x) x = -gateZ x y := by
    simp only [gateZ, inner_sub_left]; ring
  have hs : (gateMu x y - 1) / inner (y - x) (y - x) * inner (y - x) x = 1 := by
    rw [hdx, inner_diff_self hxy, gateMu]
    field_simp
    ring
  rw [gate, quasiRefl_mulVec, hs, one_smul, add_sub_cancel]

theorem gate_supportedOn (x y : Fin n → GaussRat) : SupportedOn (gate x y) (diffSet x y) := by
  rw [← supp_sub_eq_diffSet]
  exact quasiRefl_supportedOn _ _

theorem gate_isLevel (x y : Fin n → GaussRat) : IsLevel (diffSet x y).card (gate x y) :=
  (gate_supportedOn x y).isLevel

end TheoremA

end GaussRat
