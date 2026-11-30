import LeanProofs.Bounded.Level
import Mathlib.Algebra.Module.Lattice.Basic
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# The ring of 2-integral Gaussian rationals

`O2` is the subring of `GaussRat` of elements with odd denominators.  It is a discrete
valuation ring with uniformizer `π = 1 + i`, and `GaussRat` is its fraction field; these are
the facts needed to apply Mathlib's theory of lattices (`Submodule.IsLattice`) and dual lattices
(`LinearMap.BilinForm.dualSubmodule`).
-/

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire

/-- The ring of 2-integral Gaussian rationals. -/
def O2 : Subring GaussRat where
  carrier := {z | IsInt z}
  mul_mem' := IsInt.mul
  one_mem' := isInt_one
  add_mem' := IsInt.add
  zero_mem' := isInt_zero
  neg_mem' := IsInt.neg

@[simp] theorem mem_O2 {z : GaussRat} : z ∈ O2 ↔ IsInt z := Iff.rfl

theorem exists_isIntQ_two_pow_mul (q : ℚ) : ∃ k : ℕ, IsIntQ ((2 : ℚ) ^ k * q) := by
  obtain ⟨s, o, ho, hd⟩ := Nat.exists_eq_two_pow_mul_odd q.den_nz
  refine ⟨s, ?_⟩
  have ho0 : (o : ℚ) ≠ 0 := by exact_mod_cast ho.pos.ne'
  have h : (2 : ℚ) ^ s * q = Rat.divInt q.num (o : ℤ) := by
    rw [Rat.divInt_eq_div]
    conv_lhs => rw [← Rat.num_div_den q, hd]
    push_cast
    field_simp
  rw [h, IsIntQ]
  have := Rat.den_dvd q.num o
  exact ho.of_dvd_nat (by exact_mod_cast this)

theorem IsIntQ.two_pow_mul {q : ℚ} (h : IsIntQ q) (k : ℕ) : IsIntQ ((2 : ℚ) ^ k * q) :=
  (show IsIntQ ((2 : ℚ) ^ k) by exact_mod_cast isIntQ_intCast (2 ^ k)).mul h

theorem two_pow_mul_eq (z : GaussRat) :
    ∀ n : ℕ, (2 : GaussRat) ^ n * z = ⟨(2 : ℚ) ^ n * z.re, (2 : ℚ) ^ n * z.im⟩
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, mul_comm _ (2 : GaussRat), mul_assoc, two_pow_mul_eq z n]
    ext <;> simp [pow_succ] <;> ring

theorem exists_isInt_two_pow_mul (z : GaussRat) : ∃ k : ℕ, IsInt ((2 : GaussRat) ^ k * z) := by
  obtain ⟨a, ha⟩ := exists_isIntQ_two_pow_mul z.re
  obtain ⟨b, hb⟩ := exists_isIntQ_two_pow_mul z.im
  refine ⟨a + b, ?_⟩
  rw [two_pow_mul_eq]
  constructor
  · show IsIntQ (2 ^ (a + b) * z.re)
    convert ha.two_pow_mul b using 1
  · show IsIntQ (2 ^ (a + b) * z.im)
    convert hb.two_pow_mul a using 1
    ring

theorem piG_sq : piG ^ 2 = 2 * I := by
  ext <;> norm_num [piG, I, sq]

theorem exists_isInt_piG_pow_mul (z : GaussRat) : ∃ k : ℕ, IsInt (piG ^ k * z) := by
  obtain ⟨k, hk⟩ := exists_isInt_two_pow_mul z
  refine ⟨2 * k, ?_⟩
  have : piG ^ (2 * k) * z = I ^ k * ((2 : GaussRat) ^ k * z) := by
    rw [pow_mul, piG_sq, mul_pow]; ring
  rw [this]
  exact (isInt_pow I isInt_I k).mul hk
where
  isInt_pow (w : GaussRat) (hw : IsInt w) : ∀ k : ℕ, IsInt (w ^ k)
    | 0 => by simpa using isInt_one
    | k + 1 => by rw [pow_succ]; exact (isInt_pow w hw k).mul hw

theorem isIntQ_norm {z : GaussRat} (hz : IsInt z) : IsIntQ z.norm := by
  rw [norm_apply]; simp only [sq]; exact (hz.1.mul hz.1).add (hz.2.mul hz.2)

theorem red_piG : red piG = 0 := by
  simp [red, piG, redQ]; rfl

theorem red_eq_one_of_ne {z : GaussRat} (h : red z ≠ 0) : red z = 1 := by
  revert h
  generalize red z = a
  revert a
  decide

theorem norm_pow_piG_mul (k : ℕ) (z : GaussRat) : (piG ^ k * z).norm = 2 ^ k * z.norm := by
  rw [GaussRat.norm_mul]
  congr 1
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, GaussRat.norm_mul, ih, norm_piG, pow_succ]

/-- An element whose norm is 2-integral is 2-integral. -/
theorem isInt_of_norm {z : GaussRat} (h : IsIntQ z.norm) : IsInt z := by
  classical
  have hex := exists_isInt_piG_pow_mul z
  obtain ⟨k, hk, hmin⟩ : ∃ k, IsInt (piG ^ k * z) ∧ ∀ j < k, ¬ IsInt (piG ^ j * z) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  cases k with
  | zero => simpa using hk
  | succ j =>
    exfalso
    have hred : red (piG ^ (j + 1) * z) = 1 := by
      apply red_eq_one_of_ne
      intro h0
      apply hmin j (Nat.lt_succ_self j)
      have := (isInt_mul_piInv_iff hk).2 h0
      convert this using 1
      rw [pow_succ]
      calc piG ^ j * z = piG ^ j * z * (piG * piInv) := by rw [piG_mul_piInv, mul_one]
        _ = _ := by ring
    have h1 := redQ_norm hk
    rw [hred, norm_pow_piG_mul, redQ_mul (by exact_mod_cast isIntQ_intCast (2 ^ (j + 1))) h,
      redQ_two_pow_succ, zero_mul] at h1
    exact zero_ne_one h1

theorem redQ_zero : redQ 0 = 0 := rfl

theorem IsIntQ.inv_of_redQ {q : ℚ} (hq : IsIntQ q) (h : redQ q = 1) : IsIntQ q⁻¹ := by
  have hq0 : q ≠ 0 := by rintro rfl; exact zero_ne_one (redQ_zero.symm.trans h)
  rw [IsIntQ, Rat.den_inv_of_ne_zero hq0]
  have : Odd q.num := by
    rw [← Int.not_even_iff_odd, even_iff_two_dvd]
    intro h2
    have h0 : (q.num : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd q.num 2).2 (by exact_mod_cast h2)
    rw [redQ, h0] at h; exact zero_ne_one h
  exact Int.natAbs_odd.2 this

theorem red_zero : red 0 = 0 := rfl

theorem red_one : red 1 = 1 := rfl

theorem ne_zero_of_red {z : GaussRat} (h : red z = 1) : z ≠ 0 := by
  rintro rfl; exact zero_ne_one (red_zero.symm.trans h)

theorem norm_inv (z : GaussRat) : z⁻¹.norm = z.norm⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have := GaussRat.norm_mul z z⁻¹
    rw [mul_inv_cancel₀ hz, norm_one] at this
    exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact this.symm)

theorem isInt_inv_of_red {z : GaussRat} (hz : IsInt z) (h : red z = 1) : IsInt z⁻¹ := by
  apply isInt_of_norm
  rw [norm_inv]
  exact IsIntQ.inv_of_redQ (isIntQ_norm hz) (by rw [redQ_norm hz, h])

theorem piG_ne_zero : piG ≠ 0 := by
  intro h; have := congrArg GaussRat.re h; simp [piG] at this

theorem piG_inv : piG⁻¹ = piInv := (eq_inv_of_mul_eq_one_right piG_mul_piInv).symm

theorem not_isInt_piInv : ¬ IsInt piInv := by
  rintro ⟨h, -⟩
  simp only [piInv, IsIntQ] at h
  rw [show (1 / 2 : ℚ) = ((2 : ℕ) : ℚ)⁻¹ by norm_num, Rat.inv_natCast_den] at h
  revert h; decide

/-- Every nonzero 2-integral element is a power of `π` times a unit. -/
theorem exists_pow_mul_unit {z : GaussRat} (hz : IsInt z) (h0 : z ≠ 0) :
    ∃ (n : ℕ) (u : GaussRat), IsInt u ∧ IsInt u⁻¹ ∧ z = piG ^ n * u := by
  classical
  have hex := exists_isInt_piG_pow_mul z⁻¹
  obtain ⟨m, hm, hmin⟩ : ∃ m, IsInt (piG ^ m * z⁻¹) ∧ ∀ j < m, ¬ IsInt (piG ^ j * z⁻¹) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  set w := piG ^ m * z⁻¹ with hw
  have hred : red w = 1 := by
    apply red_eq_one_of_ne
    intro h0
    cases m with
    | zero =>
      have hzw : z * w = 1 := by rw [hw, pow_zero, one_mul, mul_inv_cancel₀ h0']
      have := red_mul hz hm
      rw [hzw, red_one, h0, mul_zero] at this
      exact zero_ne_one this.symm
    | succ j =>
      apply hmin j (Nat.lt_succ_self j)
      have := (isInt_mul_piInv_iff hm).2 h0
      convert this using 1
      rw [hw, pow_succ]
      calc piG ^ j * z⁻¹ = piG ^ j * z⁻¹ * (piG * piInv) := by rw [piG_mul_piInv, mul_one]
        _ = _ := by ring
  refine ⟨m, w⁻¹, isInt_inv_of_red hm hred, by rw [_root_.inv_inv]; exact hm, ?_⟩
  rw [hw, mul_inv, _root_.inv_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ piG_ne_zero), one_mul]
where
  h0' : z ≠ 0 := h0

theorem isUnit_O2_iff {x : O2} : IsUnit x ↔ (x : GaussRat) ≠ 0 ∧ IsInt (x : GaussRat)⁻¹ := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : ((u : O2) : GaussRat) * ((u⁻¹ : O2ˣ) : O2) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv]; rfl
    have hne : ((u : O2) : GaussRat) ≠ 0 := left_ne_zero_of_mul_eq_one h
    refine ⟨hne, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right h]
    exact ((u⁻¹ : O2ˣ) : O2).2
  · rintro ⟨hne, hinv⟩
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩

/-- The uniformizer `π` as an element of `O2`. -/
def piO : O2 := ⟨piG, isInt_piG⟩

theorem irreducible_piO : Irreducible piO := by
  refine ⟨?_, ?_⟩
  · rw [isUnit_O2_iff]
    rintro ⟨-, h⟩
    rw [show ((piO : O2) : GaussRat) = piG from rfl, piG_inv] at h
    exact not_isInt_piInv h
  · intro a b hab
    have hab' : piG = (a : GaussRat) * b := congrArg Subtype.val hab
    have hr := red_mul a.2 b.2
    rw [← hab', red_piG] at hr
    rcases mul_eq_zero.1 hr.symm with ha | hb
    · right
      have ha' := (isInt_mul_piInv_iff a.2).2 ha
      have hb0 : (b : GaussRat) ≠ 0 := by
        rintro h; rw [h, mul_zero] at hab'; exact piG_ne_zero hab'
      refine isUnit_O2_iff.2 ⟨hb0, ?_⟩
      have : (b : GaussRat)⁻¹ = (a : GaussRat) * piInv := by
        calc (b : GaussRat)⁻¹ = (piG * piInv) * (b : GaussRat)⁻¹ := by
              rw [piG_mul_piInv, one_mul]
          _ = (a : GaussRat) * piInv * ((b : GaussRat) * (b : GaussRat)⁻¹) := by
              rw [hab']; ring
          _ = _ := by rw [mul_inv_cancel₀ hb0, mul_one]
      rw [this]; exact ha'
    · left
      have hb' := (isInt_mul_piInv_iff b.2).2 hb
      have ha0 : (a : GaussRat) ≠ 0 := by
        rintro h; rw [h, zero_mul] at hab'; exact piG_ne_zero hab'
      refine isUnit_O2_iff.2 ⟨ha0, ?_⟩
      have : (a : GaussRat)⁻¹ = (b : GaussRat) * piInv := by
        calc (a : GaussRat)⁻¹ = (piG * piInv) * (a : GaussRat)⁻¹ := by
              rw [piG_mul_piInv, one_mul]
          _ = (b : GaussRat) * piInv * ((a : GaussRat) * (a : GaussRat)⁻¹) := by
              rw [hab']; ring
          _ = _ := by rw [mul_inv_cancel₀ ha0, mul_one]
      rw [this]; exact hb'

instance : IsDiscreteValuationRing O2 := by
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨piO, irreducible_piO, fun {x} hx => ?_⟩
  have hx0 : (x : GaussRat) ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨n, u, hu, hu', hxu⟩ := exists_pow_mul_unit x.2 hx0
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hxu; exact hx0 hxu
  refine ⟨n, ⟨⟨u, hu⟩, ⟨u⁻¹, hu'⟩, Subtype.ext (mul_inv_cancel₀ hu0),
    Subtype.ext (inv_mul_cancel₀ hu0)⟩, Subtype.ext ?_⟩
  simp only [Subring.coe_mul, SubmonoidClass.coe_pow]
  rw [hxu]; rfl

instance : IsFractionRing O2 GaussRat := by
  apply IsFractionRing.of_field
  intro z
  obtain ⟨k, hk⟩ := exists_isInt_piG_pow_mul z
  refine ⟨⟨_, hk⟩, ⟨_, isInt_pow_piG k⟩, ?_⟩
  show z = piG ^ k * z / piG ^ k
  field_simp [pow_ne_zero k piG_ne_zero]


/-! ### Lattices and hermitian duals -/

section Duality

variable {n : ℕ}

theorem mem_one_O2 {z : GaussRat} : z ∈ (1 : Submodule O2 GaussRat) ↔ IsInt z := by
  rw [Submodule.mem_one]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨z, h⟩, rfl⟩⟩

theorem coe_smul_O2 (r : O2) (v : Fin n → GaussRat) : r • v = (r : GaussRat) • v := rfl

theorem star_dot (v w : Fin n → GaussRat) : star (v ⬝ᵥ w) = star v ⬝ᵥ star w := by
  simp only [dotProduct, star_sum, Pi.star_apply, star_mul']

/-- The hermitian dual of an `O2`-submodule: the vectors whose inner product with every vector
of `L` is 2-integral. -/
def hdual (L : Submodule O2 (Fin n → GaussRat)) : Submodule O2 (Fin n → GaussRat) where
  carrier := {v | ∀ w ∈ L, IsInt (star v ⬝ᵥ w)}
  add_mem' {a b} ha hb w hw := by rw [star_add, add_dotProduct]; exact (ha w hw).add (hb w hw)
  zero_mem' w _ := by simpa using isInt_zero
  smul_mem' r a ha w hw := by
    rw [coe_smul_O2, star_smul, smul_dotProduct, smul_eq_mul]
    exact (IsInt.star r.2).mul (ha w hw)

theorem mem_hdual {L : Submodule O2 (Fin n → GaussRat)} {v : Fin n → GaussRat} :
    v ∈ hdual L ↔ ∀ w ∈ L, IsInt (star v ⬝ᵥ w) := Iff.rfl

theorem hdual_anti {L M : Submodule O2 (Fin n → GaussRat)} (h : L ≤ M) : hdual M ≤ hdual L :=
  fun _ hv w hw => hv w (h hw)

theorem hdual_sup (L M : Submodule O2 (Fin n → GaussRat)) :
    hdual (L ⊔ M) = hdual L ⊓ hdual M := by
  apply le_antisymm
  · exact le_inf (hdual_anti le_sup_left) (hdual_anti le_sup_right)
  · rintro v ⟨hL, hM⟩ w hw
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hw
    rw [dotProduct_add]; exact (hL x hx).add (hM y hy)

/-- The symmetric bilinear form `x ⬝ᵥ y`. -/
noncomputable def dotB : LinearMap.BilinForm GaussRat (Fin n → GaussRat) :=
  Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) GaussRat)

theorem dotB_apply (v w : Fin n → GaussRat) : dotB v w = v ⬝ᵥ w := by
  simp [dotB, Matrix.toBilin'_apply']

theorem dotB_nondegenerate : (dotB : LinearMap.BilinForm GaussRat (Fin n → GaussRat)).Nondegenerate := by
  rw [dotB, Matrix.nondegenerate_toBilin'_iff]
  exact Matrix.nondegenerate_of_det_ne_zero (by simp)

theorem dotB_isSymm : (dotB : LinearMap.BilinForm GaussRat (Fin n → GaussRat)).IsSymm := by
  refine ⟨fun v w => ?_⟩
  simp only [dotB_apply]
  exact dotProduct_comm v w

theorem mem_hdual_iff_star {L : Submodule O2 (Fin n → GaussRat)} {v : Fin n → GaussRat} :
    v ∈ hdual L ↔ star v ∈ dotB.dualSubmodule L := by
  simp only [mem_hdual, LinearMap.BilinForm.mem_dualSubmodule, dotB_apply, mem_one_O2]

theorem mem_hdual_hdual {L : Submodule O2 (Fin n → GaussRat)} {w : Fin n → GaussRat} :
    w ∈ hdual (hdual L) ↔ w ∈ dotB.dualSubmodule (dotB.dualSubmodule L) := by
  simp only [mem_hdual, LinearMap.BilinForm.mem_dualSubmodule, dotB_apply, mem_one_O2]
  constructor
  · intro h u hu
    have hu' : star u ∈ hdual L := fun y hy => by rw [star_star]; exact hu y hy
    have := h _ hu'
    rw [← star_dot, isInt_star_iff] at this
    exact this
  · intro h v hv
    have := h (star v) (fun y hy => hv y hy)
    rw [← isInt_star_iff, star_dot, star_star]
    exact this

/-- A *lattice*: a finitely generated `O2`-submodule spanning the whole space. -/
def IsLat (L : Submodule O2 (Fin n → GaussRat)) : Prop :=
  L.FG ∧ Submodule.span GaussRat (L : Set (Fin n → GaussRat)) = ⊤

theorem exists_basis_of_isLat {L : Submodule O2 (Fin n → GaussRat)} (hL : IsLat L) :
    ∃ (m : ℕ) (b : Module.Basis (Fin m) GaussRat (Fin n → GaussRat)),
      L = Submodule.span O2 (Set.range b) := by
  have : Submodule.IsLattice GaussRat L := Submodule.IsLattice.of_fg GaussRat hL.1
  obtain ⟨bL, hli⟩ := Submodule.IsLattice.exists_basis_linearIndependent GaussRat L
  have hspan : Submodule.span O2 (Set.range fun i => (bL i : Fin n → GaussRat)) = L := by
    rw [show (Set.range fun i => (bL i : Fin n → GaussRat)) = L.subtype '' Set.range bL by
      rw [← Set.range_comp]; rfl, Submodule.span_image, bL.span_eq, Submodule.map_subtype_top]
  have htop : ⊤ ≤ Submodule.span GaussRat (Set.range fun i => (bL i : Fin n → GaussRat)) := by
    rw [← hL.2]
    apply Submodule.span_le.2
    intro x hx
    rw [← hspan] at hx
    exact Submodule.span_subset_span O2 GaussRat _ hx
  exact ⟨_, Module.Basis.mk hli htop, by rw [Module.Basis.coe_mk, hspan]⟩

theorem hdual_hdual {L : Submodule O2 (Fin n → GaussRat)} (hL : IsLat L) :
    hdual (hdual L) = L := by
  obtain ⟨m, b, rfl⟩ := exists_basis_of_isLat hL
  ext w
  rw [mem_hdual_hdual,
    LinearMap.BilinForm.dualSubmodule_dualSubmodule_of_basis _ dotB_nondegenerate dotB_isSymm b]

theorem IsLat.sup {L M : Submodule O2 (Fin n → GaussRat)} (hL : IsLat L) (hM : IsLat M) :
    IsLat (L ⊔ M) := by
  refine ⟨hL.1.sup hM.1, eq_top_iff.2 ?_⟩
  rw [← hL.2]
  exact Submodule.span_mono (fun x hx => Submodule.mem_sup_left hx)

/-- The dual of an intersection of lattices with lattice duals is the sum of the duals. -/
theorem hdual_inf {L M : Submodule O2 (Fin n → GaussRat)} (hL : IsLat L) (hM : IsLat M)
    (hL' : IsLat (hdual L)) (hM' : IsLat (hdual M)) :
    hdual (L ⊓ M) = hdual L ⊔ hdual M := by
  have h := hdual_sup (hdual L) (hdual M)
  rw [hdual_hdual hL, hdual_hdual hM] at h
  rw [← h, hdual_hdual (hL'.sup hM')]

end Duality

end TwoLevel.Bounded
