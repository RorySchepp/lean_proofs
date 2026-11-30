import LeanProofs.Bounded.Lattice

/-!
# The even base lattice `E0`

`E0 = Λ0^ev + O·(1,1,1,1)/π` is an even self-dual `O2`-lattice in `GaussRat⁴`.  The points of the
peak reduction for four-wire relations are its images `g E0` under unitaries `g`.
-/

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix

/-- The vectors of `GaussRat⁴`. -/
abbrev V4 := Fin 4 → GaussRat

/-! ### Matrices acting on lattices -/

/-- The image of an `O2`-submodule under a matrix. -/
def actM (g : Mat 4) (L : Submodule O2 V4) : Submodule O2 V4 :=
  L.map ((Matrix.mulVecLin g).restrictScalars O2)

theorem mem_actM {g : Mat 4} {L : Submodule O2 V4} {x : V4} :
    x ∈ actM g L ↔ ∃ y ∈ L, g *ᵥ y = x := Iff.rfl

theorem mem_actM_of_inv {g g' : Mat 4} (h : g' * g = 1) (h' : g * g' = 1)
    {L : Submodule O2 V4} {x : V4} : x ∈ actM g L ↔ g' *ᵥ x ∈ L := by
  rw [mem_actM]
  constructor
  · rintro ⟨y, hy, rfl⟩; rwa [mulVec_mulVec, h, one_mulVec]
  · intro hx; exact ⟨_, hx, by rw [mulVec_mulVec, h', one_mulVec]⟩

theorem actM_mul (g h : Mat 4) (L : Submodule O2 V4) : actM (g * h) L = actM g (actM h L) := by
  ext x; simp only [mem_actM]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨h *ᵥ y, ⟨y, hy, rfl⟩, by rw [mulVec_mulVec]⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by rw [mulVec_mulVec]⟩

theorem actM_one (L : Submodule O2 V4) : actM 1 L = L := by
  ext x; simp [mem_actM]

theorem actM_mono {g : Mat 4} {L M : Submodule O2 V4} (h : L ≤ M) : actM g L ≤ actM g M :=
  Submodule.map_mono h

theorem actM_sup (g : Mat 4) (L M : Submodule O2 V4) : actM g (L ⊔ M) = actM g L ⊔ actM g M :=
  Submodule.map_sup _ _ _

theorem actM_inf {g g' : Mat 4} (h : g' * g = 1) (h' : g * g' = 1) (L M : Submodule O2 V4) :
    actM g (L ⊓ M) = actM g L ⊓ actM g M := by
  ext x; simp only [Submodule.mem_inf, mem_actM_of_inv h h']

/-! ### The base lattice -/

/-- The basis of `E0`: `(1,1,1,1)/π`, `e₁ - e₂`, `e₂ - e₃`, `π e₁`. -/
def eB : Mat 4 := !![⟨1/2, -1/2⟩, 1, 0, ⟨1, 1⟩;
                     ⟨1/2, -1/2⟩, -1, 1, 0;
                     ⟨1/2, -1/2⟩, 0, -1, 0;
                     ⟨1/2, -1/2⟩, 0, 0, 0]

/-- The inverse of `eB`. -/
def eBinv : Mat 4 := !![0, 0, 0, ⟨1, 1⟩;
                        0, -1, -1, 2;
                        0, 0, -1, 1;
                        ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨1/2, -1/2⟩, ⟨-3/2, 3/2⟩]

theorem eB_mul_eBinv : eB * eBinv = 1 := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem eBinv_mul_eB : eBinv * eB = 1 := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [eB, eBinv, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- The Gram matrix of `eB`. -/
def eG : Mat 4 := !![2, 0, 0, ⟨0, 1⟩;
                     0, 2, -1, ⟨1, 1⟩;
                     0, -1, 2, 0;
                     ⟨0, -1⟩, ⟨1, -1⟩, 0, 2]

/-- The inverse of the Gram matrix. -/
def eGinv : Mat 4 := !![2, ⟨2, 2⟩, ⟨1, 1⟩, ⟨0, -3⟩;
                        ⟨2, -2⟩, ⟨6, 0⟩, ⟨3, 0⟩, ⟨-4, -4⟩;
                        ⟨1, -1⟩, ⟨3, 0⟩, 2, ⟨-2, -2⟩;
                        ⟨0, 3⟩, ⟨-4, 4⟩, ⟨-2, 2⟩, ⟨6, 0⟩]

theorem eB_gram : eBᴴ * eB = eG := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [eB, eG, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply] <;> norm_num

theorem eBinv_gram : eBinv * eBinvᴴ = eGinv := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [eBinv, eGinv, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply] <;>
    norm_num

theorem eG_mul_eGinv : eG * eGinv = 1 := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [eG, eGinv, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem eGinv_mul_eG : eGinv * eG = 1 := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [eG, eGinv, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Integrality of a 4x4 matrix with explicit entries. -/
def IsIntMat4 (A : Mat 4) : Prop := ∀ i j, IsInt (A i j)

theorem isInt_of_den (a b : ℤ) : IsInt ⟨a, b⟩ :=
  ⟨by simpa using isIntQ_intCast a, by simpa using isIntQ_intCast b⟩

theorem eG_int : IsIntMat4 eG := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [eG, IsInt, IsIntQ]

theorem eGinv_int : IsIntMat4 eGinv := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [eGinv, IsInt, IsIntQ]

/-! ### The standard lattice and integral matrices -/

/-- The standard lattice `O2⁴`. -/
def Lstd : Submodule O2 V4 where
  carrier := {x | ∀ i, IsInt (x i)}
  add_mem' ha hb i := (ha i).add (hb i)
  zero_mem' _ := isInt_zero
  smul_mem' r x hx i := by
    show IsInt ((r : GaussRat) * x i)
    exact r.2.mul (hx i)

theorem mem_Lstd {x : V4} : x ∈ Lstd ↔ ∀ i, IsInt (x i) := Iff.rfl

theorem isInt_mulVec {A : Mat 4} (hA : IsIntMat4 A) {x : V4} (hx : x ∈ Lstd) :
    A *ᵥ x ∈ Lstd := fun i =>
  isInt_sum _ _ (fun j _ => (hA i j).mul (hx j))

theorem isInt_dot {x y : V4} (hx : x ∈ Lstd) (hy : y ∈ Lstd) : IsInt (star x ⬝ᵥ y) :=
  isInt_sum _ _ (fun j _ => (IsInt.star (hx j)).mul (hy j))

theorem actM_Lstd {A A' : Mat 4} (hA : IsIntMat4 A) (hA' : IsIntMat4 A') (h : A' * A = 1)
    (h' : A * A' = 1) : actM A Lstd = Lstd := by
  ext x
  rw [mem_actM_of_inv h h']
  constructor
  · intro hx
    have := isInt_mulVec hA hx
    rwa [mulVec_mulVec, h', one_mulVec] at this
  · exact isInt_mulVec hA'

theorem single_mem_Lstd (i : Fin 4) : (Pi.single i 1 : V4) ∈ Lstd := by
  intro j
  by_cases h : j = i
  · subst h; simpa using isInt_one
  · simpa [Pi.single_apply, h] using isInt_zero

theorem Lstd_eq_span : Lstd = Submodule.span O2 (Set.range fun i : Fin 4 => (Pi.single i 1 : V4)) := by
  apply le_antisymm
  · intro x hx
    have hx' : x = ∑ i, (⟨x i, hx i⟩ : O2) • (Pi.single i 1 : V4) := by
      funext j
      simp [coe_smul_O2, Finset.sum_apply, Pi.single_apply]
    rw [hx']
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact single_mem_Lstd i

theorem hdual_Lstd : hdual Lstd = Lstd := by
  ext x
  constructor
  · intro hx i
    have := hx _ (single_mem_Lstd i)
    rw [dotProduct_single, mul_one, Pi.star_apply] at this
    exact isInt_star_iff.1 this
  · intro hx w hw
    exact isInt_dot hx hw

/-- `hdual` of the image of a lattice under an invertible matrix. -/
theorem hdual_actM {g g' : Mat 4} (h : g' * g = 1) (h' : g * g' = 1) (L : Submodule O2 V4) :
    hdual (actM g L) = actM g'ᴴ (hdual L) := by
  have hc : gᴴ * g'ᴴ = 1 := by rw [← conjTranspose_mul, h, conjTranspose_one]
  have hc' : g'ᴴ * gᴴ = 1 := by rw [← conjTranspose_mul, h', conjTranspose_one]
  ext v
  rw [mem_actM_of_inv hc hc', mem_hdual, mem_hdual]
  constructor
  · intro hv w hw
    have := hv (g *ᵥ w) ⟨w, hw, rfl⟩
    rw [dotProduct_mulVec] at this
    rw [star_mulVec, conjTranspose_conjTranspose]; exact this
  · rintro hv _ ⟨w, hw, rfl⟩
    have := hv w hw
    show IsInt (star v ⬝ᵥ g *ᵥ w)
    rw [star_mulVec, conjTranspose_conjTranspose] at this
    rw [dotProduct_mulVec]; exact this

theorem hdual_actM_unitary {g : Mat 4} (hg : g ∈ unitaryGroup (Fin 4) GaussRat)
    (L : Submodule O2 V4) : hdual (actM g L) = actM g (hdual L) := by
  have h1 : star g * g = 1 := Matrix.mem_unitaryGroup_iff'.1 hg
  have h2 : g * star g = 1 := Matrix.mem_unitaryGroup_iff.1 hg
  rw [hdual_actM h1 h2]
  rw [show (star g)ᴴ = g from conjTranspose_conjTranspose g]

/-! ### Lattices -/

theorem isLat_Lstd : IsLat Lstd := by
  refine ⟨?_, ?_⟩
  · rw [Lstd_eq_span]; exact Submodule.fg_span (Set.finite_range _)
  · rw [eq_top_iff]
    intro x _
    have hx' : x = ∑ i, x i • (Pi.single i 1 : V4) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx']
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (single_mem_Lstd i)))

theorem IsLat.actM {g g' : Mat 4} (h' : g * g' = 1) {L : Submodule O2 V4}
    (hL : IsLat L) : IsLat (actM g L) := by
  refine ⟨hL.1.map _, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hx : g' *ᵥ x ∈ Submodule.span GaussRat (L : Set V4) := by rw [hL.2]; trivial
  have := Submodule.mem_map_of_mem (f := Matrix.mulVecLin g) hx
  rw [← Submodule.span_image] at this
  simp only [mulVecLin_apply, mulVec_mulVec, h', one_mulVec] at this
  exact this

/-! ### The base lattice `E0` -/

/-- The even base lattice. -/
def E0 : Submodule O2 V4 := actM eB Lstd

theorem mem_E0 {x : V4} : x ∈ E0 ↔ eBinv *ᵥ x ∈ Lstd :=
  mem_actM_of_inv eBinv_mul_eB eB_mul_eBinv

theorem isLat_E0 : IsLat E0 := isLat_Lstd.actM eB_mul_eBinv

theorem hdual_E0 : hdual E0 = E0 := by
  rw [E0, hdual_actM eBinv_mul_eB eB_mul_eBinv, hdual_Lstd]
  have h1 : eBinvᴴ = eB * eGinv := by
    rw [← eBinv_gram, ← mul_assoc, eB_mul_eBinv, one_mul]
  have hG : actM eGinv Lstd = Lstd := actM_Lstd eGinv_int eG_int eG_mul_eGinv eGinv_mul_eG
  rw [h1, actM_mul, hG]

/-! ### Even lattices -/

/-- A lattice is *even* if `⟨x, x⟩ ∈ 2 ℤ₍₂₎` for all its vectors. -/
def IsEvenL (L : Submodule O2 V4) : Prop := ∀ x ∈ L, IsIntQ ((star x ⬝ᵥ x).re / 2)

theorem re_dot_swap (x y : V4) : (star y ⬝ᵥ x).re = (star x ⬝ᵥ y).re := by
  have : star y ⬝ᵥ x = star (star x ⬝ᵥ y) := by rw [star_dot, star_star, dotProduct_comm]
  rw [this, re_star]

theorem even_add_eq (x y : V4) :
    (star (x + y) ⬝ᵥ (x + y)).re / 2 =
      (star x ⬝ᵥ x).re / 2 + (star y ⬝ᵥ y).re / 2 + (star x ⬝ᵥ y).re := by
  rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [re_add]
  rw [re_dot_swap x y]
  ring

theorem even_smul_eq (r : GaussRat) (x : V4) :
    (star (r • x) ⬝ᵥ (r • x)).re / 2 = r.norm * ((star x ⬝ᵥ x).re / 2) := by
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    show star r * r = (r.norm : GaussRat) by rw [mul_comm, mul_star_eq]]
  simp only [re_mul, re_ratCast, im_ratCast, zero_mul, sub_zero]
  ring

theorem isEvenL_span {ι : Type*} (b : ι → V4) (hint : Submodule.span O2 (Set.range b) ≤
    hdual (Submodule.span O2 (Set.range b)))
    (hb : ∀ i, IsIntQ ((star (b i) ⬝ᵥ b i).re / 2)) :
    IsEvenL (Submodule.span O2 (Set.range b)) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨i, rfl⟩ := h; exact hb i
  | zero => simpa using isIntQ_zero
  | add x y hx hy px py =>
    rw [even_add_eq]
    exact (px.add py).add (hint hx y hy).1
  | smul r x hx px =>
    rw [coe_smul_O2, even_smul_eq]
    exact (isIntQ_norm r.2).mul px

theorem IsEvenL.sup {L M : Submodule O2 V4} (hL : IsEvenL L) (hM : IsEvenL M)
    (h : ∀ x ∈ L, ∀ y ∈ M, IsIntQ (star x ⬝ᵥ y).re) : IsEvenL (L ⊔ M) := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hz
  rw [even_add_eq]
  exact ((hL x hx).add (hM y hy)).add (h x hx y hy)

theorem IsEvenL.actM_unitary {g : Mat 4} (hg : g ∈ unitaryGroup (Fin 4) GaussRat)
    {L : Submodule O2 V4} (hL : IsEvenL L) : IsEvenL (actM g L) := by
  rintro _ ⟨x, hx, rfl⟩
  have h1 : star g * g = 1 := Matrix.mem_unitaryGroup_iff'.1 hg
  show IsIntQ ((star (g *ᵥ x) ⬝ᵥ g *ᵥ x).re / 2)
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, show gᴴ * g = 1 from h1, vecMul_one]
  exact hL x hx

theorem eB_dot (x y : V4) : star (eB *ᵥ x) ⬝ᵥ (eB *ᵥ y) = star x ⬝ᵥ (eG *ᵥ y) := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, eB_gram, ← dotProduct_mulVec]

theorem E0_eq_span : E0 = Submodule.span O2 (Set.range fun i : Fin 4 => eB *ᵥ Pi.single i 1) := by
  rw [E0, actM, Lstd_eq_span, Submodule.map_span, ← Set.range_comp]
  rfl

theorem isEvenL_E0 : IsEvenL E0 := by
  rw [E0_eq_span]
  apply isEvenL_span
  · rw [← E0_eq_span, hdual_E0]
  · intro i
    rw [eB_dot]
    fin_cases i <;> simp [eG, mulVec, dotProduct, Fin.sum_univ_four, Pi.single_apply, IsIntQ]

end TwoLevel.Bounded
