import LeanProofs.Generation.Gate
import LeanProofs.Words.Basic

/-!
# Quasi-reflections and their relations

`QRData a ℓ`: `a ≠ 0`, `|ℓ| = 1`, `ℓ ≠ 1`; `IsQuasiReflection G` when `G = quasiRefl a ℓ` for
such data.  `Table1` lists the length-2 relations: merging along a line (`mul`),
cancellation (`inv`), and `exchange` of two pairs with equal products whose first pair has
independent directions.  `TEquiv` is the congruence they generate.
-/

namespace GaussRat

open Matrix

variable {n : ℕ}

structure QRData (a : Fin n → GaussRat) (ℓ : GaussRat) : Prop where
  ne_zero : a ≠ 0
  unit : star ℓ * ℓ = 1
  ne_one : ℓ ≠ 1

def IsQuasiReflection (G : Mat n) : Prop := ∃ a ℓ, QRData a ℓ ∧ G = quasiRefl a ℓ

namespace QRData

variable {a : Fin n → GaussRat} {ℓ μ : GaussRat}

theorem inner_ne_zero (h : QRData a ℓ) : inner a a ≠ 0 := inner_self_ne_zero h.ne_zero

theorem mem_unitaryGroup (h : QRData a ℓ) : quasiRefl a ℓ ∈ unitaryGroup (Fin n) GaussRat :=
  quasiRefl_mem_unitaryGroup a h.unit

theorem conj (h : QRData a ℓ) : QRData a (star ℓ) where
  ne_zero := h.ne_zero
  unit := by rw [star_star, mul_comm]; exact h.unit
  ne_one := fun h' => h.ne_one (by rw [← star_star ℓ, h', star_one])

theorem mul (hℓ : QRData a ℓ) (hμ : QRData a μ) (h : ℓ * μ ≠ 1) : QRData a (ℓ * μ) where
  ne_zero := hℓ.ne_zero
  unit := by
    rw [star_mul, show star μ * star ℓ * (ℓ * μ) = (star ℓ * ℓ) * (star μ * μ) by ring, hℓ.unit,
      hμ.unit, one_mul]
  ne_one := h

theorem mul_conj (h : QRData a ℓ) : quasiRefl a ℓ * quasiRefl a (star ℓ) = 1 := by
  rw [quasiRefl_mul, mul_comm, h.unit, quasiRefl_one]

theorem conj_mul (h : QRData a ℓ) : quasiRefl a (star ℓ) * quasiRefl a ℓ = 1 := by
  rw [quasiRefl_mul, h.unit, quasiRefl_one]

theorem displacement (_ : QRData a ℓ) (y : Fin n → GaussRat) :
    quasiRefl a ℓ *ᵥ y - y = ((ℓ - 1) / inner a a * inner a y) • a := by
  rw [quasiRefl_mulVec, add_sub_cancel_left]

theorem orth_of_coeff_zero (h : QRData a ℓ) {v : Fin n → GaussRat}
    (hv : (ℓ - 1) / inner a a * inner a v = 0) : inner a v = 0 :=
  (mul_eq_zero.mp hv).resolve_left (div_ne_zero (sub_ne_zero.mpr h.ne_one) h.inner_ne_zero)

theorem smul (h : QRData a ℓ) {k : GaussRat} (hk : k ≠ 0) : QRData (k • a) ℓ where
  ne_zero := smul_ne_zero hk h.ne_zero
  unit := h.unit
  ne_one := h.ne_one

theorem isGate (h : QRData a ℓ) : IsGate (supp a).card (quasiRefl a ℓ) :=
  ⟨h.mem_unitaryGroup, (quasiRefl_supportedOn a ℓ).isLevel⟩

theorem isQuasiReflection (h : QRData a ℓ) : IsQuasiReflection (quasiRefl a ℓ) := ⟨a, ℓ, h, rfl⟩

end QRData

theorem gateMu_ne_one {x y : Fin n → GaussRat} (hne : x ≠ y) (hxy : inner x x = inner y y) :
    gateMu x y ≠ 1 := by
  have hz := gateZ_ne_zero hne hxy
  intro h
  apply gateZ_add_star_ne_zero hne hxy
  rw [gateMu, div_eq_one_iff_eq hz] at h
  linear_combination -h

theorem householder {x y : Fin n → GaussRat} (hne : x ≠ y) (hxy : inner x x = inner y y) :
    QRData (y - x) (gateMu x y) ∧ quasiRefl (y - x) (gateMu x y) *ᵥ x = y :=
  ⟨⟨sub_ne_zero.mpr (Ne.symm hne), star_gateMu_mul_self hne hxy, gateMu_ne_one hne hxy⟩,
    gate_mulVec hne hxy⟩

namespace IsQuasiReflection

variable {G : Mat n}

theorem mem_unitaryGroup (h : IsQuasiReflection G) : G ∈ unitaryGroup (Fin n) GaussRat := by
  obtain ⟨a, ℓ, hd, rfl⟩ := h
  exact hd.mem_unitaryGroup

theorem conjTranspose (h : IsQuasiReflection G) : IsQuasiReflection Gᴴ := by
  obtain ⟨a, ℓ, hd, rfl⟩ := h
  exact ⟨a, star ℓ, hd.conj, quasiRefl_conjTranspose a ℓ⟩

end IsQuasiReflection

inductive Table1 : List (Mat n) → List (Mat n) → Prop
  | mul {a : Fin n → GaussRat} {ℓ μ : GaussRat} (hℓ : QRData a ℓ) (hμ : QRData a μ)
      (h : ℓ * μ ≠ 1) : Table1 [quasiRefl a ℓ, quasiRefl a μ] [quasiRefl a (ℓ * μ)]
  | inv {a : Fin n → GaussRat} {ℓ : GaussRat} (h : QRData a ℓ) :
      Table1 [quasiRefl a ℓ, quasiRefl a (star ℓ)] []
  | exchange {a b c d : Fin n → GaussRat} {ℓ μ ν ρ : GaussRat} (ha : QRData a ℓ)
      (hb : QRData b μ) (hc : QRData c ν) (hd : QRData d ρ)
      (ind : LinearIndependent GaussRat ![a, b])
      (h : quasiRefl a ℓ * quasiRefl b μ = quasiRefl c ν * quasiRefl d ρ) :
      Table1 [quasiRefl a ℓ, quasiRefl b μ] [quasiRefl c ν, quasiRefl d ρ]

abbrev TEquiv : List (Mat n) → List (Mat n) → Prop := WordEquiv (Table1 (n := n))

theorem Table1.prod_eq {v w : List (Mat n)} (h : Table1 v w) : v.prod = w.prod := by
  cases h with
  | mul => simp [quasiRefl_mul]
  | inv h => simpa using h.mul_conj
  | exchange _ _ _ _ _ h => simpa using h

theorem Table1.rel_on {v w : List (Mat n)} (h : Table1 v w) :
    (∀ G ∈ v, IsQuasiReflection G) ∧ (∀ G ∈ w, IsQuasiReflection G) := by
  cases h with
  | mul hℓ hμ h => simp [hℓ.isQuasiReflection, hμ.isQuasiReflection, (hℓ.mul hμ h).isQuasiReflection]
  | inv h => simp [h.isQuasiReflection, h.conj.isQuasiReflection]
  | exchange ha hb hc hd =>
    simp [ha.isQuasiReflection, hb.isQuasiReflection, hc.isQuasiReflection, hd.isQuasiReflection]

theorem Table1.cancel {G : Mat n} (hG : IsQuasiReflection G) : Table1 [Gᴴ, G] [] := by
  obtain ⟨a, ℓ, hd, rfl⟩ := hG
  have := Table1.inv hd.conj
  rwa [star_star, ← quasiRefl_conjTranspose] at this

theorem TEquiv.prod_eq {v w : List (Mat n)} (h : TEquiv v w) : v.prod = w.prod :=
  WordEquiv.prod_eq (fun _ _ h => Table1.prod_eq h) h

end GaussRat
