import LeanProofs.QuasiReflection.Plane

/-!
# The exchange relation

The product of two quasi-reflections along independent `a, b` is a "plane rotation" of the
plane they span.  For any nonzero `c` in that plane it can be rewritten as a product whose
first factor is a quasi-reflection along `c` (`exchange`).
-/

namespace GaussRat

open Matrix

variable {n : ℕ}

variable {a b c x d : Fin n → GaussRat} {ℓ μ ν ρ : GaussRat}

theorem qr_mul_moves (ha : QRData a ℓ) (hb : QRData b μ) (ind : IsIndep a b)
    (hx : InPlane a b x) (hx0 : x ≠ 0) : (quasiRefl a ℓ * quasiRefl b μ) *ᵥ x ≠ x := by
  intro hfix
  set σ := (μ - 1) / inner b b * inner b x with hσ
  set y := quasiRefl b μ *ᵥ x with hy
  have hye : y = x + σ • b := by rw [hy, quasiRefl_mulVec]
  set τ := (ℓ - 1) / inner a a * inner a y with hτ
  have hgx : (quasiRefl a ℓ * quasiRefl b μ) *ᵥ x = x + (τ • a + σ • b) := by
    rw [← mulVec_mulVec, ← hy, quasiRefl_mulVec, ← hτ, hye]; abel
  rw [hgx, add_eq_left] at hfix
  obtain ⟨hτ0, hσ0⟩ := ind τ σ hfix
  have hbx : inner b x = 0 := hb.orth_of_coeff_zero hσ0
  have hay : inner a y = 0 := ha.orth_of_coeff_zero hτ0
  rw [hye, hσ0, zero_smul, add_zero] at hay
  exact hx0 (eq_zero_of_inPlane_of_orth hx (inner_eq_zero_symm hay) (inner_eq_zero_symm hbx))

structure PlaneRot (a b : Fin n → GaussRat) (g : Mat n) : Prop where
  unitary : g ∈ unitaryGroup (Fin n) GaussRat
  maps_plane : ∀ v, InPlane a b v → InPlane a b (g *ᵥ v)
  fixes_orth : ∀ q, inner a q = 0 → inner b q = 0 → g *ᵥ q = q
  moves : ∀ x, InPlane a b x → x ≠ 0 → g *ᵥ x ≠ x

theorem planeRot_of_qr (ha : QRData a ℓ) (hb : QRData b μ) (ind : IsIndep a b) :
    PlaneRot a b (quasiRefl a ℓ * quasiRefl b μ) where
  unitary := Submonoid.mul_mem _ ha.mem_unitaryGroup hb.mem_unitaryGroup
  maps_plane v hv := by
    rw [← mulVec_mulVec]
    exact inPlane_left.map_quasiRefl (inPlane_right.map_quasiRefl hv μ) ℓ
  fixes_orth q haq hbq := by
    rw [← mulVec_mulVec, quasiRefl_fixes μ hbq, quasiRefl_fixes ℓ haq]
  moves _ hx hx0 := qr_mul_moves ha hb ind hx hx0

theorem exists_first_factor {g : Mat n} (ind : IsIndep a b) (hg : PlaneRot a b g) (hc0 : c ≠ 0)
    (hc : InPlane a b c) :
    ∃ (x : Fin n → GaussRat) (ν : GaussRat), InPlane a b x ∧ x ≠ 0 ∧ QRData c ν ∧ quasiRefl c ν *ᵥ x = g *ᵥ x := by
  set c' := perp a b c
  have hc' : InPlane a b c' := perp_inPlane a b c
  have hc'0 : c' ≠ 0 := perp_ne_zero ind hc hc0
  have hcc' : inner c c' = 0 := inner_perp a b c
  obtain ⟨x, hx, hx0, hex⟩ := exists_inPlane_orth ind (gᴴ *ᵥ c' - c')
  have hgx := hg.moves x hx hx0
  have hdisp : inner c' (g *ᵥ x - x) = 0 := by
    rw [inner_sub_right, inner_mulVec_right, ← inner_sub_left]; exact hex
  obtain ⟨κ, hκ⟩ := parallel_of_orth hc' hc'0 ((hg.maps_plane x hx).sub hx) hdisp hc
    (inner_eq_zero_symm hcc') hc0
  have hκ0 : κ ≠ 0 := fun h => sub_ne_zero.mpr hgx (by rw [hκ, h, zero_smul])
  obtain ⟨hd, hmap⟩ := householder (Ne.symm hgx) (inner_unitary hg.unitary x x).symm
  rw [hκ, quasiRefl_smul_dir hc0 hκ0] at hmap
  rw [hκ] at hd
  exact ⟨x, _, hx, hx0, ⟨hc0, hd.unit, hd.ne_one⟩, hmap⟩

theorem exists_second_eigenvalue {g : Mat n} (hg : PlaneRot a b g) (hc : InPlane a b c)
    (hcd : QRData c ν) (hmap : quasiRefl c ν *ᵥ x = g *ᵥ x) (hd : InPlane a b d) (hd0 : d ≠ 0)
    (hxd : inner x d = 0) (hspan : ∀ w, InPlane a b w → inner x w = 0 → ∃ γ : GaussRat, w = γ • d) :
    ∃ ρ : GaussRat, star ρ * ρ = 1 ∧ g *ᵥ d = ρ • (quasiRefl c ν *ᵥ d) := by
  have hU := hcd.mem_unitaryGroup
  set k := quasiRefl c (star ν) *ᵥ (g *ᵥ d) with hk
  have hmk : quasiRefl c ν *ᵥ k = g *ᵥ d := by
    rw [hk, mulVec_mulVec, hcd.mul_conj, one_mulVec]
  have hkp : InPlane a b k := hc.map_quasiRefl (hg.maps_plane d hd) _
  have hxk : inner x k = 0 := by
    rw [← inner_unitary hU x k, hmap, hmk, inner_unitary hg.unitary, hxd]
  obtain ⟨ρ, hρ⟩ := hspan k hkp hxk
  have hn : inner k k = inner d d := by
    rw [← inner_unitary hU k k, hmk, inner_unitary hg.unitary]
  refine ⟨ρ, ?_, by rw [← hmk, hρ, mulVec_smul]⟩
  rw [hρ, inner_smul_self] at hn
  apply mul_right_cancel₀ (inner_self_ne_zero hd0)
  rw [hn, one_mul]

theorem planeRot_eq_mul {g : Mat n} (hg : PlaneRot a b g) (hc : InPlane a b c)
    (hx : InPlane a b x) (hx0 : x ≠ 0) (hd0 : d ≠ 0) (hxd : inner x d = 0)
    (hspan : ∀ w, InPlane a b w → inner x w = 0 → ∃ γ : GaussRat, w = γ • d)
    (hmap : quasiRefl c ν *ᵥ x = g *ᵥ x) (hgd : g *ᵥ d = ρ • (quasiRefl c ν *ᵥ d)) :
    g = quasiRefl c ν * quasiRefl d ρ := by
  refine eq_of_agree_on_orth_pair hx0 hd0 hxd ?_ ?_ fun q hxq hdq => ?_
  · rw [← mulVec_mulVec, quasiRefl_fixes ρ (inner_eq_zero_symm hxd), hmap]
  · rw [← mulVec_mulVec, quasiRefl_scales hd0, mulVec_smul, hgd]
  · have horth := fun v (hv : InPlane a b v) => orth_plane_of_orth_pair hx hx0 hspan hxq hdq hv
    rw [← mulVec_mulVec, hg.fixes_orth q (horth a inPlane_left) (horth b inPlane_right),
      quasiRefl_fixes ρ hdq, quasiRefl_fixes ν (horth c hc)]

theorem exchange_of_planeRot {g : Mat n} (ind : IsIndep a b) (hg : PlaneRot a b g) (hc0 : c ≠ 0)
    (hc : InPlane a b c) :
    ∃ (ν : GaussRat) (d : Fin n → GaussRat) (ρ : GaussRat), QRData c ν ∧ QRData d ρ ∧ g = quasiRefl c ν * quasiRefl d ρ := by
  obtain ⟨x, ν, hx, hx0, hcd, hmap⟩ := exists_first_factor ind hg hc0 hc
  set d := perp a b x
  have hd : InPlane a b d := perp_inPlane a b x
  have hd0 : d ≠ 0 := perp_ne_zero ind hx hx0
  have hxd : inner x d = 0 := inner_perp a b x
  have hspan : ∀ w, InPlane a b w → inner x w = 0 → ∃ γ : GaussRat, w = γ • d :=
    fun _ hw hxw => eq_smul_perp hx hx0 hw hxw
  obtain ⟨ρ, hρ, hgd⟩ := exists_second_eigenvalue hg hc hcd hmap hd hd0 hxd hspan
  have hgeq := planeRot_eq_mul hg hc hx hx0 hd0 hxd hspan hmap hgd
  have hρ1 : ρ ≠ 1 := by
    rintro rfl
    apply hg.moves (perp a b c) (perp_inPlane a b c) (perp_ne_zero ind hc hc0)
    rw [hgeq, quasiRefl_one, mul_one, quasiRefl_fixes ν (inner_perp a b c)]
  exact ⟨ν, d, ρ, hcd, ⟨hd0, hρ, hρ1⟩, hgeq⟩

theorem exchange (ha : QRData a ℓ) (hb : QRData b μ) (ind : IsIndep a b) (hc0 : c ≠ 0)
    (hc : InPlane a b c) :
    ∃ (ν : GaussRat) (d : Fin n → GaussRat) (ρ : GaussRat), QRData c ν ∧ QRData d ρ ∧
      quasiRefl a ℓ * quasiRefl b μ = quasiRefl c ν * quasiRefl d ρ :=
  exchange_of_planeRot ind (planeRot_of_qr ha hb ind) hc0 hc

end GaussRat
