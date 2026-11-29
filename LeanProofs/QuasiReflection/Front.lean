import LeanProofs.QuasiReflection.Exchange

/-!
# Bringing a direction to the front; words with trivial product

`InDispSpan W x`: `x` is a sum of displacements `G y - y` of the letters of `W`.  Using
`exchange`, any direction in that span can be brought to the front of `W` by `TEquiv`
(`bring_to_front`).  By strong induction on length, a word of quasi-reflections with product
`1` is `TEquiv` to `[]` (`tequiv_nil_of_prod_eq_one`).
-/

namespace GaussRat

open Matrix

variable {n : ℕ}

def InDispSpan : List (Mat n) → (Fin n → GaussRat) → Prop
  | [], x => x = 0
  | G :: W, x => ∃ y, InDispSpan W (x - (G *ᵥ y - y))

theorem disp_mem (W : List (Mat n)) (x : Fin n → GaussRat) : InDispSpan W (W.prod *ᵥ x - x) := by
  induction W with
  | nil => simp [InDispSpan]
  | cons G W ih =>
    refine ⟨W.prod *ᵥ x, ?_⟩
    have h : (G * W.prod) *ᵥ x - x - (G *ᵥ (W.prod *ᵥ x) - W.prod *ᵥ x) = W.prod *ᵥ x - x := by
      rw [← mulVec_mulVec]; abel
    rw [List.prod_cons, h]
    exact ih

theorem dir_mem {W : List (Mat n)} {a : Fin n → GaussRat} {ℓ : GaussRat} (hd : QRData a ℓ)
    (h : W.prod = quasiRefl a ℓ) : InDispSpan W a := by
  have hl : ℓ - 1 ≠ 0 := sub_ne_zero.mpr hd.ne_one
  have hx : W.prod *ᵥ ((ℓ - 1)⁻¹ • a) - (ℓ - 1)⁻¹ • a = a := by
    rw [h, mulVec_smul, quasiRefl_scales hd.ne_zero]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  have := disp_mem W ((ℓ - 1)⁻¹ • a)
  rwa [hx] at this

def HasFront (W : List (Mat n)) (c : Fin n → GaussRat) : Prop :=
  ∃ ν, QRData c ν ∧ ∃ W' : List (Mat n), (∀ G ∈ W', IsQuasiReflection G) ∧
    TEquiv W (quasiRefl c ν :: W') ∧ W'.length + 1 = W.length

theorem quasiRefl_eq_of_dependent {b c u : Fin n → GaussRat} {μ s : GaussRat}
    (hb : QRData b μ) (hc0 : c ≠ 0) (hc : c = s • b + u) (dep : ¬IsIndep b u) :
    quasiRefl c μ = quasiRefl b μ := by
  simp only [IsIndep, not_forall] at dep
  obtain ⟨s', t', h0, hnot⟩ := dep
  have ht : t' ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero, smul_eq_zero] at h0
    exact hnot ⟨h0.resolve_right hb.ne_zero, rfl⟩
  have hu : u = (-(s' / t')) • b := by
    funext i
    have hi := congrFun h0 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    field_simp
    linear_combination hi
  have hc' : c = (s + -(s' / t')) • b := by rw [hc, hu, add_smul]
  have hk : s + -(s' / t') ≠ 0 := fun h => hc0 (by rw [hc', h, zero_smul])
  rw [hc', quasiRefl_smul_dir hb.ne_zero hk]

theorem bring_to_front (W : List (Mat n)) (hW : ∀ G ∈ W, IsQuasiReflection G)
    {c : Fin n → GaussRat} (hc0 : c ≠ 0) (hc : InDispSpan W c) : HasFront W c := by
  induction W generalizing c with
  | nil => exact absurd hc hc0
  | cons G W ih =>
    obtain ⟨y, hy⟩ := hc
    have hrest : ∀ H ∈ W, IsQuasiReflection H := fun H hH => hW H (List.mem_cons_of_mem _ hH)
    obtain ⟨b, μ, hb, rfl⟩ := hW G List.mem_cons_self
    rw [hb.displacement] at hy
    set s := (μ - 1) / inner b b * inner b y
    have hce : c = s • b + (c - s • b) := (add_sub_cancel _ _).symm
    by_cases ind : IsIndep b (c - s • b)
    · obtain ⟨κ, hκ, W', hW', heq, hlen⟩ := ih hrest ind.right_ne_zero hy
      obtain ⟨ν, d, ρ, hcν, hdρ, hprod⟩ :=
        exchange hb hκ ind hc0 ⟨s, 1, by rw [one_smul]; exact hce⟩
      refine ⟨ν, hcν, quasiRefl d ρ :: W', fun H hH => ?_, ?_, by simp [hlen]⟩
      · rcases List.mem_cons.mp hH with rfl | hH
        · exact hdρ.isQuasiReflection
        · exact hW' H hH
      · exact (heq.cons _).trans
          (WordEquiv.append (.rel (Table1.exchange hb hκ hcν hdρ (isIndep_iff.mp ind) hprod))
            (WordEquiv.refl (w := W')))
    · have hcd : QRData c μ := ⟨hc0, hb.unit, hb.ne_one⟩
      exact ⟨μ, hcd, W, hrest,
        .of_eq (by rw [quasiRefl_eq_of_dependent hb hc0 hce ind]), rfl⟩

theorem tequiv_nil_of_prod_eq_one (N : ℕ) : ∀ W : List (Mat n), W.length = N →
    (∀ G ∈ W, IsQuasiReflection G) → W.prod = 1 → TEquiv W [] := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro W hN hW hprod
  rcases W with _ | ⟨G, rest⟩
  · exact .refl
  have hrest : ∀ H ∈ rest, IsQuasiReflection H := fun H hH => hW H (List.mem_cons_of_mem _ hH)
  obtain ⟨a, ℓ, hd, rfl⟩ := hW G List.mem_cons_self
  rw [List.prod_cons] at hprod
  have hrp : rest.prod = quasiRefl a (star ℓ) := by
    rw [← mul_one (quasiRefl a (star ℓ)), ← hprod, ← mul_assoc, hd.conj_mul, one_mul]
  obtain ⟨ν, hν, W', hW', heq, hlen⟩ :=
    bring_to_front rest hrest hd.ne_zero (dir_mem hd.conj hrp)
  have h1 : TEquiv (quasiRefl a ℓ :: rest) (quasiRefl a ℓ :: quasiRefl a ν :: W') := heq.cons _
  simp only [List.length_cons] at hN
  have finish : ∀ V : List (Mat n), TEquiv (quasiRefl a ℓ :: rest) V → V.length < N →
      (∀ H ∈ V, IsQuasiReflection H) → TEquiv (quasiRefl a ℓ :: rest) [] := by
    intro V hV hlenV hQV
    refine hV.trans (IH _ hlenV V rfl hQV ?_)
    rw [← hV.prod_eq, List.prod_cons, hprod]
  by_cases hc : ℓ * ν = 1
  · have hνe : ν = star ℓ := by
      rw [← one_mul ν, ← hd.unit, mul_assoc, hc, mul_one]
    subst hνe
    exact finish W' (h1.trans (WordEquiv.append (.rel (Table1.inv hd)) (WordEquiv.refl (w := W'))))
      (by omega) hW'
  · refine finish (quasiRefl a (ℓ * ν) :: W')
      (h1.trans (WordEquiv.append (.rel (Table1.mul hd hν hc)) (WordEquiv.refl (w := W'))))
      (by simp; omega) fun H hH => ?_
    rcases List.mem_cons.mp hH with rfl | hH
    · exact (hd.mul hν hc).isQuasiReflection
    · exact hW' H hH

end GaussRat
