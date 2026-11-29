import LeanProofs.Generation.Halve

/-!
# Reducing a unit vector to a basis vector

Using Legendre's theorem (`exists_rat_three_sq`), the halving step, and the moves
`fold_reach` / `mix_reach` that shrink the support, every unit vector `v` reaches `e j` by
two-level moves on `supp v ∪ {j}` (`reach_single`).
-/

namespace GaussRat

open Function

variable {n : ℕ}

theorem exists_rat_three_sq (hL : Legendre) {r : ℚ} (hr : 0 < r) (h : ¬ Obstructed (key r)) :
    ∃ X Y Z : ℚ, r = X ^ 2 + Y ^ 2 + Z ^ 2 := by
  obtain ⟨x, y, z, hxyz⟩ := hL _ (key_pos hr) h
  have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hk : (key r : ℚ) = (x : ℚ) ^ 2 + (y : ℚ) ^ 2 + (z : ℚ) ^ 2 := by exact_mod_cast hxyz
  rw [key_cast hr.le] at hk
  refine ⟨x / r.den, y / r.den, z / r.den, ?_⟩
  field_simp
  linarith

theorem fold_reach {u : Fin n → GaussRat} (hu : IsUnitVec u) {p q : Fin n} (hpq : p ≠ q)
    (hp : p ∈ supp u) (hq : q ∈ supp u) (h : IsRatSumTwoSq ((u p).norm + (u q).norm)) :
    ∃ w, IsUnitVec w ∧ Reach (supp u) u w ∧ supp w ⊆ supp u ∧ (supp w).card < (supp u).card := by
  obtain ⟨a, b, hab⟩ := h
  have hs : Step (supp u) u (update (update u p ⟨a, b⟩) q 0) :=
    step_update hu hpq hp hq (by rw [norm_zero, norm_apply, hab]; simp)
  have hsub := supp_update_subset (a := ⟨a, b⟩) (b := 0) subset_rfl hp hq
  exact ⟨_, hs.2.1, .single hs, hsub, card_supp_lt_of_zero hsub hq update_update_right⟩

theorem mix_reach {u : Fin n → GaussRat} (hu : IsUnitVec u) {a b c : Fin n} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (ha : a ∈ supp u) (hb : b ∈ supp u) (hc : c ∈ supp u)
    {X Y Z : ℚ} (h : mixValue u a b c = X ^ 2 + Y ^ 2 + Z ^ 2) :
    ∃ w, IsUnitVec w ∧ Reach (supp u) u w ∧ supp w ⊆ supp u ∧ (supp w).card < (supp u).card := by
  have hN : (u a).norm ≠ 0 := norm_ne_zero.mpr (mem_supp.mp ha)
  set ρ : ℚ := X / (u a).norm
  set σ : GaussRat := (⟨Y, Z⟩ : GaussRat) / ((u a).norm : GaussRat)
  set w₁ := update (update u b ((ρ : GaussRat) * u a)) c (σ * u a)
  have s₁ : Step (supp u) u w₁ := by
    refine step_update hu hbc hb hc ?_
    have hYZ : (⟨Y, Z⟩ : GaussRat).norm = Y ^ 2 + Z ^ 2 := norm_apply _
    rw [norm_mul, norm_mul, norm_ratCast, norm_div, norm_ratCast, hYZ]
    simp only [mixValue] at h
    have : (u b).norm + (u c).norm = (X ^ 2 + Y ^ 2 + Z ^ 2) / (u a).norm := by
      rw [← h]; field_simp
    rw [this]
    simp only [ρ]
    field_simp
    ring
  have e_a : w₁ a = u a := update_update_ne hab hac
  have e_b : w₁ b = (ρ : GaussRat) * u a := update_update_left hbc
  have hsub₁ : supp w₁ ⊆ supp u := supp_update_subset subset_rfl hb hc
  have s₂ : Step (supp u) w₁ (update (update w₁ a (((ρ : GaussRat) + I) * u a)) b 0) := by
    refine step_update s₁.2.1 hab ha hb ?_
    rw [e_a, e_b, norm_zero, norm_mul, norm_mul, norm_ratCast]
    simp only [norm_apply, re_add, im_add, re_ratCast, im_ratCast, re_I, im_I]
    ring
  have hsub := supp_update_subset (a := ((ρ : GaussRat) + I) * u a) (b := 0) hsub₁ ha hb
  exact ⟨_, s₂.2.1, .tail (.single s₁) s₂, hsub,
    card_supp_lt_of_zero hsub hb update_update_right⟩

theorem reach_single (hL : Legendre) (j : Fin n) :
    ∀ v : Fin n → GaussRat, IsUnitVec v → Reach (supp v ∪ {j}) v (Pi.single j 1) := by
  suffices H : ∀ k, ∀ v : Fin n → GaussRat, (supp v).card = k → IsUnitVec v →
      Reach (supp v ∪ {j}) v (Pi.single j 1) from fun v => H _ v rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro v hk hv
  have hjS : j ∈ supp v ∪ {j} := Finset.mem_union_right _ (Finset.mem_singleton_self j)
  have desc : ∀ u, supp u = supp v → (∃ w, IsUnitVec w ∧ Reach (supp u) u w ∧
      supp w ⊆ supp u ∧ (supp w).card < (supp u).card) →
      Reach (supp v ∪ {j}) u (Pi.single j 1) := by
    rintro u hu ⟨w, hw, h₁, hs, hc⟩
    rw [hu] at h₁ hs hc
    exact (h₁.mono Finset.subset_union_left).trans
      ((IH _ (hk ▸ hc) w rfl hw).mono (Finset.union_subset_union hs subset_rfl))
  rcases Nat.lt_or_ge (supp v).card 2 with h1 | h2
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (le_antisymm (by omega)
      (Finset.card_pos.mpr (supp_nonempty_of_isUnitVec hv)))
    refine .single (.of_agree (p := i) hv (isUnitVec_single j) (fun l hli hlj => ?_)
      (Finset.mem_union_left _ (by rw [hi]; simp)) hjS)
    have : l ∉ supp v := by rw [hi]; simpa using hli
    rw [not_mem_supp.mp this, Pi.single_eq_of_ne hlj]
  rcases Nat.lt_or_ge (supp v).card 3 with h3 | h3
  · obtain ⟨p, q, hpq, hs⟩ := Finset.card_eq_two.mp (show (supp v).card = 2 by omega)
    have hsum : (v p).norm + (v q).norm = 1 := by
      rw [← hv, nrmSq_eq_sum_supp, hs, Finset.sum_pair hpq]
    exact desc v rfl (fold_reach hv hpq (by rw [hs]; simp) (by rw [hs]; simp)
      ⟨1, 0, by rw [hsum]; norm_num⟩)
  obtain ⟨α, β, γ, hα, hβ, hγ, hαβ, hαγ, hβγ⟩ := Finset.two_lt_card_iff.mp h3
  set D := denProd v
  suffices H : ∀ m : ℕ, ∀ u : Fin n → GaussRat, supp u = supp v → IsUnitVec u →
      DyadicVec (D : ℚ) u → ⌊halvePot D u α β γ⌋₊ = m → Reach (supp v ∪ {j}) u (Pi.single j 1)
    from H _ v rfl hv (dyadicVec_denProd v) rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IHm =>
  intro u hsu hu hD hm
  rw [← hsu] at hα hβ hγ
  by_cases hf : ∃ p q, p ∈ supp u ∧ q ∈ supp u ∧ p ≠ q ∧ IsRatSumTwoSq ((u p).norm + (u q).norm)
  · obtain ⟨p, q, hp, hq, hpq, h⟩ := hf
    exact desc u hsu (fold_reach hu hpq hp hq h)
  simp only [not_exists, not_and] at hf
  have hmix : ∀ {a b c : Fin n}, a ∈ supp u → b ∈ supp u → c ∈ supp u → a ≠ b → a ≠ c →
      b ≠ c → ¬ Obstructed (key (mixValue u a b c)) → Reach (supp v ∪ {j}) u (Pi.single j 1) := by
    intro a b c ha hb hc hab hac hbc ho
    have hpos : 0 < mixValue u a b c := mul_pos (norm_pos.mpr (mem_supp.mp ha))
      (add_pos (norm_pos.mpr (mem_supp.mp hb)) (norm_pos.mpr (mem_supp.mp hc)))
    obtain ⟨X, Y, Z, h⟩ := exists_rat_three_sq hL hpos ho
    exact desc u hsu (mix_reach hu hab hac hbc ha hb hc h)
  by_cases o₁ : Obstructed (key (mixValue u α β γ))
  swap; · exact hmix hα hβ hγ hαβ hαγ hβγ o₁
  by_cases o₂ : Obstructed (key (mixValue u β α γ))
  swap; · exact hmix hβ hα hγ hαβ.symm hβγ hαγ o₂
  by_cases o₃ : Obstructed (key (mixValue u γ α β))
  swap; · exact hmix hγ hα hβ hαγ.symm hβγ.symm hαβ o₃
  obtain ⟨u', hs, hsupp, ht, hsum, hdy⟩ :=
    halve_spec hu hα hβ hγ hαβ hαγ hβγ (fun x y hx hy hxy => hf x y hx hy hxy) o₁ o₂ o₃
  have hD0 := denProd_ne_zero v
  obtain ⟨m₀, -, e₀⟩ := halvePot_nat hD0 (mem_supp.mp hα) (mem_supp.mp hβ) (mem_supp.mp hγ) hD
  rw [← hsupp] at hα hβ hγ
  obtain ⟨m₁, h₁, e₁⟩ := halvePot_nat hD0 (mem_supp.mp hα) (mem_supp.mp hβ) (mem_supp.mp hγ)
    (hdy _ hD)
  have hle := halvePot_le_half (D := D) ht hsum
  rw [e₀, e₁] at hle
  have hlt : m₁ < m := by
    rw [← hm, e₀, Nat.floor_natCast]
    have : (m₁ : ℚ) < m₀ := by
      have : (1 : ℚ) ≤ m₁ := by exact_mod_cast h₁
      linarith
    exact_mod_cast this
  rw [← hsu]
  refine .head (hs.mono Finset.subset_union_left) ?_
  rw [← hsupp, hsupp.trans hsu]
  exact IHm m₁ hlt u' (hsupp.trans hsu) hs.2.1 (hdy _ hD) (by rw [e₁, Nat.floor_natCast])

end GaussRat
