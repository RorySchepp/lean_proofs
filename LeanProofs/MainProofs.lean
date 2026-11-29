import LeanProofs.Defs
import LeanProofs.Bridge
import LeanProofs.ThreeWire.Circuits
import LeanProofs.QuasiReflectionBridge

/-!
# Proofs of the main theorems

Each theorem stated in `LeanProofs/MainTheorems.lean` is proved here, by instantiating
the corresponding theorem for an abstract gate system (`Bridge.GateSys` or
`Bridge.QSys`) at the concrete gates of `LeanProofs/Defs.lean`.
-/

namespace TwoLevel.Proofs

variable {n : ℕ}

/-- Maps and phases form an abstract gate system. -/
noncomputable def gateSys (n : ℕ) : Bridge.GateSys n (Gate n) :=
  ⟨Gate.mat, Gate.wires, Gate.map, by intros; rfl, by intros; rfl, Gate.phase, by intros; rfl,
    by intros; rfl⟩

theorem gate_cases (g : Gate n) :
    (∃ j k hjk a b hab ha hb μ hμ hμ1 hμne,
        g = (gateSys n).mkMap j k hjk a b hab ha hb μ hμ hμ1 hμne) ∨
      (∃ j c hc hc1, g = (gateSys n).mkPhase j c hc hc1) := by
  cases g with
  | map j k hjk a b hab ha hb μ hμ hμ1 hμne =>
    exact Or.inl ⟨j, k, hjk, a, b, hab, ha, hb, μ, hμ, hμ1, hμne, rfl⟩
  | phase j c hc hc1 => exact Or.inr ⟨j, c, hc, hc1, rfl⟩

/-- Quasi-reflections form an abstract quasi-reflection system. -/
def qSys (n : ℕ) : Bridge.QSys n (QGate n) :=
  ⟨QGate.v, QGate.μ, QGate.hv, QGate.hvG, QGate.hμ, QGate.hμ1, QGate.hμne, QGate.mk,
    by intros; rfl, by intros; rfl⟩

theorem generation (hL : LegendreThreeSquares) (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : IsGaussianUnitary M) : ∃ w : Word n, Word.mat w = M :=
  (gateSys n).generation Word.mat rfl (fun _ _ => rfl) (fun m _ h => hL m h) M hM.1 hM.2

theorem relations (hL : LegendreThreeSquares) (w w' : Word n)
    (h : Word.mat w = Word.mat w') : Equiv5 w w' :=
  (gateSys n).relations Word.mat rfl (fun _ _ => rfl) (fun m _ h => hL m h) gate_cases Equiv5
    (fun _ _ T hT hs hs' hm => .step ⟨T, hT, hs, hs', hm⟩) .refl .symm .trans
    (fun p _ _ h => .append_left p h) (fun q _ _ h => .append_right q h) w w' h

theorem relations_three_wires (hL : LegendreThreeSquares) (w w' : Word 3)
    (h : Word.mat w = Word.mat w') : EquivLen 15 w w' :=
  ThreeWire.relations_three (gateSys 3) Word.mat rfl (fun _ _ => rfl) (fun m _ h => hL m h)
    (R := EquivLen 15)
    ⟨fun _ _ hl hm => .step ⟨hl, hm⟩, .refl, .symm, .trans, fun p _ _ h => .append_left p h,
      fun q _ _ h => .append_right q h⟩
    gate_cases w w' h

theorem quasiRefl_generation (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsGaussianUnitary M) :
    ∃ w : QWord n, QWord.mat w = M :=
  (qSys n).generation QWord.mat rfl (fun _ _ => rfl) M hM.1 hM.2

theorem quasiRefl_relations (w w' : QWord n) (h : QWord.mat w = QWord.mat w') :
    QEquiv w w' :=
  (qSys n).relations QWord.mat rfl (fun _ _ => rfl) QEquiv
    (fun g h k h1 h2 h3 => .step (.mul g h k h1 h2 h3))
    (fun g h h1 h2 => .step (.inv g h h1 h2))
    (fun g h g' h' h1 h2 => .step (.exchange g h g' h' h1 h2))
    .refl .symm .trans (fun p _ _ h => .append_left p h) (fun q _ _ h => .append_right q h)
    w w' h

end TwoLevel.Proofs
