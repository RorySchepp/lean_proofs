import LeanProofs.Bridge.GateSys
import LeanProofs.Bridge.Bounded
import LeanProofs.Bounded.Gates
import LeanProofs.Bridge.Key
import LeanProofs.Bridge.QuasiReflection
import LeanProofs.ThreeWire.Circuits

/-!
# Bridge: everything `MainTheorems` needs

`MainTheorems.lean` imports only this file.  It gathers the generic theorems that the proofs
there instantiate:

* `Bridge.GateSys.generation`, `Bridge.GateSys.relations`, `Bridge.GateSys.relationsK`
  (`Bridge/GateSys.lean`), with `GaussRat.equivK4_of_prod_eq` (`Relations/Main.lean`);
* `Bridge.key` (`Bridge/Key.lean`), from `GaussRat.Key.keyStatement` (`Key/Main.lean`);
* `GaussRat.legendre`, `GaussRat.legendreThreeSquares_nat` (`ThreeSquares/Legendre.lean`);
* `ThreeWire.relations_three` (`ThreeWire/Circuits.lean`);
* `Bridge.GateSys.relationsBounded` (`Bridge/Bounded.lean`): bounded four-wire relations on
  any number of wires, from a weighted bound on four wires (`GaussRat.FourW`,
  `Bounded/Weight.lean`);
* `Bounded.four` (`Bounded/Gates.lean`): on four wires every relation follows from relations
  of weight at most `148` gates (`GaussRat.FourW 148`), by square peak reduction
  (`Bounded/PeakSq.lean`) on the lattices `g E0` (`Bounded/Local.lean`);
* `Bridge.QSys.generation`, `Bridge.QSys.relations` (`Bridge/QuasiReflection.lean`).
-/
