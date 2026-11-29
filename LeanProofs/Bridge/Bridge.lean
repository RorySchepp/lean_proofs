import LeanProofs.Bridge.GateSys
import LeanProofs.Bridge.Bounded
import LeanProofs.Bounded.Peak
import LeanProofs.Bounded.Short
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
  any number of wires, from a bound on four wires (`GaussRat.Four`, `Bounded/Reduce.lean`);
* `PeakReduction.relations` (`Bounded/Peak.lean`): abstract peak reduction, the planned route
  to a bound on four wires, and `Bounded.short_level_one` (`Bounded/Short.lean`): a four-wire
  unitary of 2-adic level at most `1` is a product of at most `21` two-level unitaries;
* `Bridge.QSys.generation`, `Bridge.QSys.relations` (`Bridge/QuasiReflection.lean`).
-/
