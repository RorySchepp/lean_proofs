import LeanProofs.Bridge.GateSys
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
* `Bridge.QSys.generation`, `Bridge.QSys.relations` (`Bridge/QuasiReflection.lean`).
-/
