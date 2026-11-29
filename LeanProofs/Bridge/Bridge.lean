import LeanProofs.Bridge.GateSys
import LeanProofs.Bridge.QuasiReflection
import LeanProofs.ThreeWire.Circuits

/-!
# Bridge: everything `MainTheorems` needs

`MainTheorems.lean` imports only this file.  It gathers the generic theorems that the proofs
there instantiate:

* `Bridge.GateSys.generation`, `Bridge.GateSys.relations` (`Bridge/GateSys.lean`);
* `ThreeWire.relations_three` (`ThreeWire/Circuits.lean`);
* `Bridge.QSys.generation`, `Bridge.QSys.relations` (`Bridge/QuasiReflection.lean`).
-/
