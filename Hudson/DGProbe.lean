import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Rellich
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
import Lean

/-! Temporary probe module to verify v4.35.0 compatibility and inspect exact Green/Laplacian signatures. -/

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  for modName in [`DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Rellich,
                  `DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities] do
    IO.println s!"=== MODULE {modName} ==="
    if let some idx := env.getModuleIdx? modName then
      for nm in env.header.moduleData[idx.toNat]!.constNames do
        if !nm.isInternal then
          if let some ci := env.find? nm then
            IO.println s!"{nm} : {← Meta.ppExpr ci.type}"
