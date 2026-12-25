import Lake
open Lake DSL

package vlMath where
  version := v!"0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

@[default_target]
lean_lib VLMath where
  roots := #[`VLMath]

lean_lib FrozenTargetSpecs where
  srcDir := "specs"
  roots := #[`FrozenTargetSpecs]

lean_lib FrozenUniversalQ16Specs where
  srcDir := "specs"
  roots := #[`FrozenUniversalQ16Specs]

lean_lib FrozenPhase1HardeningSpecs where
  srcDir := "specs"
  roots := #[`FrozenPhase1HardeningSpecs]
