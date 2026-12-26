import Lake
open Lake DSL

package «SarkozyWindowAutomaton» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib «SarkozyWindowAutomaton»

@[default_target]
lean_lib «Solution»
