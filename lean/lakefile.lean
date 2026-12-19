import Lake
open Lake DSL

package tripathy_divisibility where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib TripathyDivisibility where
  roots := #[`TripathyDivisibility]

lean_exe AuditAxioms where
  root := `AuditAxioms
