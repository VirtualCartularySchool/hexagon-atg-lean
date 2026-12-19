module

import all HexagonRank
import Lean

open Lean
open HexagonRank

#check HexagonRank.T_apply
#check HexagonRank.M_apply
#check HexagonRank.residue
#check HexagonRank.reindex
#check HexagonRank.entries_permuted
#check HexagonRank.reverse_entries
#check HexagonRank.transport
#check HexagonRank.transport_T
#check HexagonRank.rank_T
#check HexagonRank.minor_entries
#check HexagonRank.minor_det
#check HexagonRank.zero_columns
#check HexagonRank.rank_M_lower
#check HexagonRank.rank_M_upper
#check HexagonRank.rank_M
#check HexagonRank.two_maps_rank_le
#check HexagonRank.no_two_maps
#check HexagonRank.no_uniform_two_maps
#check HexagonRank.hexagon

#print axioms HexagonRank.T_apply
#print axioms HexagonRank.M_apply
#print axioms HexagonRank.residue
#print axioms HexagonRank.reindex
#print axioms HexagonRank.entries_permuted
#print axioms HexagonRank.reverse_entries
#print axioms HexagonRank.transport
#print axioms HexagonRank.transport_T
#print axioms HexagonRank.rank_T
#print axioms HexagonRank.minor_entries
#print axioms HexagonRank.minor_det
#print axioms HexagonRank.zero_columns
#print axioms HexagonRank.rank_M_lower
#print axioms HexagonRank.rank_M_upper
#print axioms HexagonRank.rank_M
#print axioms HexagonRank.two_maps_rank_le
#print axioms HexagonRank.no_two_maps
#print axioms HexagonRank.no_uniform_two_maps
#print axioms HexagonRank.hexagon

-- Check all module constants, including auxiliaries, and fail on any other axiom.
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `HexagonRank
    | throwError "missing module"
  let ds := env.header.moduleData[idx.toNat]!.constants
  if ds.isEmpty then throwError "empty module"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for c in ds do
    if let .axiomInfo _ := c then throwError "declared axiom {c.name}"
    if let .thmInfo _ := c then count := count + 1
    let axs ← Lean.collectAxioms c.name
    for a in axs do
      unless allowed.contains a do throwError "unexpected axiom {a} in {c.name}"
  logInfo m!"PASS HexagonRank: {ds.size} module constants, {count} theorem constants (including auxiliaries). Allowed: {allowed}"
