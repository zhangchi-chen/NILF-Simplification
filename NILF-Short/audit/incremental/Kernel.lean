import Lean.Replay
import Lean.Environment
open Lean

/-- Check the combined import closure with all affected modules absent from the starting environment.
Replay duplicate generated declarations under fresh names as well. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let inputs ← IO.FS.lines "external.txt"
  let base ← importModules (inputs.map fun s => {module := s.toName}) {}
  let banned := (← IO.FS.lines "queue.txt").map String.toName
  for m in base.header.moduleNames do
    if banned.contains m then throw <| IO.userError s!"Unexpected module {m}"
  let mut kernel := base.toKernelEnv
  let mut seen : NameSet := {}
  let mut skipped : NameSet := {}
  let mut safeRefs : NameSet := {}
  let mut total := 0
  let mut rechecked := 0
  let mut aux := 0
  let mut n := 0
  let out ← IO.getStdout
  let files ← IO.FS.lines "queue.txt"
  IO.println s!"External roots {inputs.size}, no prior affected modules. Checking {files.size} modules."
  out.flush
  for s in files do
    let m := s.toName
    if seen.contains m || !(`MathGenome).isPrefixOf m then throw <| IO.userError s
    let f ← findOLean m
    let parts ← readModuleDataParts #[f]
    let some (md, _) := parts.back? | throw <| IO.userError s!"No module data for {m}"
    for dep in md.imports do
      if banned.contains dep.module && !seen.contains dep.module then
        throw <| IO.userError s!"Missing {dep.module} before {m}"
    let mut cs : Std.HashMap Name ConstantInfo := {}
    for ci in md.constants do
      let v := ci.value? (allowOpaque := true)
      if ci.type.hasSorry || v.any Expr.hasSorry then
        throw <| IO.userError s!"Placeholder in {ci.name}"
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped.insert ci.name
        aux := aux + 1
        continue
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Axiom {ci.name}"
      for k in ci.type.getUsedConstants do safeRefs := safeRefs.insert k
      if let some e := v then
        for k in e.getUsedConstants do safeRefs := safeRefs.insert k
      if let some _ := kernel.find? ci.name then
        rechecked := rechecked + 1
        let alt := Name.num `FreshDuplicate rechecked
        let d ← match ci with
        | .thmInfo a => pure (ConstantInfo.thmInfo {a with name := alt})
        | .defnInfo a => pure (ConstantInfo.defnInfo {a with name := alt})
        | .opaqueInfo a => pure (ConstantInfo.opaqueInfo {a with name := alt})
        | _ => throw <| IO.userError s!"Unhandled duplicate {ci.name}"
        cs := cs.insert alt d
      else
        cs := cs.insert ci.name ci
    try
      kernel ← kernel.replay cs
    catch e =>
      throw <| IO.userError s!"Replay failed at {m}: {e}"
    for (k,_) in cs do
      unless (kernel.find? k).isSome do throw <| IO.userError s!"Missing {k}"
    seen := seen.insert m
    n := n + 1
    total := total + cs.size
    if n % 100 == 0 then
      IO.println s!"checked {n}, safe entries {total}, latest {m}"
      out.flush
  for k in skipped.toList do
    if safeRefs.contains k then throw <| IO.userError s!"Safe proof depends on {k}"
  for s in (← IO.FS.lines "required.txt") do
    unless (kernel.find? s.toName).isSome do throw <| IO.userError s!"Missing {s}"
  IO.println s!"PASS modules {n}, safe entries {total} (including {rechecked} renamed duplicates), excluded {aux} unsafe or partial entries, no links from safe declarations."
