module
import Lean

/-! Resolve the transitive imports of a single compiled root with Lean's
module loader. This observer is outside both compared developments. -/

open Lean

public def main (args : List String) : IO Unit := do
  let [root] := args | throw <| IO.userError "expected one module name"
  initSearchPath (← findSysroot)
  let sp ← getSrcSearchPath
  let env ← importModules #[{ module := root.toName }] {}
  for m in env.allImportedModuleNames do
    let src ← findLean sp m
    let obj ← findOLean m
    IO.println s!"{m}\t{src}\t{obj}"
