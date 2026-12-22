import Lean
/-!
Standalone Lean 4.34.1 kernel replayer for `GlvNetFwht` and all its submodules,
modeled on `anthropics/crypto-notes/tools/lean/Replay.lean`.
Imports Mathlib/Std/Init/Lean modules once as external context, checks strict
import closure across local modules, and replays every declaration in `GlvNetFwht*`
from scratch through Lean's kernel via `env.replay`.
-/
open Lean

def isLocalMod (root m : Name) : Bool :=
  m == root || root.isPrefixOf m

unsafe def whole (m : Name) : IO ModuleData := do
  let file ← findOLean m
  let more ← #[OLeanLevel.server, .private].filterM (·.adjustFileName file |>.pathExists)
  let parts ← readModuleDataParts (#[file] ++ more.map (·.adjustFileName file))
  let some (data, _) := parts.back? | throw (.userError s!"cannot read {m}")
  return data

partial def under (imports : NameMap (Array Import)) (m : Name) (seen : NameHashSet := {}) : NameHashSet :=
  if seen.contains m then seen
  else ((imports.find? m).getD #[]).foldl (fun acc i => under imports i.module acc) (seen.insert m)

unsafe def discoverLocal
    (root m : Name)
    (seen : IO.Ref NameHashSet)
    (mods : IO.Ref (Array (Name × ModuleData))) : IO Unit := do
  if (← seen.get).contains m then return
  seen.modify (·.insert m)
  if isLocalMod root m then
    let data ← whole m
    for imp in data.imports do
      if isLocalMod root imp.module then
        discoverLocal root imp.module seen mods
    mods.modify (·.push (m, data))

unsafe def runReplay (root : Name) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let seen ← IO.mkRef ({} : NameHashSet)
  let modsRef ← IO.mkRef (#[] : Array (Name × ModuleData))
  discoverLocal root root seen modsRef
  let members := (← modsRef.get).toList
  if members.isEmpty then
    IO.eprintln s!"REPLAY ERROR: no local modules discovered under {root}"
    return 1

  let modNames := members.map (·.1)
  let mut outsideSet : NameHashSet := {}
  let mut outsideList : Array Name := #[]
  for (_, data) in members do
    for imp in data.imports do
      if !isLocalMod root imp.module && !outsideSet.contains imp.module then
        outsideSet := outsideSet.insert imp.module
        outsideList := outsideList.push imp.module

  let env ← importModules (outsideList.map ({ module := · })) {}
  if modNames.any env.header.moduleNames.contains then
    IO.eprintln "REPLAY ERROR: local module unexpectedly present in outside environment"
    return 1

  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut homes : Std.HashMap Name (List Name) := {}
  for (m, data) in members do
    for c in data.constants do
      homes := homes.insert c.name (m :: homes.getD c.name [])
      match env.find? c.name <|> constants[c.name]?, c with
      | none, _ => constants := constants.insert c.name c
      | some (.thmInfo w), .thmInfo v =>
        if v.type != w.type || v.levelParams != w.levelParams then
          IO.eprintln s!"REPLAY ERROR: mismatched duplicate theorem {c.name}"
          return 1
        let name := .num (c.name ++ `twin) constants.size
        constants := constants.insert name (.thmInfo { v with name, all := [name] })
      | _, _ =>
        IO.eprintln s!"REPLAY ERROR: conflicting duplicate constant {c.name}"
        return 1

  -- Verify strict import closure across local modules
  let allMods := env.header.moduleNames.zip env.header.moduleData ++ members.toArray
  let impMap := allMods.foldl (fun mp (m, data) => mp.insert m data.imports) ({} : NameMap (Array Import))
  for (m, data) in members do
    let reachable := under impMap m
    let used := data.constants.foldl (fun s c => s.insertMany c.getUsedConstantsAsSet) ({} : NameHashSet)
    for c in used.toArray do
      let home := (env.getModuleIdxFor? c).map (env.header.modules[·.toNat]!.module)
      unless (home.toList ++ homes.getD c []).any reachable.contains do
        IO.eprintln s!"REPLAY ERROR: module {m} references {c} without transitive import"
        return 1

  discard <| Kernel.Environment.replay constants env.toKernelEnv
  IO.println s!"REPLAY_MODULES={members.length} REPLAY_CONSTANTS={constants.size} REPLAY_STATUS=PASS"
  return 0

unsafe def main (args : List String) : IO UInt32 := do
  let root := match args with
    | [r] => r.toName
    | _   => `GlvNetFwht
  runReplay root
