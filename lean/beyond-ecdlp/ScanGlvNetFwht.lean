import Lean
/-!
Standalone Lean 4.34.1 statement/axiom/opacity auditor and `claims.lock` generator/checker
for `GlvNetFwht`, modeled on `anthropics/crypto-notes/tools/lean/Scan.lean` and `check.py`.
Usage:
  lake env lean --run ScanGlvNetFwht.lean -- audit GlvNetFwht
  lake env lean --run ScanGlvNetFwht.lean -- lock-write GlvNetFwht claims.lock
  lake env lean --run ScanGlvNetFwht.lean -- lock-check GlvNetFwht claims.lock
-/
open Lean

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def isLocalMod (root m : Name) : Bool :=
  m == root || root.isPrefixOf m

def isPublicUserThm (n : Name) : Bool :=
  !n.isInternal && !((n.toString.splitOn "._").length > 1) && !(n.toString.startsWith "_")

def constModule? (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map (env.header.modules[·.toNat]!.module)

-- 128-bit dual-seed FNV-1a hex fingerprint
def fnv128Hex (s : String) : String :=
  let prime1 : UInt64 := 1099511628211
  let prime2 : UInt64 := 1099511628211
  let init1 : UInt64 := 14695981039346656037
  let init2 : UInt64 := 0x9e3779b97f4a7c15
  let bytes := s.toUTF8
  let (h1, h2) := bytes.foldl
    (fun (a, b) byte =>
      let bv := byte.toUInt64
      (((a ^^^ bv) * prime1), ((b ^^^ (bv + 0x55)) * prime2)))
    (init1, init2)
  let toHex16 (x : UInt64) : String := Id.run do
    let hex := "0123456789abcdef".toList
    let mut out := ""
    for k in [:16] do
      let shift := ((15 - k) * 4).toUInt64
      let nib := ((x >>> shift) &&& 0xF).toNat
      out := out.push (hex.getD nib '0')
    return out
  toHex16 h1 ++ toHex16 h2

structure AuditState where
  visited : NameHashSet := {}
  localModCount : Nat := 0
  sorryCount : Nat := 0
  badAxiomCount : Nat := 0
  badOpaqueUnsafeCount : Nat := 0
  badMsgs : Array String := #[]

partial def visitAudit (env : Environment) (root : Name) (cName : Name) (st : IO.Ref AuditState) : IO Unit := do
  let cur ← st.get
  if cur.visited.contains cName then return
  st.modify fun s => { s with visited := s.visited.insert cName }

  let some ci := env.find? cName | return
  let inOurs := (constModule? env cName).any (isLocalMod root)

  match ci with
  | .axiomInfo _ =>
    if cName == ``sorryAx then
      st.modify fun s => { s with
        sorryCount := s.sorryCount + 1,
        badMsgs := s.badMsgs.push s!"SORRY: reached sorryAx via local definitions" }
    else if !allowedAxioms.contains cName then
      st.modify fun s => { s with
        badAxiomCount := s.badAxiomCount + 1,
        badMsgs := s.badMsgs.push s!"BAD_AXIOM: {cName}" }
  | .opaqueInfo v =>
    if inOurs then
      st.modify fun s => { s with
        badOpaqueUnsafeCount := s.badOpaqueUnsafeCount + 1,
        badMsgs := s.badMsgs.push s!"OPAQUE: {cName}" }
    for u in v.type.getUsedConstants do visitAudit env root u st
    for u in v.value.getUsedConstants do visitAudit env root u st
  | .defnInfo v =>
    if inOurs then
      if v.safety != .safe then
        st.modify fun s => { s with
          badOpaqueUnsafeCount := s.badOpaqueUnsafeCount + 1,
          badMsgs := s.badMsgs.push s!"UNSAFE_OR_PARTIAL: {cName}" }
      if Lean.isExtern env cName then
        st.modify fun s => { s with
          badOpaqueUnsafeCount := s.badOpaqueUnsafeCount + 1,
          badMsgs := s.badMsgs.push s!"EXTERN: {cName}" }
      if (Lean.Compiler.getImplementedBy? env cName).isSome then
        st.modify fun s => { s with
          badOpaqueUnsafeCount := s.badOpaqueUnsafeCount + 1,
          badMsgs := s.badMsgs.push s!"IMPLEMENTED_BY: {cName}" }
    for u in v.type.getUsedConstants do visitAudit env root u st
    for u in v.value.getUsedConstants do visitAudit env root u st
  | .thmInfo v =>
    for u in v.type.getUsedConstants do visitAudit env root u st
    for u in v.value.getUsedConstants do visitAudit env root u st
  | _ =>
    for u in ci.type.getUsedConstants do visitAudit env root u st

def runAudit (root : Name) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := root }] {}
  let localMods := env.header.modules.filter fun m => isLocalMod root m.module
  let mut localConsts : Array Name := #[]
  let mut thmCount : Nat := 0
  for (n, ci) in env.constants.toList do
    if (constModule? env n).any (isLocalMod root) then
      localConsts := localConsts.push n
      if let .thmInfo _ := ci then
        if isPublicUserThm n then thmCount := thmCount + 1

  let st ← IO.mkRef { localModCount := localMods.size : AuditState }
  for n in localConsts do
    visitAudit env root n st

  let res ← st.get
  for msg in res.badMsgs do
    IO.eprintln msg
  let ok := res.sorryCount == 0 && res.badAxiomCount == 0 && res.badOpaqueUnsafeCount == 0 && localConsts.size > 0
  let status := if ok then "PASS" else "FAIL"
  IO.println s!"AUDIT_MODULES={localMods.size} AUDIT_DECLS={localConsts.size} AUDIT_THEOREMS={thmCount} SORRY={res.sorryCount} BAD_AXIOMS={res.badAxiomCount} BAD_OPAQUE_UNSAFE={res.badOpaqueUnsafeCount} AUDIT_STATUS={status}"
  return if ok then 0 else 1

partial def collectStmtDeps (env : Environment) (root : Name) (e : Expr) (seen : IO.Ref NameHashSet) : IO Unit := do
  for u in e.getUsedConstants do
    if (constModule? env u).any (isLocalMod root) then
      if !(← seen.get).contains u then
        seen.modify (·.insert u)
        if let some ci := env.find? u then
          collectStmtDeps env root ci.type seen
          if let .defnInfo v := ci then
            collectStmtDeps env root v.value seen

def computeClaimHashes (root : Name) : IO (Array (String × String)) := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := root }] {}
  let mut entries : Array (String × String) := #[]
  for (n, ci) in env.constants.toList do
    if (constModule? env n).any (isLocalMod root) then
      if let .thmInfo v := ci then
        if isPublicUserThm n then
          let seen ← IO.mkRef ({} : NameHashSet)
          collectStmtDeps env root v.type seen
          let depNames := ((← seen.get).toList.map (·.toString)).toArray.qsort (· < ·)
          let mut body := n.toString ++ "\n" ++ toString (repr v.type)
          for dn in depNames do
            let dName := dn.toName
            if let some dci := env.find? dName then
              let dVal := match dci with
                | .defnInfo dv => toString (repr dv.value)
                | .opaqueInfo ov => toString (repr ov.value)
                | _ => ""
              body := body ++ "\nDEP:" ++ dn ++ ":" ++ toString (repr dci.type) ++ ":" ++ dVal
          entries := entries.push (n.toString, fnv128Hex body)
  return entries.qsort (fun a b => a.1 < b.1)

def runLockWrite (root : Name) (lockPath : System.FilePath) : IO UInt32 := do
  let hashes ← computeClaimHashes root
  let content := String.intercalate "\n" (hashes.toList.map fun (k, h) => s!"{k} {h}") ++ "\n"
  IO.FS.writeFile lockPath content
  IO.println s!"LOCK_THEOREMS={hashes.size} LOCK_FILE={lockPath} LOCK_STATUS=WROTE"
  return 0

def runLockCheck (root : Name) (lockPath : System.FilePath) : IO UInt32 := do
  if !(← lockPath.pathExists) then
    IO.eprintln s!"LOCK ERROR: missing lock file {lockPath}"
    return 1
  let raw ← IO.FS.readFile lockPath
  let fileLines := (raw.splitOn "\n").filter (fun l => !l.trimAscii.toString.isEmpty)
  let mut expectedMap : Std.HashMap String String := {}
  for line in fileLines do
    let parts := line.trimAscii.toString.splitOn " "
    if parts.length != 2 then
      IO.eprintln s!"LOCK ERROR: malformed line: {line}"
      return 1
    expectedMap := expectedMap.insert parts[0]! parts[1]!

  let actual ← computeClaimHashes root
  let mut mismatches : Nat := 0
  let mut seenKeys : Std.HashMap String Bool := {}
  for (k, h) in actual do
    seenKeys := seenKeys.insert k true
    match expectedMap[k]? with
    | none =>
      mismatches := mismatches + 1
      IO.eprintln s!"LOCK MISMATCH: missing theorem in lock file: {k}"
    | some eh =>
      if eh != h then
        mismatches := mismatches + 1
        IO.eprintln s!"LOCK MISMATCH: changed hash for {k} (expected {eh}, got {h})"
  for (k, _) in expectedMap.toList do
    if !(seenKeys.contains k) then
      mismatches := mismatches + 1
      IO.eprintln s!"LOCK MISMATCH: stale theorem in lock file: {k}"

  let ok := mismatches == 0 && actual.size > 0
  let status := if ok then "PASS" else "FAIL"
  IO.println s!"LOCK_THEOREMS={actual.size} LOCK_MISMATCHES={mismatches} LOCK_STATUS={status}"
  return if ok then 0 else 1

def main (args : List String) : IO UInt32 := do
  let cleanArgs := match args with
    | "--" :: rest => rest
    | other => other
  match cleanArgs with
  | ["audit", rootStr] => runAudit rootStr.toName
  | ["lock-write", rootStr, fileStr] => runLockWrite rootStr.toName fileStr
  | ["lock-check", rootStr, fileStr] => runLockCheck rootStr.toName fileStr
  | _ =>
    IO.eprintln "Usage: ScanGlvNetFwht.lean [--] <audit ROOT | lock-write ROOT FILE | lock-check ROOT FILE>"
    return 2
