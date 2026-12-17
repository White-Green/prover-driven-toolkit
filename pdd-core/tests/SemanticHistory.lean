import PddCore.SemanticHistory

open PddCore.SemanticHistory

-- Each process owns its imported olean memory mappings, as in freeze/replay.
private def invoke (policy : Policy) (claims := false) : IO Lean.Json :=
  IO.FS.withTempDir fun dir => do
    let input := dir / "policy.json"
    let output := dir / "report.json"
    IO.FS.writeFile input (Lean.toJson policy).compress
    let exe := if System.Platform.isWindows then "PddSemanticHistory.exe" else "PddSemanticHistory"
    let cmd := (".lake/build/bin" : System.FilePath) / exe
    let args := if claims then #["claims", input.toString] else #[input.toString, output.toString]
    discard <| IO.Process.run {cmd := cmd.toString, args}
    if claims then return .null
    IO.ofExcept <| Lean.Json.parse (← IO.FS.readFile output)

def port (edition : String) : Contract :=
  let p := "ProtocolPort." ++ edition ++ "."
  { module := "PddCoreTestFixtures.History.Port"
    operations := [p ++ "provider"], laws := [p ++ "preserves"]
    symbols := ["ProtocolPort.Model", "ProtocolPort.Model.change", "ProtocolPort.Laws", p ++ "change"] }

def prior : Policy :=
  let m := "PddCoreTestFixtures.History.Prior"
  { modules := [m], roots := [⟨m, "PriorApplication.sound"⟩],
    statements := [⟨m, "PriorApplication.specification"⟩], contracts := [port "V1"]
    foundationModules := ["PddCore.Effect"] }

def expectRejected (policy : Policy) (reason : String) : IO Unit := do
  try discard <| invoke policy
  catch e =>
    if e.toString.contains reason then return
    throw <| IO.userError s!"unexpected audit failure, expected '{reason}': {e}"
  throw <| IO.userError s!"invalid history passed semantic audit (expected '{reason}')"

private def editionAudit (mod : String) (failure : Option String := none) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let input := dir / "edition.json"
    let payload := Lean.Json.mkObj [("edition", .str "PddCoreTestFixtures"),
      ("modules", Lean.toJson [mod]), ("rules", .arr #[])]
    IO.FS.writeFile input payload.compress
    let exe := if System.Platform.isWindows then "PddSemanticHistory.exe" else "PddSemanticHistory"
    let out ← IO.Process.output {
      cmd := ((".lake/build/bin" : System.FilePath) / exe).toString
      args := #["edition", input.toString] }
    if let some expected := failure then
      unless out.exitCode != 0 && out.stderr.contains expected do
        throw <| IO.userError s!"expected edition rejection '{expected}': {out.stderr}"
    else unless out.exitCode == 0 do throw <| IO.userError out.stderr

def testSemanticHistory : IO Unit := do
  editionAudit "PddCoreTestFixtures.History.Prior"
  editionAudit "PddCoreTestFixtures.TrustAuditFixture" (some "raw axiom")
  editionAudit "PddCoreTestFixtures.TrustAuditClean" (some "admitted term")
  let minimal ← IO.ofExcept <| Lean.Json.parse "{\"modules\":[\"Example\"],\"roots\":[]}"
  let cfg : Policy ← IO.ofExcept <| Lean.fromJson? minimal
  unless cfg.contracts.isEmpty && cfg.statements.isEmpty && cfg.foundationModules.isEmpty &&
      cfg.historicalModules.isEmpty do throw <| IO.userError "optional history fields should default to []"
  let report ← invoke prior
  let used ← IO.ofExcept <| report.getObjVal? "foundationTerms"
  unless (used.getObjVal? "PddCore.EffectProgram.perform").isOk &&
      (used.getObjVal? "PddCore.EffectProgram.hoist").isOk == false do
    throw <| IO.userError "only used shared kernel definitions should be fingerprinted"
  let priorModule := prior.modules.head!
  let closed : Entry := ⟨priorModule, "PriorApplication.reflexiveClaim"⟩
  let external := "PddCoreTestFixtures.History.ClaimSet"
  let predicate : ClaimSource := ⟨⟨priorModule, "PriorApplication.specification"⟩, external, "ProtocolClaims.ordered"⟩
  let theoremClaim : ClaimSource := ⟨closed, external, "ProtocolClaims.reflexive"⟩
  let withClaims := {prior with
    statements := prior.statements ++ [closed]
    statementSources := [predicate, theoremClaim]}
  discard <| invoke withClaims true
  let mismatch ← try
    discard <| invoke {withClaims with statementSources := [{theoremClaim with source := "ProtocolClaims.different"}]} true
    pure false
  catch e => pure (e.toString.contains "differs from source claim")
  unless mismatch do throw <| IO.userError "a changed external proposition must be rejected"
  let m := "PddCoreTestFixtures.History.Current"
  let current : Policy := {
    modules := [m], roots := [⟨m, "NextApplication.sound"⟩]
    contracts := [port "V2"], historicalModules := prior.modules }
  discard <| invoke current
  let privateUse := "PddCoreTestFixtures.History.PrivateUse"
  expectRejected {current with modules := [privateUse], roots := [⟨privateUse, "InvalidApplication.privateUse"⟩]}
    "internal historical declaration"
  expectRejected {current with historicalModules := []} "PddCoreTestFixtures.History.Prior"
  let hole := "PddCoreTestFixtures.TrustAuditClean"
  expectRejected {modules := [hole], roots := [⟨hole, hole ++ ".validCertificate"⟩]} "sorryAx"
  let overridden := "PddCoreTestFixtures.History.NativeOverride"
  expectRejected {modules := [overridden], roots := [⟨overridden, "InvalidApplication.entry"⟩]}
    "native implementation override"
  let leak := "PddCoreTestFixtures.History.Leak"
  -- An unused private definition is still present in a copied module.
  let invalid := { prior with
    modules := [leak], roots := [⟨leak, "InvalidApplication.ok"⟩], statements := [] }
  expectRejected invalid "ProtocolPort.privateLayout"
  let c := port "V1"
  expectRejected {prior with contracts := [{c with laws := ["ProtocolPort.V2.preserves"]}]}
    "not about a declared opaque operation"
  expectRejected {prior with contracts := [{c with laws := ["ProtocolPort.generic"]}]}
    "not about a declared opaque operation"
  expectRejected {prior with contracts := [{c with symbols := c.symbols ++ ["ProtocolPort.transparentLeak"]}]}
    "ProtocolPort.privateLayout"
  let reducible := { c with
    operations := ["ProtocolPort.V1.change"], symbols := c.symbols.erase "ProtocolPort.V1.change" }
  expectRejected {prior with contracts := [reducible]} "must be opaque"
  expectRejected {prior with statements := prior.roots} "must define a proposition"
  IO.println "Checked old proof reuse, edition-specific opaque laws, expanded claims and forbidden dependencies."

#eval testSemanticHistory
