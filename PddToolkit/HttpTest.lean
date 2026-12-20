import PddToolkit.Http

namespace PddToolkit.HttpTest

open PddCore PddHttp PddHttpProfile.Server

private inductive Op : Type → Type where
  | read : Op Nat

private def driver : PddPersist.Driver := ⟨"counter", Op⟩
private def cfg : PddPersist.Config :=
  { state := Nat, invariant := fun _ => True, drivers := [driver] }

private def setup (openResult : IO (Except PddPersist.Failure (Except PddPersist.Failure Nat))) :
    PddPersist.Setup cfg Op :=
  .activate driver (.head _) openResult fun current =>
    { run := fun op => match op with | .read => pure current }

private abbrev Program := Unit → EffectProgram Op (Except String Nat)

private def read : Program := fun () => do
  return .ok (← EffectProgram.perform .read)

private def runtime (h : FallibleEffectHandler Op String) (program : Program) :
    RequestRuntime (Option Unit) Unit String Nat where
  handle := effectProgramHandler h program (fun _ _ => .ok ()) 0 id .ok
  unexpectedFailure := id
  failureMessage := id
  reportError _ := pure ()

private def boundary : RequestBoundary (Option Unit) Unit String Nat where
  decode _ := .ok (some (), ())
  respond _ n := .ok {status := if n == 42 then .ok else .badRequest}
  respondFailure _ f := .ok {status := if f == "unavailable" then .serviceUnavailable
                                      else .internalServerError}

private def profile : PersistentProfile cfg Op Unit (Except String Nat) String where
  fromStore f := if f.kind == .busy then "unavailable" else "storage error"
  dispatch h p := handleRequest (runtime h p) boundary
  Accepts h p raw := p = read ∧ RawServerCertificate (runtime h p) boundary
    boundary.decode boundary.respond boundary.respondFailure raw

private def app : PersistentApplication profile where
  program := read
  accepted _ := ⟨rfl, ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩⟩

-- Use the actual body stream, request classifier, effect interpreter and
-- response materialization without binding a network socket in the test.
private def simulate (store : PddPersist.Setup cfg Op) (expected : Std.Http.Status) :
    IO Unit := do
  let result ← store.run (fun handler _ => do
    let raw := app.handler handler
    let response ← Std.Async.Async.block do
      let body ← Std.Http.Body.empty
      Std.Async.ContextAsync.run (raw { line := default, body })
    unless response.line.status == expected do throw <| IO.userError "Wrong stored response"
    return 0) []
  unless result == 0 do throw <| IO.userError "Server did not start"

def check : IO Unit := do
  simulate (setup (pure (.ok (.ok 42)))) .ok
  let busy : PddPersist.Failure := ⟨.execute, .busy, "private detail"⟩
  simulate (setup (pure (.ok (.error busy)))) .serviceUnavailable
  let started ← IO.mkRef false
  let failed := setup (do
    started.set true
    return .error (.connection "private detail"))
  let result ← EntryPoint.runPersistent failed app ["invalid"]
  unless (← started.get) && result == 1 do throw <| IO.userError "Missing setup failure"

end PddToolkit.HttpTest

def main : IO Unit := PddToolkit.HttpTest.check
