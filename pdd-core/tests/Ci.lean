import PddCore.Ci

open Lean System PddCore.Archive PddCore.Ci

private def rejects (what : String) (action : IO α) : IO Unit := do
  ensure (!(← action.toBaseIO).isOk) s!"CI accepted {what}"

private def suite (root : FilePath) : IO Unit := do
  let git := Commit.git root
  let put := fun path (text : String) => Commit.put root path text.toUTF8
  let commit := fun (msg : String) => do
    discard <| git #["add", "."]
    discard <| git #["commit", "-qm", msg]
    Commit.resolve root "HEAD"
  let editable := ["LLMGenerated/Impl.lean", "LLMGenerated/Proof.lean"]
  discard <| git #["init", "-q", "-b", "main"]
  for (k, v) in [("user.name", "PDD test"), ("user.email", "test@example.invalid"),
      ("commit.gpgSign", "false"), ("core.autocrlf", "false")] do
    discard <| git #["config", k, v]
  for path in ["lakefile.lean", "lean-toolchain", "lake-manifest.json"] ++ editable do
    put path "initial\n"
  let base ← commit "release base"
  put "Spec/Spec.lean" "approved\n"
  let spec ← commit "approved specification"
  let flags := ["--app", root.toString, "--base", base, "--candidate", spec]
  let mainPR ← gitRequest (["spec", "--git"] ++ flags)
  ensure (mainPR.scope == .spec && mainPR.policy == .directory "LLMGenerated") "unexpected defaults"
  checkGit mainPR
  let history ← gitRequest (["release", "--git", "--spec", spec, "--history"] ++ flags)
  ensure (history.policy == .history && history.scope == .release spec) "history policy mismatch"
  rejects "missing --git" (gitRequest ("spec" :: flags))
  rejects "unknown command" (gitRequest (["push", "--git"] ++ flags))
  rejects "missing specification" (gitRequest (["release", "--git"] ++ flags))
  rejects "specification override on main" (gitRequest (["spec", "--git", "--spec", spec] ++ flags))
  rejects "conflicting policies" (gitRequest
    (["spec", "--git", "--editable-dir", "Custom", "--history"] ++ flags))
  rejects "repeated --history" (gitRequest (["spec", "--git", "--history", "--history"] ++ flags))
  rejects "a file allowlist" (gitRequest (["spec", "--git", "--editable", "x.lean"] ++ flags))
  for path in ["", ".git", "lakefile.lean", "Dir/Impl", "../Other"] do
    rejects s!"a non-directory edit policy {path}" (checkGit {mainPR with policy := .directory path})
  let custom ← gitRequest (["spec", "--git", "--editable-dir", "Spec"] ++ flags)
  rejects "a spec PR changing the configured implementation directory" (checkGit custom)

  -- A later spec must not change the trusted caller's selected release input.
  put "Spec/Spec.lean" "next\n"
  let next ← commit "later specification"
  discard <| git #["update-ref", "refs/remotes/origin/main", next]
  rejects "a different checkout" (checkGit mainPR)
  discard <| git #["checkout", "-qb", "implementation", base]
  put "Spec/Spec.lean" "approved\n"
  for path in editable do put path "updated\n"
  put "LLMGenerated/Proof/Extra.lean" "extra\n"
  let head ← commit "implement approved specification"
  let releasePR ← gitRequest ["release", "--git", "--app", root.toString, "--base", base,
    "--spec", spec, "--candidate", head]
  checkGit releasePR
  rejects "implementation changes on main" (checkGit {releasePR with scope := .spec})
  rejects "a symbolic specification" (checkGit {releasePR with scope := .release "HEAD"})
  rejects "a base outside candidate history" (checkGit {releasePR with base := next})
  rejects "a different approved specification" (checkGit {releasePR with scope := .release next})
  rejects "a source created by the verifier"
    (checkGit releasePR (put "Entrypoint/Http.lean" "unapproved\n"))
  rejects "an untracked source" (checkGit releasePR)
  let changed ← commit "change the trusted entry point"
  rejects "a change outside the approved directory" (checkGit {releasePR with candidate := changed})
  discard <| git #["checkout", "-qb", "non-lean", head]
  put "LLMGenerated/Proof/other.json" "{}\n"
  let extra ← commit "change a non-Lean file"
  rejects "a non-Lean edit" (checkGit {releasePR with candidate := extra})
  discard <| git #["checkout", "-qb", "registered", head]
  put "release.config.json" "{}\n"
  let registered ← commit "register history"
  rejects "skipped release history" (checkGit {mainPR with candidate := registered, base := head})

def main : IO Unit := do
  PddCore.ReleasePreparation.withWorkspace (← IO.FS.realPath ".") suite
  IO.println "verified explicit CI requests and approved Git trees"
