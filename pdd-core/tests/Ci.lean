import PddCore.Ci

open Lean System PddCore.Archive PddCore.Ci

private def rejects (what : String) (action : IO α) : IO Unit := do
  ensure (!(← action.toBaseIO).isOk) s!"CI accepted {what}"

private def pr (branch base head : String) (repo := "x/y") : Json :=
  Json.mkObj [("pull_request", Json.mkObj [
    ("base", Json.mkObj [("ref", .str branch), ("sha", .str base)]),
    ("head", Json.mkObj [("sha", .str head), ("repo", Json.mkObj [("full_name", .str repo)])])])]

private def suite (root : FilePath) : IO Unit := do
  let git := Commit.git root
  let put := fun path (text : String) => Commit.put root path text.toUTF8
  let commit := fun (msg : String) => do
    discard <| git #["add", "."]
    discard <| git #["commit", "-qm", msg]
    Commit.resolve root "HEAD"
  let editable := ["App/Impl.lean", "App/Proof.lean"]
  let check := fun target => checkTree root target editable
  discard <| git #["init", "-q", "-b", "main"]
  for (k, v) in [("user.name", "PDD test"), ("user.email", "test@example.invalid"),
      ("commit.gpgSign", "false"), ("core.autocrlf", "false")] do
    discard <| git #["config", k, v]
  for path in ["lakefile.lean", "lean-toolchain", "lake-manifest.json"] ++ editable do
    put path "initial\n"
  let base ← commit "release base"
  put "App/Spec.lean" "approved\n"
  let spec ← commit "approved specification"
  let mainPR ← githubTarget "pull_request" "x/y" spec (pr "main" base base)
  ensure (mainPR == ⟨.spec, base, spec⟩) "main PR did not select the prospective merge"
  check mainPR
  checkDirectory root mainPR none "LLMGenerated"
  rejects "a spec PR changing the implementation directory" (checkDirectory root mainPR none "App")
  rejects "a missing specification hash" (gitRequest .release ["--base", base, "--candidate", spec])
  rejects "conflicting policies" (gitRequest .spec
    ["--base", base, "--candidate", spec, "--editable-dir", "App", "--history"])
  rejects "a fork PR" (githubTarget "pull_request" "x/y" spec (pr "main" base base "fork/y"))
  rejects "an unrelated branch" (githubTarget "pull_request" "x/y" spec (pr "other" base spec))
  rejects "an empty edit list" (checkTree root mainPR [])
  rejects "a build script as an editable file" (checkTree root mainPR ["lakefile.lean"])

  -- The request still points to the approved spec when main has moved on.
  put "App/Spec.lean" "next\n"
  let next ← commit "later specification"
  discard <| git #["update-ref", "refs/remotes/origin/main", next]
  rejects "a different checkout" (check mainPR)
  discard <| git #["checkout", "-qb", "implementation", base]
  put "App/Spec.lean" "approved\n"
  for path in editable do put path "updated\n"
  let head ← commit "implement approved specification"
  let releasePR ← githubTarget "pull_request" "x/y" next (pr "release" base head)
  ensure (releasePR == ⟨.release, base, head⟩) "release PR did not select its head"
  rejects "implementation changes on main" (check ⟨.spec, base, head⟩)
  rejects "a release without an approved request" (check releasePR)
  let input ← gitRequest .release ["--base", base, "--spec", spec, "--candidate", head, "--editable-dir", "App"]
  ensure (input.target == releasePR && input.editableDirectory == some "App") "Git flag mismatch"
  checkDirectory root releasePR input.spec "App"
  rejects "a short specification SHA" (checkDirectory root releasePR (some "HEAD") "App")
  rejects "a release changing protected sources" (checkDirectory root releasePR input.spec "LLMGenerated")
  let request := "refs/tags/pdd/request/" ++ base
  discard <| git #["update-ref", request, head]
  rejects "a request outside main" (check releasePR)
  discard <| git #["-c", "tag.gpgSign=false", "tag", "-a", "-m", "annotated", "annotation", spec]
  discard <| git #["update-ref", request, "refs/tags/annotation"]
  rejects "an annotated tag" (check releasePR)
  discard <| git #["update-ref", request, spec]
  check releasePR
  rejects "a base outside the candidate history" (check ⟨.spec, next, head⟩)

  let push := Json.mkObj [("ref", "refs/heads/release"), ("before", .str base), ("after", .str head)]
  let pushed ← githubTarget "push" "x/y" head push
  ensure (pushed == releasePR) "push did not select the previous and current release tips"
  rejects "a mismatched push" (githubTarget "push" "x/y" next push)
  put "App/Service.lean" "unapproved\n"
  rejects "an untracked source" (check pushed)
  let changed ← commit "change the trusted entry point"
  rejects "a change outside the approved edit list" (check ⟨.release, base, changed⟩)

def main : IO Unit := do
  PddCore.ReleasePreparation.withWorkspace (← IO.FS.realPath ".") suite
  IO.println "verified CI event selection and approved Git trees"
