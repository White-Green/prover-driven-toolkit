import Lake
open System Lake DSL

package pdd_crypto where
  moreLinkArgs :=
    if System.Platform.isWindows then
      #["-lbcrypt"]
    else if System.Platform.isOSX then
      #["-framework", "Security"]
    else
      #["-lcrypto"]

require pdd_core from "../pdd-core"
require LeanSha256 from git
  "https://github.com/etheorem/LeanSha256" @ "v0.1.0"
require «lean4-base64» from git
  "https://github.com/predictable-machines/lean4-base64" @
    "15d78695c5c1e2d6d2d911f5115321648edd3153"

def nativeCompiler : FilePath := run_io do
  match ← IO.getEnv "PDDCRYPTO_CC" with
  | some configured => pure (configured : FilePath)
  | none =>
      if System.Platform.isWindows then
        let candidates : List FilePath := [
          "C:/msys64/mingw64/bin/cc.exe",
          "C:/msys64/ucrt64/bin/cc.exe"
        ]
        match ← candidates.findM? (fun candidate => candidate.pathExists) with
        | some compiler => pure compiler
        | none =>
            throw <| IO.userError
              "pdd-crypto requires a MinGW C compiler; set PDDCRYPTO_CC"
      else
        pure "cc"

def compileNativeO
    (windowsWrapper : FilePath)
    (oFile srcFile : FilePath)
    (moreArgs : Array String := #[]) :
    LogIO Unit := do
  createParentDirs oFile
  let compilerArgs :=
    #["-c", "-o", oFile.toString, srcFile.toString] ++ moreArgs
  if System.Platform.isWindows then
    proc {
      cmd := "cmd.exe"
      args := #["/d", "/c", windowsWrapper.toString] ++ compilerArgs
      env := #[("PDDCRYPTO_NATIVE_CC", some nativeCompiler.toString)]
    }
  else
    proc {
      cmd := nativeCompiler.toString
      args := compilerArgs
    }

target pddcrypto.o pkg : FilePath := do
  let oFile := pkg.buildDir / "pddcrypto.o"
  let srcJob ← inputTextFile <| pkg.dir / "bindings" / "pddcrypto.c"
  let wrapperJob ← inputTextFile <| pkg.dir / "scripts" / "native-cc.cmd"
  let srcJob := srcJob.add wrapperJob
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  srcJob.mapM fun srcFile => do
    addPlatformTrace
    addTrace (← getLeanTrace)
    let artifact ← buildArtifactUnlessUpToDate oFile (ext := "o") do
      compileNativeO
        (pkg.dir / "scripts" / "native-cc.cmd")
        oFile
        srcFile
        (weakArgs ++ #["-fPIC"])
    return artifact.path

extern_lib pddcrypto pkg := do
  let objectFile ← pddcrypto.o.fetch
  buildStaticLib
    (pkg.staticLibDir / nameToStaticLib "pddcrypto")
    #[objectFile]

@[default_target]
lean_lib PddCrypto where
  needs := #[pddcrypto]

lean_exe PddCryptoRuntimeTest where
  root := `PddCrypto.RuntimeTest

@[test_driver]
script tests do
  let child ← IO.Process.spawn {
    cmd := "lake"
    args := #["exe", "PddCryptoRuntimeTest"]
  }
  child.wait
