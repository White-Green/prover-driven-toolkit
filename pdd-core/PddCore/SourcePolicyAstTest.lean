import PddCore.SourcePolicy

namespace PddCore.SourcePolicyAstTest

def run : IO UInt32 := do
  let cases : List (String × String × Bool) := [
    ("escaped declaration name", "def «partial» : Nat := 1", true),
    ("ordinary interpolation", "def text := s!\"answer: {1 + 2}\"", true),
    ("interpolated proof", "def text := s!\"{(by sorry : Nat)}\"", false),
    ("invalid command", "def broken :", false),
    ("comments and literals", "/-- IO sorry unsafe -/\ndef text := \"IO sorry unsafe\"", true),
    ("root-qualified capability", "def action := _root_.IO.println \"hello\"", false),
    ("declaration elaborator registration",
      "@[command_elab X] def callback := 1", false),
    ("standalone elaborator registration", "attribute [local term_elab X] callback", false),
    ("compiler rewrite registration", "attribute [csimp] replacement", false),
    ("safe theorem attribute", "@[simp] theorem fact : True := by trivial", true),
    ("foreign-code attribute", "@[extern \"native\"] def action := 0", false)
  ]
  let mut ok := true
  for (label, source, expected) in cases do
    let actual ← checkForbiddenSyntaxContent defaultForbiddenSyntaxSymbols "Test.lean" source false
    if actual != expected then
      IO.eprintln s!"AST policy regression failed: {label}: expected {expected}, got {actual}"
      ok := false
  let proofForbidden := defaultForbiddenSyntaxSymbols.filter (· != "set_option")
  for (label, source, expected) in [
    ("proof resource option", "set_option maxHeartbeats 100000\ntheorem fact : True := by trivial", true),
    ("local proof resource option", "theorem fact : True := by set_option maxRecDepth 10000 in trivial", true),
    ("kernel-check option", "set_option debug.skipKernelTC true\ntheorem fact : True := by trivial", false),
    ("local kernel-check option", "theorem fact : True := by set_option debug.skipKernelTC true in trivial", false),
    ("metaprogram tactic", "theorem fact : True := by run_tac pure ()\n                                  trivial", false),
    ("metaprogram command", "run_elab pure ()", false),
    ("meta command alias", "run_meta pure ()", false),
    ("metaprogram term", "def n : Nat := by_elab return Lean.mkNatLit 0", false)
  ] do
    let actual ← checkForbiddenSyntaxContent proofForbidden "Proof.lean" source false
    if actual != expected then
      IO.eprintln s!"proof syntax regression failed: {label}: expected {expected}, got {actual}"
      ok := false
  let header ← parseLeanImports "Custom.lean" "import Reviewed.Dsl\ncustom_reviewed_command payload\n"
  match header with
  | .ok imports =>
      if imports != ["Reviewed.Dsl"] then ok := false
  | .error _ => ok := false
  let reviewed ← checkForbiddenSyntaxContent defaultForbiddenSyntaxSymbols
    "Custom.lean" "custom_reviewed_command payload\n" false true true
  if !reviewed then
    IO.eprintln "reviewed custom syntax was rejected"
    ok := false
  if ok then IO.println "pdd-core AST policy regressions passed"
  return if ok then 0 else 1

end PddCore.SourcePolicyAstTest

def main : IO UInt32 := PddCore.SourcePolicyAstTest.run
