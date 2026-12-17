import Lean
import PddCore.Basic

namespace PddCore

open Lean

structure ParsedLeanSource where
  imports : List String
  commands : Array Syntax

def defaultForbiddenSyntaxSymbols : List String := [
  "sorry", "admit", "axiom", "constant", "private", "protected",
  "partial", "noncomputable", "unsafe", "IO", "EIO", "BaseIO", "Task",
  "dbg_trace", "dbgTrace", "panic!", "panic", "throw", "throwError",
  "set_option", "opaque", "extern", "implemented_by", "#eval", "run_cmd", "run_tac", "run_elab",
  "run_meta", "by_elab",
  "elab", "macro", "syntax", "initialize", "builtin_initialize"
]

/-- Header parsing never loads or elaborates the modules being inspected. -/
def parseLeanImports (path content : String) : IO (Except String (List String)) := do
  let inputContext := Parser.mkInputContext content path
  let (header, _, messages) ← Parser.parseHeader inputContext
  if messages.hasErrors then
    return .error s!"{path} has an invalid Lean module header"
  return .ok ((Lean.Elab.HeaderSyntax.imports header false).toList.map (·.module.toString))

private initialize parserEnvironments : IO.Ref (List (List Name × Environment)) ← IO.mkRef []

private unsafe def loadStandardParserEnvironmentImpl (reviewedSyntaxModules : List Name)
    : IO Environment := do
  Lean.initSearchPath (← Lean.findSysroot)
  Lean.enableInitializersExecution
  let imports := #[{ module := `Lean }, { module := `Std }] ++
    reviewedSyntaxModules.toArray.map (fun moduleName => { module := moduleName : Lean.Import })
  Lean.importModules imports {}
    (leakEnv := true) (loadExts := true)

/-- Initialization is restricted to standard and explicitly reviewed toolkit modules. -/
@[implemented_by loadStandardParserEnvironmentImpl]
private def loadStandardParserEnvironment (_reviewedSyntaxModules : List Name) : IO Environment :=
  throw <| IO.userError "standard parser initialization requires the executable runtime"

/--
Use the pinned standard grammar and explicitly reviewed toolkit syntax modules.
An empty environment lacks those parsers. In particular, never initialize parser
extensions from the source's imports before applying the ownership policy.
-/
private def sourceParserEnvironment (reviewedSyntaxModules : List Name) : IO Environment := do
  if let some (_, env) := (← parserEnvironments.get).find? (·.1 == reviewedSyntaxModules) then
    return env
  let env ← loadStandardParserEnvironment reviewedSyntaxModules
  parserEnvironments.modify ((reviewedSyntaxModules, env) :: ·)
  return env

private partial def parseSourceCommands
    (inputContext : Parser.InputContext) (env : Environment)
    (state : Parser.ModuleParserState) (messages : MessageLog)
    (allowCustomSyntax : Bool) (commands : Array Syntax := #[])
    : IO (Except String (Array Syntax)) := do
  let (command, nextState, nextMessages) :=
    Parser.parseCommand inputContext { env, options := {} } state messages
  if nextMessages.hasErrors && !allowCustomSyntax then
    let errors ← nextMessages.toList.mapM (·.toString)
    return .error (String.intercalate "\n" errors)
  if command.getKind == ``Parser.Command.eoi then
    return .ok commands
  if nextState.pos.byteIdx <= state.pos.byteIdx then
    return .error "Lean command parser did not make progress"
  parseSourceCommands inputContext env nextState nextMessages allowCustomSyntax
    (commands.push command)

def parseLeanSource (path content : String) (allowCustomSyntax : Bool := false)
    (reviewedSyntaxModules : List Name := [])
    : IO (Except String ParsedLeanSource) := do
  let inputContext := Parser.mkInputContext content path
  let (header, parserState, messages) ← Parser.parseHeader inputContext
  if messages.hasErrors then
    return .error s!"{path} has an invalid Lean module header"
  let env ← sourceParserEnvironment reviewedSyntaxModules
  match ← parseSourceCommands inputContext env parserState messages allowCustomSyntax with
  | .error message => return .error s!"{path}: {message}"
  | .ok commands =>
      return .ok {
        imports := (Lean.Elab.HeaderSyntax.imports header false).toList.map (·.module.toString)
        commands
      }

private def forbiddenIdentifierSymbols : List String :=
  ["IO", "EIO", "BaseIO", "Task", "dbgTrace", "panic", "throw", "throwError"]

private def forbiddenIdentifierMatches (forbidden : String) (name : Name) : Bool :=
  let components := name.components
  let components := if components.head? == some `_root_ then components.drop 1 else components
  components.head? == some (Name.mkSimple forbidden)

/-- These attributes install executable elaboration, parser, or compiler hooks. -/
def metaprogramRegistrationAttributes : List String := [
  "command_elab", "term_elab", "tactic", "macro", "builtin_command_elab",
  "builtin_term_elab", "builtin_tactic", "builtin_macro", "app_unexpander",
  "delab", "builtin_delab", "simproc", "dsimproc", "builtin_simproc",
  "builtin_dsimproc", "builtin_simproc_decl", "builtin_dsimproc_decl",
  "builtin_command_parser", "builtin_term_parser", "builtin_tactic_parser",
  "command_parser", "term_parser", "tactic_parser", "attr_parser",
  "builtin_attr_parser", "run_builtin_parser_attribute_hooks", "init",
  "builtin_init", "try_tactic", "builtin_try_tactic", "csimp", "extern", "implemented_by"
]

/-- Proofs may tune resource limits, but may not disable kernel or compiler checks. -/
def proofResourceOptions : List Name :=
  [`maxHeartbeats, `maxRecDepth, `synthInstance.maxHeartbeats]

private partial def firstSyntaxWord (stx : Syntax) : Option String :=
  match stx with
  | .atom _ value => some value
  | .ident _ _ name _ => some name.toString
  | .node _ _ children => children.toList.findSome? firstSyntaxWord
  | .missing => none

/--
Inspect syntax nodes, not a second tokenization of the source. Literal text and
documentation are data; interpolation's expression children are still visited.
Identifiers named `«partial»` are distinct from the `partial` modifier.
-/
private partial def syntaxViolations
    (forbidden : List String) (allowMetaAttributes : Bool) (stx : Syntax)
    : List String :=
  match stx with
  | .missing => []
  | .ident _ _ name _ =>
      forbidden.filter fun symbol =>
        forbiddenIdentifierSymbols.contains symbol && forbiddenIdentifierMatches symbol name
  | .atom _ value => if forbidden.contains value then [value] else []
  | .node _ kind children =>
      if kind == strLitKind || kind == charLitKind ||
          kind == ``Parser.Command.docComment || kind == ``Parser.Command.moduleDoc ||
          kind == ``Parser.Term.quotedName then
        []
      else
        let optionViolation :=
          if !allowMetaAttributes && stx[0].isAtom && stx[0].getAtomVal == "set_option" &&
              !proofResourceOptions.contains stx[1].getId then
            [s!"set_option {stx[1].getId}"]
          else []
        let attributeViolation :=
          if kind == ``Parser.Term.attrInstance then
            match firstSyntaxWord stx[1] with
            | some name =>
                if forbidden.contains name ||
                    (!allowMetaAttributes && metaprogramRegistrationAttributes.contains name) then
                  [name]
                else []
            | none => []
          else []
        optionViolation ++ attributeViolation ++
          children.toList.flatMap (syntaxViolations forbidden allowMetaAttributes)

def forbiddenSyntaxIn (forbidden : List String) (commands : Array Syntax)
    (allowMetaAttributes : Bool := false) : List String :=
  (commands.toList.flatMap (syntaxViolations forbidden allowMetaAttributes)).eraseDups

def checkForbiddenSyntaxContent
    (forbidden : List String) (path content : String) (emit : Bool)
    (allowMetaAttributes : Bool := false) (allowCustomSyntax : Bool := false)
    (reviewedSyntaxModules : List Name := []) : IO Bool := do
  match ← parseLeanSource path content allowCustomSyntax reviewedSyntaxModules with
  | .error message =>
      if emit then IO.println s!"policy violation: {message}"
      pure false
  | .ok source =>
      let violations := forbiddenSyntaxIn forbidden source.commands allowMetaAttributes
      for symbol in violations do
        if emit then
          IO.println s!"policy violation: {path} contains forbidden Lean syntax `{symbol}`"
      pure violations.isEmpty

def checkForbiddenSyntax
    (forbidden : List String) (path : String)
    (allowMetaAttributes : Bool := false) (allowCustomSyntax : Bool := false)
    (reviewedSyntaxModules : List Name := []) : IO Bool := do
  let content ← IO.FS.readFile path
  checkForbiddenSyntaxContent forbidden path content true allowMetaAttributes allowCustomSyntax
    reviewedSyntaxModules

end PddCore
