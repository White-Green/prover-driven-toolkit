import Lean
import PddCore.Basic

namespace PddCore

open Lean

structure SourceToken where
  text : String
  identifier? : Option Name
deriving Inhabited, Repr

structure ParsedLeanSource where
  imports : List String
  tokens : List SourceToken

def defaultForbiddenSyntaxSymbols : List String := [
  "sorry",
  "admit",
  "axiom",
  "constant",
  "private",
  "protected",
  "partial",
  "noncomputable",
  "unsafe",
  "IO",
  "EIO",
  "BaseIO",
  "Task",
  "dbg_trace",
  "dbgTrace",
  "panic!",
  "panic",
  "throw",
  "throwError",
  "set_option",
  "opaque",
  "extern",
  "implemented_by",
  "#eval",
  "run_cmd",
  "elab",
  "macro",
  "syntax",
  "initialize",
  "builtin_initialize"
]

private partial def parseCommandsRecovering
    (inputContext : Parser.InputContext)
    (env : Environment)
    (state : Parser.ModuleParserState)
    (messages : MessageLog)
    : IO (Except String Unit) := do
  let (command, nextState, nextMessages) :=
    Parser.parseCommand inputContext { env, options := {} } state messages
  if command.getKind == ``Parser.Command.eoi then
    pure (.ok ())
  else if nextState.pos.byteIdx <= state.pos.byteIdx then
    pure (.error "Lean command parser did not make progress")
  else
    parseCommandsRecovering inputContext env nextState nextMessages

private partial def tokenText (token : Syntax) : String :=
  match token with
  | .ident _ _ name _ => name.toString
  | .atom _ value => value
  | .node _ _ children =>
      match children.toList with
      | child :: _ => tokenText child
      | [] => token.getKind.toString
  | .missing => ""

private def sourceToken
    (token : Syntax) : SourceToken :=
  {
    text := tokenText token
    identifier? := if token.isIdent then some token.getId else none
  }

private partial def lexSourceTokens
    (inputContext : Parser.InputContext)
    (env : Environment)
    (state : Parser.ParserState)
    (tokens : Array SourceToken)
    : IO (Array SourceToken) := do
  if inputContext.atEnd state.pos then
    pure tokens
  else
    let docCommentParser :=
      Parser.andthenFn Parser.whitespace Parser.Command.plainDocComment.fn
    let docCommentState :=
      docCommentParser.run inputContext { env, options := {} }
        (Parser.getTokenTable env) state
    if docCommentState.errorMsg.isNone &&
        docCommentState.pos.byteIdx > state.pos.byteIdx then
      let cleanState : Parser.ParserState := {
        docCommentState with
        stxStack := .empty
        lhsPrec := 0
        errorMsg := none
        recoveredErrors := #[]
      }
      lexSourceTokens inputContext env cleanState tokens
    else
      let parser := Parser.andthenFn Parser.whitespace (Parser.tokenFn [])
      let nextState :=
        parser.run inputContext { env, options := {} }
          (Parser.getTokenTable env) state
      if nextState.errorMsg.isNone && !nextState.stxStack.isEmpty
          && nextState.pos.byteIdx > state.pos.byteIdx then
        let token := nextState.stxStack.back
        let cleanState : Parser.ParserState := {
          nextState with
          stxStack := .empty
          lhsPrec := 0
          errorMsg := none
          recoveredErrors := #[]
        }
        lexSourceTokens inputContext env cleanState
          (tokens.push (sourceToken token))
      else
        let errorPosition :=
          if nextState.pos.byteIdx > state.pos.byteIdx then
            nextState.pos
          else
            state.pos
        if inputContext.atEnd errorPosition then
          pure tokens
        else
          let nextPosition := inputContext.next errorPosition
          let raw := (inputContext.substring errorPosition nextPosition).toString
          let cleanState : Parser.ParserState := {
            state with
            pos := nextPosition
            stxStack := .empty
            lhsPrec := 0
            errorMsg := none
            recoveredErrors := #[]
          }
          lexSourceTokens inputContext env cleanState
            (tokens.push {
              text := raw
              identifier? := none
            })

def parseLeanSource (path content : String) : IO (Except String ParsedLeanSource) := do
  let inputContext := Parser.mkInputContext content path
  let (header, parserState, messages) ← Parser.parseHeader inputContext
  if messages.hasErrors then
    return .error s!"{path} has an invalid Lean module header"
  let env ← Lean.mkEmptyEnvironment
  match ← parseCommandsRecovering inputContext env parserState messages with
  | .error message => pure (.error s!"{path}: {message}")
  | .ok () =>
      let tokenState : Parser.ParserState := {
        cache := Parser.initCacheForInput inputContext.inputString
      }
      let tokens ← lexSourceTokens inputContext env tokenState #[]
      let explicitImports := (Lean.Elab.HeaderSyntax.imports header false).toList
      pure <| .ok {
        imports := explicitImports.map (·.module.toString)
        tokens := tokens.toList
      }

private def forbiddenIdentifierMatches (forbidden : String) (name : Name) : Bool :=
  let rendered := name.toString
  rendered == forbidden
    || (rendered.splitOn ".").head? == some forbidden

def forbiddenSyntaxSymbolsIn
    (forbidden : List String)
    (tokens : List SourceToken) : List String :=
  let direct := tokens.filterMap fun token =>
    match token.identifier? with
    | some name => forbidden.find? fun symbol => forbiddenIdentifierMatches symbol name
    | none => forbidden.find? fun symbol => symbol == token.text
  let composites := (tokens.zip (tokens.drop 1)).filterMap fun (left, right) =>
    let combined := left.text ++ right.text
    if forbidden.contains combined then some combined else none
  (direct ++ composites).foldl
    (fun found symbol => if found.contains symbol then found else found ++ [symbol]) []

def checkForbiddenSyntaxContent
    (forbidden : List String)
    (path content : String)
    (emit : Bool) : IO Bool := do
  match ← parseLeanSource path content with
  | .error message =>
      if emit then IO.println s!"policy violation: {message}"
      pure false
  | .ok source =>
      let violations := forbiddenSyntaxSymbolsIn forbidden source.tokens
      for symbol in violations do
        if emit then
          IO.println s!"policy violation: {path} contains forbidden Lean syntax `{symbol}`"
      pure violations.isEmpty

def checkForbiddenSyntax
    (forbidden : List String)
    (path : String) : IO Bool := do
  let content ← IO.FS.readFile path
  checkForbiddenSyntaxContent forbidden path content true

end PddCore
