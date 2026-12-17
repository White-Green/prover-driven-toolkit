import PddCore.Archive.Common

namespace PddCore.Archive

structure Args where
  positional : Array String := #[]
  options : List (String × List String) := []

/-- The option table gives the arity, including zero for flags and two for
named binaries. Preserve repeated options such as --parent in command order. -/
def Args.parse (syntaxTable : List (String × Nat)) (args : List String) : IO Args := do
  let mut remaining := args
  let mut parsed : Args := {}
  while !remaining.isEmpty do
    let arg := remaining.head!
    remaining := remaining.tail!
    if arg.startsWith "--" then
      let some n := syntaxTable.lookup arg | throw (IO.userError s!"unknown option: {arg}")
      let values := remaining.take n
      ensure (values.length == n && !values.any (·.startsWith "--")) s!"missing value for {arg}"
      parsed := { parsed with options := parsed.options ++ [(arg, values)] }
      remaining := remaining.drop n
    else
      parsed := { parsed with positional := parsed.positional.push arg }
  return parsed

def Args.many (a : Args) (key : String) : List String :=
  a.options.flatMap fun (k, vs) => if k == key then vs else []

def Args.optional (a : Args) (key : String) : IO (Option String) := do
  match a.many key with
  | [] => return none
  | [v] => return some v
  | _ => throw (IO.userError s!"duplicate {key}")

def Args.required (a : Args) (key : String) : IO String := do
  let some v ← a.optional key | throw (IO.userError s!"missing required option: {key}")
  return v

end PddCore.Archive
