import Std.Http

namespace App

/-- The health check needs no external effects. -/
inductive Op : Type → Type

def encode (status : Std.Http.Status) : Std.Http.Response (Option Std.Http.Status) :=
  { line := { status }, body := none }

end App
