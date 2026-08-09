namespace PddPersist

/-- The persistence operation that produced an externally observable failure. -/
inductive FailureOperation where
  | connect
  | initialize
  | execute
  | migrate
deriving DecidableEq, Repr

/--
Backend-independent failure classes used at the application boundary. A
backend may retain more detailed private diagnostics, but must select one of
these reviewed observable classes.
-/
inductive FailureKind where
  | connection
  | busy
  | constraint
  | corruptData
  | incompatibleFormat
  | codec
  | backend
deriving DecidableEq, Repr

structure Failure where
  operation : FailureOperation
  kind : FailureKind
  detail : String
deriving DecidableEq, Repr

namespace Failure

def connection (detail : String) : Failure :=
  { operation := .connect, kind := .connection, detail := detail }

def backend
    (operation : FailureOperation)
    (detail : String)
    : Failure :=
  { operation := operation, kind := .backend, detail := detail }

def IsConnectionError (failure : Failure) : Prop :=
  failure.operation = .connect ∧ failure.kind = .connection

def IsUnavailable (failure : Failure) : Prop :=
  failure.kind = .connection ∨ failure.kind = .busy

end Failure

end PddPersist
