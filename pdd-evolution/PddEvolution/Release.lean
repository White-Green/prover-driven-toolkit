import PddEvolution.Atomic

namespace PddEvolution

/-- A release used as a premise is named by the digest of its immutable archive. -/
structure ArchivedRevision where
  release : String
  sha256 : String
deriving DecidableEq

/-- Part of the reviewed statement. The destination source digest is recorded
    by the enclosing archive, since a source cannot contain its own digest. -/
structure UpdateIdentity where
  before : ArchivedRevision
  intermediate : List ArchivedRevision
  after : String
  environment : String
deriving DecidableEq

/-- The reviewed application fixes the candidate language, the contract over
    that language, and the interpreter that receives the selected candidate. -/
structure UpdateInterface where
  identity : UpdateIdentity
  Program : Type u
  Obligations : Program → Prop
  execute : Program → List String → IO UInt32

/-- Include obligations that can only be stated once the new application,
    its dispatch table and archived continuations have been assembled. -/
def UpdateInterface.requiring (base : UpdateInterface)
    (extra : base.Program → Prop) : UpdateInterface :=
  {base with Obligations := fun program => base.Obligations program ∧ extra program}

/-- The compiler adds these obligations even for a project with no custom
    composition check. The proof and interpreter always receive the same program. -/
def UpdateInterface.withAtomic (base : UpdateInterface)
    (models : base.Program → AtomicFamily) : UpdateInterface :=
  base.requiring (fun p => (models p).Certified)

/-- A proof is indexed by the very program that is passed to the interpreter. -/
structure CheckedUpdate (spec : UpdateInterface) where
  program : spec.Program
  certificate : spec.Obligations program

def CheckedUpdate.run {spec : UpdateInterface} (update : CheckedUpdate spec)
    (args : List String) : IO UInt32 :=
  spec.execute update.program args

end PddEvolution
