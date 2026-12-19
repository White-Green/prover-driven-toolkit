import PddPersist.Setup
import PddPersistSQLite.Service

namespace PddPersistSQLite

/-- Open and validate the selected store before serving. A schema upgrade is a
    separate checked command, never an implicit step of this initializer. -/
def setup {cfg : PddPersist.Config} (allowed : driver ∈ cfg.drivers)
    (filename : System.FilePath) (settings : Service.Config := {}) :
    PddPersist.Setup cfg Service.Effect :=
  .activate driver allowed (Service.Interpreter.openResult filename settings)
    Service.Interpreter.fallibleHandler

end PddPersistSQLite
