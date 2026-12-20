import PddCore.StoreHandler
import PddPersist.Setup
import PddPersistSQLite.Driver.Protocol
import PddPersistSQLite.Service

namespace PddPersistSQLite

/-- Open and validate the selected store before serving. A schema upgrade is a
    separate checked command, never an implicit step of this initializer. -/
def setup {cfg : PddPersist.Config} (allowed : driver ∈ cfg.drivers)
    (filename : System.FilePath) (settings : Service.Config := {}) :
    PddPersist.Setup cfg Service.Effect :=
  .activate driver allowed (Service.Interpreter.openResult filename settings)
    Service.Interpreter.fallibleHandler

/-- Start a service with SQLite's own success, uncertain failure and
    recovery semantics. The caller supplies no interpreter or protocol. -/
def withStore {cfg : PddPersist.Config} (allowed : driver ∈ cfg.drivers)
    (filename : System.FilePath) (settings : Service.Config)
    (serve : PddCore.StoreHandler Service.storeProtocol PddPersist.Failure →
      List String → IO UInt32) : List String → IO UInt32 :=
  (setup (cfg := cfg) allowed filename settings).run fun h => serve ⟨h⟩

end PddPersistSQLite
