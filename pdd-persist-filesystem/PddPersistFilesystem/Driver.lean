import PddPersist.Config
import PddPersistFilesystem.Basic

/-- The filesystem vocabulary can be authorized independently of SQLite.
    This package provides a formal model, not a native file interpreter. -/
def PddPersistFilesystem.driver : PddPersist.Driver :=
  ⟨"filesystem", PddPersistFilesystem.FileEffect⟩
