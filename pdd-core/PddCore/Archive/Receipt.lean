import PddArchiveSystem
import PddCore.Archive.Path

namespace PddCore.Archive.Receipt
open System

/-- Make a closed file or its parent directory durable before reporting success. -/
def syncPath (path : String) (directory : Bool) : IO Unit := do
  PddArchiveSystem.sync (← ioPath path) directory

/-- Publish the completed file without replacing a competing writer's result. -/
def publishFile (source destination : String) : IO Unit := do
  PddArchiveSystem.publish (← ioPath source) (← ioPath destination)

end PddCore.Archive.Receipt
