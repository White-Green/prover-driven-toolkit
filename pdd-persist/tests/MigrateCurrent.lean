import ReleaseHistory.E_current.App.Archives

namespace ReleaseHistory.E_current.App
open PddPersist ReleaseHistory.E_old.App

def readNew (delta : Nat) : Image → Nat
  | .before n => n + delta
  | .after n => n

def observe (n : state.B.SurfaceState) (data : Image) := n = readNew 1 data

def driver : Deployment.Release where
  Input := Unit
  Output := fun _ => Unit
  Op := Id
  run := fun _ => .call () .pure

end ReleaseHistory.E_current.App
