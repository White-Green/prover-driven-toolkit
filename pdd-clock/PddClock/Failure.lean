namespace PddClock

inductive Failure where
  | unavailable (detail : String)
deriving DecidableEq, Repr

end PddClock
