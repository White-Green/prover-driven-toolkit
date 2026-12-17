import PddCoreTestFixtures.History.Port
import PddCore.Effect

namespace PriorApplication

def specification (old new : Nat) : Prop := old ≤ new
def drive := ProtocolPort.V1.change

def command (operation : op Nat) : PddCore.EffectProgram op Nat :=
  .perform operation

def recover : Nat → Nat
  | 0 => 0
  | n + 1 => n

def reflexiveClaim : Prop := ∀ n : Nat, n ≤ n

theorem sound (n : Nat) : specification n (drive n) := ProtocolPort.V1.preserves n

end PriorApplication
