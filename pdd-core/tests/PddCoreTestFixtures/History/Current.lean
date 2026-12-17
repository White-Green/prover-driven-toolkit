import PddCoreTestFixtures.History.Prior

namespace NextApplication

def drive (n : Nat) : Nat := ProtocolPort.V2.change (PriorApplication.drive n)

theorem sound (n : Nat) : n ≤ drive n :=
  Nat.le_trans (PriorApplication.sound n) (ProtocolPort.V2.preserves _)

end NextApplication
