namespace ProtocolPort

structure Model where
  change : Nat → Nat

def Laws (m : Model) : Prop := ∀ n, n ≤ m.change n

namespace V1

opaque provider : {m : Model // Laws m} := ⟨⟨id⟩, fun _ => Nat.le_refl _⟩

def change := provider.val.change
theorem preserves (n : Nat) : n ≤ change n := provider.property n

end V1

namespace V2

opaque provider : {m : Model // Laws m} := ⟨⟨Nat.succ⟩, Nat.le_succ⟩

def change := provider.val.change
theorem preserves (n : Nat) : n ≤ change n := provider.property n

end V2

def privateLayout : Nat := 12
def transparentLeak : Nat := privateLayout
theorem generic (m : Model) (h : Laws m) (n : Nat) : n ≤ m.change n := h n

end ProtocolPort
