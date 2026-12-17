namespace ProtocolClaims

def ordered (old new : Nat) : Prop := old ≤ new
theorem reflexive (n : Nat) : n ≤ n := Nat.le_refl _
theorem different : True := True.intro

end ProtocolClaims
