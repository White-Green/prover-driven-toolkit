namespace InvalidApplication

def fast (n : Nat) : Nat := n + 1

@[implemented_by fast]
def entry (n : Nat) : Nat := n

end InvalidApplication
