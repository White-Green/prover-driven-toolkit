namespace PddCrypto

inductive FailureOperation where
  | initialize
  | randomCarrier
  | hashPassword
  | verifyPassword
  | carrierVerifier
  | digest
  | generateSigningKey
  | sign
  | verifySignature
deriving DecidableEq, Repr

structure Failure where
  operation : FailureOperation
  detail : String
deriving DecidableEq, Repr

end PddCrypto
