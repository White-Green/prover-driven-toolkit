import CryptoFormal.Security

namespace CryptoFormal

abbrev CryptoOperationId := Nat

/--
These values deliberately have no public constructors. Arbitrary network bytes
are not credentials; only a selected cryptographic backend can create handles,
verifiers, and carriers.
-/
opaque CredentialHandle : Type
opaque CredentialVerifier : Type
opaque CredentialCarrier : Type

structure IssuedCredential (Principal Purpose : Type) where
  handle : CredentialHandle
  principal : Principal
  purpose : Purpose
  verifier : CredentialVerifier

structure VerifiedCredential (Principal Purpose : Type) where
  handle : CredentialHandle
  principal : Principal
  purpose : Purpose

inductive CredentialEvent
    (Principal Purpose Authorization : Type) where
  | authorizationGranted
      (operation : CryptoOperationId)
      (authorization : Authorization)
      (principal : Principal)
      (purpose : Purpose)
  | issued
      (operation : CryptoOperationId)
      (authorization : Authorization)
      (credential : IssuedCredential Principal Purpose)
  | carrierReleased
      (operation : CryptoOperationId)
      (handle : CredentialHandle)
  | accepted
      (operation : CryptoOperationId)
      (credential : VerifiedCredential Principal Purpose)
  | rejected
      (operation : CryptoOperationId)

inductive CredentialIncident where
  | credentialLeaked (handle : CredentialHandle)
  | serverKeyCompromised
  | forgeryAccepted (operation : CryptoOperationId)

inductive CredentialTraceEvent
    (Principal Purpose Authorization : Type) where
  | credential (event : CredentialEvent Principal Purpose Authorization)
  | incident (event : CredentialIncident)

abbrev CredentialTrace
    (Principal Purpose Authorization : Type) :=
  List (CredentialTraceEvent Principal Purpose Authorization)

def EventBefore
    (history : List Event)
    (first second : Event)
    : Prop :=
  ∃ before middle after,
    history = before ++ first :: middle ++ second :: after

structure CredentialContract
    (Principal Purpose Authorization : Type) where
  authorizes : Authorization -> Principal -> Purpose -> Prop

def IssuanceAuthorized
    (contract : CredentialContract Principal Purpose Authorization)
    (history : CredentialTrace Principal Purpose Authorization)
    : Prop :=
  ∀ operation authorization credential,
    .credential (.issued operation authorization credential) ∈ history ->
    contract.authorizes authorization credential.principal credential.purpose
    ∧
    ∃ authorizationOperation,
      EventBefore history
        (.credential
          (.authorizationGranted authorizationOperation authorization
            credential.principal credential.purpose))
        (.credential (.issued operation authorization credential))

def CarrierReleaseHasOrigin
    (history : CredentialTrace Principal Purpose Authorization)
    : Prop :=
  ∀ releaseOperation handle,
    .credential (.carrierReleased releaseOperation handle) ∈ history ->
    ∃ issueOperation authorization credential,
      credential.handle = handle
      ∧ EventBefore history
          (.credential (.issued issueOperation authorization credential))
          (.credential (.carrierReleased releaseOperation handle))

/--
An accepted credential must have a prior matching issuance, a prior explicit
compromise/leak, or a forgery event charged to the computational security game.
-/
def AcceptedCredentialHasOrigin
    (history : CredentialTrace Principal Purpose Authorization)
    : Prop :=
  ∀ operation credential,
    .credential (.accepted operation credential) ∈ history ->
      (∃ issueOperation authorization issued,
        issued.handle = credential.handle
        ∧ issued.principal = credential.principal
        ∧ issued.purpose = credential.purpose
        ∧ EventBefore history
            (.credential (.issued issueOperation authorization issued))
            (.credential (.accepted operation credential)))
      ∨
      (EventBefore history
        (.incident (.credentialLeaked credential.handle))
        (.credential (.accepted operation credential)))
      ∨
      (EventBefore history
        (.incident .serverKeyCompromised)
        (.credential (.accepted operation credential)))
      ∨ (.incident (.forgeryAccepted operation) ∈ history)

def FunctionalCredentialSecurity
    (contract : CredentialContract Principal Purpose Authorization)
    (history : CredentialTrace Principal Purpose Authorization)
    : Prop :=
  IssuanceAuthorized contract history
  ∧ CarrierReleaseHasOrigin history
  ∧ AcceptedCredentialHasOrigin history

def ForgeryOccurred
    (history : CredentialTrace Principal Purpose Authorization)
    : Prop :=
  ∃ operation,
    .incident (.forgeryAccepted operation) ∈ history

end CryptoFormal
