import PddHttpProfile.Linearizability
import PddHttpProfile.JsonServer

namespace PddHttp

/-- Closed names let the generator record the selection for each release.
    Explicit OpenAPI statements and the binding to the actual handler remain
    mandatory for every selection, including the empty list. -/
inductive SpecGenerator where
  | endpoint | routing | request | response | failure | authorization
  | invariant | atomicity | linearizability | recovery | progress
  deriving Inhabited, DecidableEq, Repr

abbrev spec_endpoint := SpecGenerator.endpoint
abbrev spec_routing := SpecGenerator.routing
abbrev spec_request := SpecGenerator.request
abbrev spec_response := SpecGenerator.response
abbrev spec_failure := SpecGenerator.failure
abbrev spec_authorization := SpecGenerator.authorization
abbrev spec_invariant := SpecGenerator.invariant
abbrev spec_atomicity := SpecGenerator.atomicity
abbrev spec_linearizability := SpecGenerator.linearizability
abbrev spec_recovery := SpecGenerator.recovery
abbrev spec_progress := SpecGenerator.progress

def spec_recommended : List SpecGenerator := [
  spec_endpoint, spec_routing, spec_request, spec_response, spec_failure, spec_authorization,
  spec_invariant, spec_atomicity, spec_linearizability, spec_recovery, spec_progress]

open PddCore Std.Http

/-- The generated decoder may fail while parsing parameters and/or the body.
    Split its actual binds and check the constructor of every success case. -/
macro "pdd_verify_decoding " decoder:ident route:ident : tactic =>
  `(tactic| (
    intro raw operation req h
    cases hop : $route raw.line.method raw.line.uri with
    | none =>
      simp only [$decoder:ident, hop] at h
      cases h
      exact ⟨rfl, rfl, rfl⟩
    | some e =>
      cases e <;> simp only [$decoder:ident, hop, Bind.bind, Except.bind] at h
      all_goals
        repeat' split at h <;> try contradiction
        cases h
        exact ⟨rfl, rfl, rfl⟩))

/-- A reply carries its HTTP status. The generated status projection is
    computed directly from the operation/status constructor. -/
class HasStatus (R : Type) where
  httpStatus : R → Status

export HasStatus (httpStatus)
instance : HasStatus Status := ⟨id⟩

/-- Public operations with no persistent effects and no credential releases.
    Bind the generated endpoint relation to the actual router and codecs. -/
structure StatusSpec (Input : Type) (R : Type := Status) where
  endpoint : Input → Unit → R → Prop
  encode : Input → ApplicationResult R Empty → Except String (Response ByteArray)
  Endpoint : Type
  endpointOf : Input → Endpoint
  operation : Method → RequestTarget → Option Endpoint
  decode : Request String → Except String (Option Endpoint × Request (Option Input))
  decoded : ∀ raw op req, decode raw = .ok (op, req) →
    op = operation raw.line.method raw.line.uri ∧ req.line = raw.line ∧
      req.body.map endpointOf = op
  unrecognized : ∀ raw, operation raw.line.method raw.line.uri = none →
    decode raw = .ok (none, { line := raw.line, body := none })

namespace StatusSpec

open PddHttpProfile.Server

abbrev Result (R : Type := Status) := ApplicationResult R Empty
abbrev Output (R : Type := Status) := Except String (Result R)
abbrev Program (Input : Type) (Op : Type → Type) (R : Type := Status) := Input → EffectProgram Op (Output R)

variable {Input : Type} {Op : Type → Type} {R : Type} [HasStatus R]

def Contract (s : StatusSpec Input R) (program : Program Input Op R) : Prop :=
  ∀ i, ∃ status reply,
    program i = .pure (.ok { response := status }) ∧
    s.endpoint i () status ∧
    s.encode i { response := status } = .ok reply ∧
    reply.line.status = httpStatus status

def Allowed (s : StatusSpec Input R) (i : Input) (out : Output R) : Prop :=
  ∃ status reply, out = .ok { response := status } ∧ s.endpoint i () status ∧
    s.encode i { response := status } = .ok reply ∧ reply.line.status = httpStatus status

private theorem allowedResult (s : StatusSpec Input R) (program : Program Input Op R)
    (proof : s.Contract program) (i : Input) :
    ∃ out, program i = .pure out ∧ s.Allowed i out := by
  obtain ⟨status, reply, runs, valid, encodes, same⟩ := proof i
  exact ⟨_, runs, status, reply, rfl, valid, encodes, same⟩

/-- The generated RawHttpAcceptance binds the decoder, response pipeline and
    transport failures. These checks cover the corresponding server branches
    and successful operation results. Authorization here enforces every denial
    expressible by the endpoint relation. Credential-based APIs additionally
    need their own security adapter. -/
def Claim (s : StatusSpec Input R) (program : Program Input Op R) : SpecGenerator → Prop
  | .endpoint =>
    ∀ i result, program i = .pure (.ok result) → s.endpoint i () result.response
  | .routing =>
    ∀ raw op req, s.decode raw = .ok (op, req) →
      op = s.operation raw.line.method raw.line.uri ∧ req.line = raw.line ∧
      req.body.map s.endpointOf = op ∧
      ∀ i, req.body = some i → ∃ out, program i = .pure out ∧ s.Allowed i out
  | .request =>
    (∀ raw error, s.decode raw = .error error → RejectsBadRequest s.decode raw) ∧
    ∀ raw, s.operation raw.line.method raw.line.uri = none →
      s.decode raw = .ok (none, { line := raw.line, body := none }) ∧
      ∀ (Reply Failure : Type) (handler : FallibleEffectHandler Op Failure)
        (project : s.Endpoint → Request (Option Input) → Except String Input)
        (missing : Reply) (fail : String → Failure) (encode : Result R → Except String Reply),
          effectProgramHandler handler program project missing fail encode none
            { line := raw.line, body := none } = pure (.ok missing)
  | .response =>
    ∀ i result, program i = .pure (.ok result) →
      ∃ reply, s.encode i result = .ok reply ∧ reply.line.status = httpStatus result.response
  | .failure =>
    ∀ i error, program i ≠ .pure (.error error)
  | .authorization =>
    ∀ i, (∀ status, s.endpoint i () status → ¬ (200 ≤ (httpStatus status).toCode.toNat ∧ (httpStatus status).toCode.toNat < 300)) →
      ∀ result, program i = .pure (.ok result) →
        ¬ (200 ≤ (httpStatus result.response).toCode.toNat ∧ (httpStatus result.response).toCode.toNat < 300)
  | .invariant =>
    ∀ (ops : ProtocolSemantics Op) (failed : History.Failed ops) (inv : ops.State → Prop) before trace final,
      inv before → History.Run ops failed (fun c => program c.input) (fun _ _ _ => False)
        0 [] before trace final → inv final
  | .atomicity =>
    ∀ (ops : ProtocolSemantics Op) (failed : History.Failed ops) before trace final,
      History.Run ops failed (fun c => program c.input) (fun _ _ _ => False) 0 [] before trace final →
        before = final
  | .linearizability =>
    ∀ (ops : ProtocolSemantics Op) (failed : History.Failed ops) [Nonempty ops.State]
      (recover : ActorId → ops.State → ops.State → Prop)
      (State : Type) (observe : ops.State → State),
      (∀ actor w w', recover actor w w' → observe w = observe w') →
      Linearizable ops failed (fun c => program c.input) recover (fun _ => True)
        (fun s w => observe w = s) (History.readOnly s.Allowed)
  | .recovery =>
    ∀ (ops : ProtocolSemantics Op) (failed : History.Failed ops) (recover : ActorId → ops.State → ops.State → Prop)
      (State : Type) (observe : ops.State → State),
      (∀ actor w w', recover actor w w' → observe w = observe w') →
      ∀ before trace final,
        History.Run ops failed (fun c => program c.input) recover 0 [] before trace final →
          observe before = observe final
  | .progress =>
    ∀ (ops : ProtocolSemantics Op) (failed : History.Failed ops),
      History.CanServe ops failed (fun c => program c.input) (fun _ => True)

structure Obligations (s : StatusSpec Input R) (selected : List SpecGenerator)
    (program : Program Input Op R) : Prop where
  contract : s.Contract program
  required : ∀ generator ∈ selected, s.Claim program generator

/-- Pure services discharge the standard obligations from their local proof.
    Stateful handlers cannot use this theorem without proving purity. -/
theorem certify (s : StatusSpec Input R) (selected : List SpecGenerator)
    (program : Program Input Op R) (proof : s.Contract program) :
    s.Obligations selected program := by
  refine ⟨proof, ?_⟩
  have localProof := s.allowedResult program proof
  intro generator _
  cases generator <;> unfold Claim
  case endpoint =>
    intro i result h
    obtain ⟨_, _, runs, valid, _⟩ := proof i
    rw [runs] at h
    cases h
    exact valid
  case routing =>
    intro raw op req h
    obtain ⟨same, line, body⟩ := s.decoded raw op req h
    exact ⟨same, line, body, fun i _ => localProof i⟩
  case request =>
    refine ⟨fun _ _ h => rejectsBadRequest_of_error h, ?_⟩
    intro raw h
    exact ⟨s.unrecognized raw h, fun _ _ _ _ _ _ _ => rfl⟩
  case response =>
    intro i result h
    obtain ⟨_, reply, runs, _, encodes, same⟩ := proof i
    rw [runs] at h
    cases h
    exact ⟨reply, encodes, same⟩
  case failure =>
    intro i error h
    obtain ⟨_, _, runs, _⟩ := proof i
    rw [runs] at h
    cases h
  case authorization =>
    intro i denied result h
    obtain ⟨_, _, runs, valid, _⟩ := proof i
    rw [runs] at h
    cases h
    exact denied _ valid
  case invariant =>
    intro ops failed inv before trace final holds run
    have same := History.purePreserves ops failed _ id (fun _ _ _ h => False.elim h)
      program s.Allowed localProof run
    exact congrArg inv same ▸ holds
  case atomicity =>
    intro ops failed before trace final run
    exact History.purePreserves ops failed _ id (fun _ _ _ h => False.elim h)
      program s.Allowed localProof run
  case linearizability =>
    intro ops failed inst recover State observe stable
    exact History.pureLinearizable ops failed recover observe stable program s.Allowed localProof
  case recovery =>
    intro ops failed recover State observe stable before trace final run
    exact History.purePreserves ops failed recover observe stable program s.Allowed localProof run
  case progress =>
    intro ops failed w _ actor version i
    obtain ⟨out, runs, _⟩ := localProof i
    refine ⟨out, w, [], .invoke actor version i ?_⟩
    simp only [runs]
    exact .reply [] [] _ _ .stop

end StatusSpec
end PddHttp
