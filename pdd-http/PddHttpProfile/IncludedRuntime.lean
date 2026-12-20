import PddHttpProfile.Recommended
import PddHttpProfile.Shared
import PddHttpProfile.Proof
import PddHttpProfile.Form
import PddCore.StoreHandler

namespace PddHttp

/-- The built-in status adapter cannot perform external effects. -/
inductive Op : Type → Type

def encode (status : Std.Http.Status) : Std.Http.Response (Option Std.Http.Status) :=
  { line := { status }, body := none }

/-- These fields come from the invocation and its matched public effects.
    A proof cannot pick a new context independently for each endpoint. -/
structure Context (Event : Type) where
  invocation : PddCore.InvocationMeta
  events : List Event

/-- Presentation is only a necessary condition. The application specifies
    verification, expiry, revocation and permission checks. -/
def RequiresCredential (credential : PddHttpProfile.Credential.Presentation)
    (status : Std.Http.Status) (unchanged : Prop := True) : Prop :=
  match credential with
  | .present .. => True
  | .absent | .malformed =>
    (status = .unauthorized ∨ status = .forbidden) ∧ unchanged

/-- The generated reply type fixes both the view exposed in contracts and
    the predicate relating that view to the bytes sent by the server. -/
class ResponseView (R Body : Type) where
  expose : R → Body
  wire : R → ByteArray → Prop

instance : ResponseView Std.Http.Status Unit where
  expose _ := ()
  wire _ bytes := bytes = ByteArray.empty

abbrev Transition (Input State Event : Type) (Body : Type := Unit) :=
  Input → State → Std.Http.Response Body → State → Context Event → Prop

namespace Transition
variable {Input State Event R Body : Type} [HasStatus R] [ResponseView R Body]
  (spec : Transition Input State Event Body)

/-- Carry the reviewed state predicate on both sides of every committed
    operation, including denials and operations whose response was lost. -/
def checked (invariant : State → Prop) : Transition Input State Event Body :=
  fun i before reply after ctx =>
    invariant before ∧ invariant after ∧ spec i before reply after ctx

/-- Forget the state only for status-level routing checks. The application
    certificate also requires `step` with the actual matched transition. -/
def status (input : Input) (_ : Unit) (code : R) : Prop :=
  ∃ before line after context,
    spec input before {line, body := ResponseView.expose code} after context ∧
    line.status = httpStatus code

def step (api : StatusSpec Input R) :
    History.Transaction Input (StatusSpec.Output R) State Event :=
  fun c before out after events => ∃ code reply,
    out = .ok { response := code } ∧
    api.encode c.input { response := code } = .ok reply ∧
    reply.line.status = httpStatus code ∧ ResponseView.wire (Body := Body) code reply.body ∧
    spec c.input before {line := reply.line, body := ResponseView.expose code} after ⟨c.context, events⟩

theorem allowed {api : StatusSpec Input R} (same : api.endpoint = status spec)
    {c before out after events} (h : step spec api c before out after events) :
    api.Allowed c.input out := by
  obtain ⟨code, reply, result, encoded, line, _, valid⟩ := h
  refine ⟨code, reply, result, ?_, encoded, line⟩
  rw [same]
  exact ⟨_, _, _, _, valid, line⟩

variable {Op : Type → Type}

/-- Action refinement is required for the same serial history, including
    commits whose HTTP response was lost. The event equality permits only
    type transport, never removal or synthesis of public observations. -/
def Refines (api : StatusSpec Input R) (m : Shared Input State Op R) : Prop :=
  ∃ same : m.ops.Event = Event,
    ∀ c s out t events, m.action c s out t events →
      m.archived c.context.release = none →
      step spec api c s out t (cast (congrArg List same) events)

theorem outputs {api : StatusSpec Input R} {m : Shared Input State Op R}
    (same : api.endpoint = status spec) (h : Refines spec api m) :
    ∀ c s out t events, m.action c s out t events →
      m.archived c.context.release = none → api.Allowed c.input out := by
  obtain ⟨_, valid⟩ := h
  intro c s out t events step current
  exact allowed spec same (valid c s out t events step current)

end Transition

/-- The executable and its generated operation relation travel together.
    Different releases need not have the same input or effect vocabulary. -/
structure Service (Event : Type) where
  Input : Type
  Op : Type → Type
  Surface : Type
  invariant : Surface → Prop
  Output : Type
  step : History.Transaction Input Output Surface Event
  handle : Input → PddCore.EffectProgram Op Output

end PddHttp
