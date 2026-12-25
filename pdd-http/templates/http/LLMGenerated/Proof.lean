import LLMGenerated.Impl

namespace App
open PddHttp.Generated

theorem correct : Contract handle where
  endpoints := by
    intro request
    cases request with
    | health => exact ⟨.noContent, _, rfl, rfl, rfl, rfl⟩

def app : Application where
  handle := handle
  correct := correct
  failureStatus := fun _ _ => .internalServerError
  failureAllowed := by
    intro endpoint _
    cases endpoint
    exact ⟨rfl, trivial⟩
  properties := ⟨{}⟩

end App
