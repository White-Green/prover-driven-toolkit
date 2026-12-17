import App.Contract
import App.Impl

namespace App

theorem correct : Contract handle := by
  intro request
  cases request with
  | health => exact ⟨.noContent, _, rfl, rfl, rfl, rfl⟩

end App
