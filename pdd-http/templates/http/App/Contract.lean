import App.Generated.HttpServer

namespace App

open Generated Generated.HttpServer

/-- Check both the endpoint's OpenAPI statement and the actual HTTP encoder. -/
def Contract (program : RuntimeProgram) : Prop :=
  ∀ request, ∃ status reply,
    program request = .pure (.ok { response := status }) ∧
    EndpointSpec request () status ∧
    encodeHttpResponse (some request.endpoint) { response := status } = .ok reply ∧
    reply.line.status = status

end App
