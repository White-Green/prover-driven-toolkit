import Spec.Spec

namespace App
open PddHttp.Generated

def handle : HttpServer.RuntimeProgram
  | .health => .pure (.ok { response := .noContent })

end App
