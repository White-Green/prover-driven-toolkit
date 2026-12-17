import App.Generated.HttpServer

namespace App

def handle : Generated.HttpServer.RuntimeProgram
  | .health => .pure (.ok { response := .noContent })

end App
