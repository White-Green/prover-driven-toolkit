import Std.Async.TCP
import Std.Async.Timer
import Std.Http

open Std

private def loopback (port : UInt16) : Net.SocketAddress := .v4 ⟨.ofParts 127 0 0 1, port⟩

private def freePort : IO UInt16 := do
  let socket ← Async.TCP.Socket.Server.mk
  socket.bind (loopback 0)
  return (← socket.getSockName).port

-- The OpenAPI statement fixes the exact successful status. Exercise the real HTTP path here.
private def probe (port : UInt16) (server : IO.Process.Child {}) : Async.Async Unit := do
  for _ in [:100] do
    if let some code ← server.tryWait then
      throw <| IO.userError s!"AppHttp exited during startup ({code})"
    let client ← Async.TCP.Socket.Client.mk
    try client.connect (loopback port)
    catch _ =>
      Async.sleep 100
      continue
    client.sendAll #[s!"GET /health HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nConnection: close\r\n\r\n".toUTF8]
    let mut parser : Http.Protocol.H1.Machine .sending := { config := {}, reader := { state := .needStartLine } }
    while let some chunk ← client.recv? 4096 do
      let (next, events) := (parser.feed chunk).processRead.takeEvents
      parser := next
      for event in events do
        if let .endHeaders head := event then
          let code := head.status.toCode.toNat
          IO.println s!"GET /health -> {code}"
          unless code == 204 do throw <| IO.userError "expected 204 No Content"
          return
    throw <| IO.userError "AppHttp closed the connection without a response"
  throw <| IO.userError "AppHttp did not start"

def main (args : List String) : IO Unit := do
  let port ← freePort
  let name := args.headD "AppHttp"
  let exe := if System.Platform.isWindows then name ++ ".exe" else name
  let server ← IO.Process.spawn { cmd := ".lake/build/bin/" ++ exe, args := #[toString port] }
  try
    Async.Async.block <| Async.Async.race (probe port server) do
      Async.sleep 15000
      throw <| IO.userError "AppHttp timed out"
  finally
    if (← server.tryWait).isNone then server.kill
    discard server.wait
