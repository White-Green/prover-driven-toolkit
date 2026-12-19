import PddPersist.Setup
import PddHttpProfile.JsonServer

namespace PddHttp

open PddCore PddHttpProfile.Server

/-- The reviewed adapter fixes the store failure translation and the actual
    HTTP handler built from each application program. The generated HTTP
    profile's transport and application obligations belong in `Accepts`. -/
structure PersistentProfile (cfg : PddPersist.Config) (Op : Type → Type)
    (Input Output Failure : Type) where
  fromStore : PddPersist.Failure → Failure
  dispatch : FallibleEffectHandler Op Failure →
    (Input → EffectProgram Op Output) → HandlerFn
  Accepts : FallibleEffectHandler Op Failure →
    (Input → EffectProgram Op Output) → HandlerFn → Prop

variable {cfg : PddPersist.Config} {Op : Type → Type} {Input Output Failure : Type}
  {profile : PersistentProfile cfg Op Input Output Failure}

/-- The proof covers the submitted program and its raw server for every
    initialized interpreter, including interpreters returning typed errors. -/
structure PersistentApplication (profile : PersistentProfile cfg Op Input Output Failure) where
  program : Input → EffectProgram Op Output
  accepted : ∀ h, profile.Accepts h program (profile.dispatch h program)

def PersistentApplication.handler (app : PersistentApplication profile)
    (store : FallibleEffectHandler Op PddPersist.Failure) : HandlerFn :=
  profile.dispatch (store.mapFailure profile.fromStore) app.program

theorem PersistentApplication.handlerAccepted (app : PersistentApplication profile)
    (store : FallibleEffectHandler Op PddPersist.Failure) :
    profile.Accepts (store.mapFailure profile.fromStore) app.program (app.handler store) :=
  app.accepted _

/-- Open the selected, permitted stores before handing the checked handler to
    the HTTP server. The migration command remains a separate executable. -/
def EntryPoint.runPersistent (setup : PddPersist.Setup cfg Op)
    (app : PersistentApplication profile) : List String → IO UInt32 :=
  setup.run fun store args => runOnLoopback (app.handler store) args

end PddHttp
