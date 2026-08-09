import PddCore.Protocol
import PddPersist.Program

namespace PddPersist

/-- Persistence semantics as one specialization of the shared protocol model. -/
def logicalProtocolSemantics
    (spec : PddCore.ActionSpec) :
    PddCore.ProtocolSemantics (StoreEffect spec) :=
  (effectSemantics spec).toProtocolSemantics

abbrev LogicalEventEnvelope (spec : PddCore.ActionSpec) :=
  PddCore.ProtocolEventEnvelope (logicalProtocolSemantics spec)

abbrev LogicalHistory (spec : PddCore.ActionSpec) :=
  PddCore.ProtocolHistory (logicalProtocolSemantics spec)

/-- Persistence-specific constraints over the full logical scheduler history. -/
abbrev PersistenceHistoryProperty (spec : PddCore.ActionSpec) :=
  LogicalHistory spec -> Prop

end PddPersist
