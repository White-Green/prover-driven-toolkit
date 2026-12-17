import PddPersistSQLite.Contracts

open PddPersistSQLite PddPersistSQLite.Service

namespace PreviousVersion
opaque provider : {m : StoreModel // DurabilityLaws m} := ⟨referenceModel, referenceDurability⟩
end PreviousVersion

namespace OtherVersion
opaque provider : {m : StoreModel // DurabilityLaws m} := PreviousVersion.provider
end OtherVersion

-- A law for the earlier opaque witness cannot interpret a subsequent provider's step.
example (op : Effect Unit) (before after : DatabaseState)
    (h : OtherVersion.provider.val.run op before (.ok ()) after) :
    Committed op before () after :=
  PreviousVersion.provider.property.acknowledged h
