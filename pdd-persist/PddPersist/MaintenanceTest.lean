import PddPersist.Maintenance

namespace PddPersist.MaintenanceTest

open Deployment Maintenance

private def original : Generation := ⟨12, 0⟩
private def restored : Generation := ⟨12, 1⟩
private def snapshot : SnapshotId := ⟨original, 4⟩

private def plan : Plan Nat where
  migrate change image :=
    if change = 2 && image.format = 1 then some ⟨2, image.data + 1⟩ else none
  repair change image := if change = 7 then some (image.data + 3) else none
  restoreSource lineage request := if lineage = 12 && request = 9 then some snapshot else none

private def initial (payload : Nat) : Store Nat :=
  { generation := original, image := ⟨1, payload⟩ }

private def save := Job.save snapshot
private def restore := Job.restore 12 9

/-- A restore can select only an existing snapshot from this lineage. -/
example (payload : Nat) :
    (execute plan restore (initial payload)).result = .rejected .missingSnapshot := rfl

example (payload : Nat) :
    (execute plan (.restore 13 9) (initial payload)).result = .rejected .wrongLineage := rfl

/-- Check each reachable boundary and what a repeated restore would do there. -/
theorem restoreAndRemigrate (payload : Nat) :
    let m := model plan original ⟨1, payload⟩
    ∃ fixed rolled final : Config archive Unit (Store Nat),
      Reach m fixed ∧ Reach m rolled ∧ Reach m final ∧
      fixed.world.image = ⟨2, payload + 1 + 3⟩ ∧
      rolled.world.generation = restored ∧ rolled.world.image = ⟨1, payload⟩ ∧
      final.world.image = ⟨2, payload + 1⟩ ∧
      (execute plan restore final.world).result = .alreadyApplied ∧
      (execute plan restore final.world).world = final.world ∧
      (execute plan (.repair original 8) final.world).result = .rejected .wrongGeneration := by
  let boot : Config archive Unit (Store Nat) := ⟨(), initial payload, [], 0⟩
  have root : Reach (model plan original ⟨1, payload⟩) boot := .initial ⟨rfl, rfl, rfl⟩
  have advance {c : Config archive Unit (Store Nat)}
      (prior : Reach (model plan original ⟨1, payload⟩) c) (key : Job) :=
    (runEntry plan original ⟨1, payload⟩ c 0 key).reachable prior
  have saved := advance root save
  have migrated := advance saved (.migrate original 2)
  have fixed := advance migrated (.repair original 7)
  have rolled := advance fixed restore
  have final := advance rolled (.migrate restored 2)
  exact ⟨_, _, _, fixed, rolled, final, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end PddPersist.MaintenanceTest
