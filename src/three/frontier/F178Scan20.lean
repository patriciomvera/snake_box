import F178Start
namespace C24Bank.F178
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨36,579573607380026368,8088465274891706507,6⟩,579573469941072896)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨34,579573607380026368,8088465223352098955,6⟩,579569209333515264)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨20,579573693278061568,8088464931299565707,6⟩,579573693278061568)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨18,579573693278061568,8088464931298779275,6⟩,579573693210952704)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨43,616714079378341888,8070534095668551819,6⟩,40251128051662848)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨40,616714079378341888,8070526399087157387,6⟩,616711880355086336)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨34,616714079378341888,8070525316755398795,6⟩,615588179471499264)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨10,616714079378341888,8070525299575530635,6⟩,616714079311233024)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨36,616723906263516160,8070521245126402187,6⟩,616723768824562688)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨34,616723906263516160,8070521193586794635,6⟩,615598006356673536)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F178
