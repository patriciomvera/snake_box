import F178Start
namespace C24Bank.F178
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨27,616728664864718848,8070450534059909259,6⟩,40267912561295360)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
def v31 : State × Nat := (⟨24,616728664864718848,8070450533942468747,6⟩,616728664864718848)
theorem scan31 : (Fast.scan 12 v31.1 v31.2).all values.contains = true := by decide +kernel
def v32 : State × Nat := (⟨18,616728664864718848,8070450533925953675,6⟩,615602764957876224)
theorem scan32 : (Fast.scan 12 v32.1 v32.2).all values.contains = true := by decide +kernel
def v33 : State × Nat := (⟨10,616728664864718848,8070450533925692555,6⟩,616724266818207744)
theorem scan33 : (Fast.scan 12 v33.1 v33.2).all values.contains = true := by decide +kernel
def v34 : State × Nat := (⟨20,616728665014666240,8070450533863825547,6⟩,616728665014666240)
theorem scan34 : (Fast.scan 12 v34.1 v34.2).all values.contains = true := by decide +kernel
def v35 : State × Nat := (⟨18,616728665014666240,8070450533863039115,6⟩,615602765107823616)
theorem scan35 : (Fast.scan 12 v35.1 v35.2).all values.contains = true := by decide +kernel
end C24Bank.F178
