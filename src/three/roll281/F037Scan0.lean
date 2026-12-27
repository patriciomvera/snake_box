import F037Start
namespace C24Bank.F037
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨40,540154895587868672,9223566653634134219,6⟩,468092903503429632)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨36,540154895587868672,9223565622841983179,6⟩,535651295960498176)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨60,540154895587868672,10376487058729353419,6⟩,463593701922570240)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨40,1548961280838336512,9223551260471345355,6⟩,1476899288753897472)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨57,1548961280838336512,9367665349035573451,6⟩,1476340736813432832)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨36,1684070300451602432,9223548168094892235,6⟩,1679566700824231936)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨53,1684070300451602432,9232555298630156491,6⟩,1679003750868713472)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨40,1404859407161106432,9223527071215534283,6⟩,1332784220937134080)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨34,1404859407161106432,9223525988883775691,6⟩,1403733507254263808)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨58,1404859407161106432,9511756347855618251,6⟩,1331675913216335872)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F037
