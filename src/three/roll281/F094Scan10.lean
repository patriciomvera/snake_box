import F094Start
namespace C24Bank.F094
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨53,23383812313448448,12402913373845505163,6⟩,18317125291606016)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨45,23383812313448448,12393941358962853003,6⟩,23363883665195008)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨29,23383812313448448,12393906175127635083,6⟩,23383812009361408)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨54,1158326103319773184,10142106360905516171,6⟩,1153822228810301440)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨53,1158326103319773184,10133099161650775179,6⟩,1153259416297930752)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨48,3481339086112817152,867787353266111627,6⟩,3476835486485446656)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨53,3481339086112817152,876513077544141963,6⟩,1170992339830702080)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨54,3463606162580045824,920986123864425611,6⟩,3459102288070574080)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨53,3463606162580045824,911978924609684619,6⟩,1153259416297930752)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨40,3527181024409681920,864703223150199947,6⟩,3527163432223637504)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F094
