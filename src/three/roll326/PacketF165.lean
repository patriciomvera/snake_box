import F165Start
import F165Scan0
import F165Scan10
import F165Scan20
import F165Scan30
import F165Scan40
namespace C24Bank.F165
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem route : (collect 15 root.1 root.2).all values.contains = true := by
  apply Fast.byParts (v:=root)
  · decide +kernel
  · intro w hw
    rw [show C3Rank12.front 3 root = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40, v41] from by decide +kernel] at hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact scan0
    · exact scan1
    · exact scan2
    · exact scan3
    · exact scan4
    · exact scan5
    · exact scan6
    · exact scan7
    · exact scan8
    · exact scan9
    · exact scan10
    · exact scan11
    · exact scan12
    · exact scan13
    · exact scan14
    · exact scan15
    · exact scan16
    · exact scan17
    · exact scan18
    · exact scan19
    · exact scan20
    · exact scan21
    · exact scan22
    · exact scan23
    · exact scan24
    · exact scan25
    · exact scan26
    · exact scan27
    · exact scan28
    · exact scan29
    · exact scan30
    · exact scan31
    · exact scan32
    · exact scan33
    · exact scan34
    · exact scan35
    · exact scan36
    · exact scan37
    · exact scan38
    · exact scan39
    · exact scan40
    · exact scan41
theorem done : PacketClosed (snapshotNode 165) 0 := by
  rw [show snapshotNode 165 = root by rfl]
  exact liftSlot (of_cover route haveAll)
#print axioms done
end C24Bank.F165
