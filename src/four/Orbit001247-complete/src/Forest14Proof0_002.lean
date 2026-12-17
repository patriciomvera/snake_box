import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest14Proof0_002
private theorem child0 : forestFailed literal6 13 4 ⟨27,17077560952035213312,453005515,5⟩ 16501100197584306176 = true := by decide +kernel
private theorem child1 : forestFailed literal6 13 4 ⟨57,17077560952035213312,144115188394643659,6⟩ 14194692041541419008 = true := by decide +kernel
private theorem child2 : forestFailed literal6 13 4 ⟨27,16933445763959095296,486559947,5⟩ 16356985009508188160 = true := by decide +kernel
private theorem child3 : forestFailed literal6 13 4 ⟨18,16933445763959095296,352604363,5⟩ 16932319864052252672 = true := by decide +kernel
private theorem child4 : forestFailed literal6 13 4 ⟨58,16933445763959095296,288230376504053963,6⟩ 11744168695274930176 = true := by decide +kernel
private theorem child5 : forestFailed literal6 13 4 ⟨57,16789048001529380864,216172782399017163,6⟩ 13906179091035586560 = true := by decide +kernel
private theorem child6 : forestFailed literal6 13 4 ⟨58,16789048001529380864,360287970474873035,6⟩ 11599770932845215744 = true := by decide +kernel
private theorem child7 : forestFailed literal6 13 4 ⟨48,16789048001529380864,72339069299871947,6⟩ 16782855552041746432 = true := by decide +kernel
private theorem child8 : forestFailed literal6 13 4 ⟨40,16789048001529380864,72058693834789067,6⟩ 16789041404459614208 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 13 4 2 (⟨24,17293733734383878144,285233355,5⟩,17221676140245286912) = [(⟨27,17077560952035213312,453005515,5⟩,16501100197584306176), (⟨57,17077560952035213312,144115188394643659,6⟩,14194692041541419008), (⟨27,16933445763959095296,486559947,5⟩,16356985009508188160), (⟨18,16933445763959095296,352604363,5⟩,16932319864052252672), (⟨58,16933445763959095296,288230376504053963,6⟩,11744168695274930176), (⟨57,16789048001529380864,216172782399017163,6⟩,13906179091035586560), (⟨58,16789048001529380864,360287970474873035,6⟩,11599770932845215744), (⟨48,16789048001529380864,72339069299871947,6⟩,16782855552041746432), (⟨40,16789048001529380864,72058693834789067,6⟩,16789041404459614208)] := by decide +kernel
theorem checked : forestFailed literal6 13 6 ⟨24,17293733734383878144,285233355,5⟩ 17221676140245286912 = true := by
  apply forest_blocks checked_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact child0
  · exact child1
  · exact child2
  · exact child3
  · exact child4
  · exact child5
  · exact child6
  · exact child7
  · exact child8
#print axioms checked
end Forest14Proof0_002
