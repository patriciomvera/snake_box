import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest15Proof1_076
private theorem child0 : forestFailed literal6 12 5 ⟨40,8212085703420678144,576475048236318859,6⟩ 8140010517196705792 = true := by decide +kernel
private theorem child1 : forestFailed literal6 12 5 ⟨46,8212085703420678144,576544317468868747,6⟩ 3600381817929338880 = true := by decide +kernel
private theorem child2 : forestFailed literal6 12 5 ⟨34,8212085703420678144,576473965904560267,6⟩ 8210959528635928576 = true := by decide +kernel
private theorem child3 : forestFailed literal6 12 5 ⟨10,8212085703420678144,576473948724692107,6⟩ 8212085703420678144 = true := by decide +kernel
private theorem child4 : forestFailed literal6 12 5 ⟨40,8212120904972637184,576472849213063307,6⟩ 8140045718748664832 = true := by decide +kernel
private theorem child5 : forestFailed literal6 12 5 ⟨45,8212120904972637184,576506934073524363,6⟩ 5906260166133945344 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 12 5 2 (⟨43,8212163785926120448,576469550678179979,6⟩,8212157188856353792) = [(⟨40,8212085703420678144,576475048236318859,6⟩,8140010517196705792), (⟨46,8212085703420678144,576544317468868747,6⟩,3600381817929338880), (⟨34,8212085703420678144,576473965904560267,6⟩,8210959528635928576), (⟨10,8212085703420678144,576473948724692107,6⟩,8212085703420678144), (⟨40,8212120904972637184,576472849213063307,6⟩,8140045718748664832), (⟨45,8212120904972637184,576506934073524363,6⟩,5906260166133945344)] := by decide +kernel
theorem checked : forestFailed literal6 12 7 ⟨43,8212163785926120448,576469550678179979,6⟩ 8212157188856353792 = true := by
  apply forest_blocks checked_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact child0
  · exact child1
  · exact child2
  · exact child3
  · exact child4
  · exact child5
#print axioms checked
end Forest15Proof1_076
