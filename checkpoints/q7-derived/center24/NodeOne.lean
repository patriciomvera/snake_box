import Reach
open SPP SPL SnakeCenter Center24Buckets
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem k1_0 : (endpoints l6 15 ⟨31,14987890722987048960,2952810699,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k1_1 : (endpoints l6 15 ⟨25,14987890722987048960,838881483,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k1_2 : (endpoints l6 15 ⟨21,14987890722987048960,807424203,5⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem k1_3 : (endpoints l6 15 ⟨61,14987890722987048960,2305843010019021003,6⟩).all known24 = true := by
  apply Joint24.cover_ok (by decide)
  decide +kernel
theorem node1 : (endpoints l6 16 ⟨29,17293733734383878144,805327051,5⟩).all known24 = true := by
  apply Joint24.branch
  intro t ht
  rw [show next l6 ⟨29,17293733734383878144,805327051,5⟩ = [⟨31,14987890722987048960,2952810699,5⟩,⟨25,14987890722987048960,838881483,5⟩,⟨21,14987890722987048960,807424203,5⟩,⟨61,14987890722987048960,2305843010019021003,6⟩] by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact k1_0
  · exact k1_1
  · exact k1_2
  · exact k1_3
#print axioms node1
