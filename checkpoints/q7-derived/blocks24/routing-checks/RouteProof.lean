import FullJoin4
namespace Dispatch3
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem newRoute7 : ((hits.drop 490).take 70).all available.contains = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem route8 : ((hits.drop 560).take 70).all available.contains = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem route9 : ((hits.drop 630).take 70).all available.contains = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem route10 : ((hits.drop 700).take 70).all available.contains = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem route11 : (hits.drop 770).all available.contains = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem newLinked : (bundle.flatMap Prod.snd).all available.contains = true := by
  change hits.all available.contains = true
  have cut (n : Nat) (xs : List Nat) (a : (xs.take n).all available.contains = true)
      (b : (xs.drop n).all available.contains = true) : xs.all available.contains = true := by
    rw [← List.take_append_drop n xs,List.all_append,a,b]; rfl
  apply cut 70
  · simpa only [List.drop_drop,List.drop_zero] using route0
  apply cut 70
  · simpa only [List.drop_drop,List.drop_zero] using route1
  apply cut 70
  · simpa only [List.drop_drop,List.drop_zero] using route2
  apply cut 70
  · simpa only [List.drop_drop,List.drop_zero] using route3
  apply cut 70
  · simpa only [List.drop_drop,List.drop_zero] using route4
  apply cut 70
  · simpa only [List.drop_drop,List.drop_zero] using route5
  apply cut 70
  · simpa only [List.drop_drop,List.drop_zero] using route6
  apply cut 70
  · simpa only [List.drop_drop,List.drop_zero] using newRoute7
  apply cut 70
  · simpa only [List.drop_drop,List.drop_zero] using route8
  apply cut 70
  · simpa only [List.drop_drop,List.drop_zero] using route9
  apply cut 70
  · simpa only [List.drop_drop,List.drop_zero] using route10
  simpa only [List.drop_drop] using route11
#print axioms newLinked
end Dispatch3
