import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p413_0 : List Key := [(5281414153002583179, 0, 10, 41), (5281414153002583179, 0, 41, 10)]
theorem checked413_0 : p413_0.all (fun (_,x,y,z) => !possible 5281414153002583179 x y z) = true := by decide +kernel
def p413_1 : List Key := [(5281414153002583179, 10, 0, 37), (5281414153002583179, 10, 37, 0)]
theorem checked413_1 : p413_1.all (fun (_,x,y,z) => !possible 5281414153002583179 x y z) = true := by decide +kernel
def p413_2 : List Key := [(5281414153002583179, 37, 10, 41), (5281414153002583179, 37, 41, 10)]
theorem checked413_2 : p413_2.all (fun (_,x,y,z) => !possible 5281414153002583179 x y z) = true := by decide +kernel
def p413_3 : List Key := [(5281414153002583179, 41, 0, 37), (5281414153002583179, 41, 37, 0)]
theorem checked413_3 : p413_3.all (fun (_,x,y,z) => !possible 5281414153002583179 x y z) = true := by decide +kernel
theorem pass413 : accepted 5281414153002583179 4629788586717249675 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5281414153002583179 4629788586717249675 = p413_0 ++ p413_1 ++ p413_2 ++ p413_3 from by decide +kernel]
  simp only [List.all_append,checked413_0,checked413_1,checked413_2,checked413_3,Bool.and_self]
theorem donor413 {s x y z : Nat} (mark : Marked 24 s 5281414153002583179 x y z) :
    LightExcluded s 24 5281414153002583179 x y z := applyCheck pass413 mark
#print axioms donor413
end C24Far
