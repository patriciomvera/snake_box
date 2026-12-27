import F061Start
namespace C24Bank.F061
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨48,217367969154736128,13884879127233708235,6⟩,144184475209965568)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨36,217367969154736128,13884597720976474315,6⟩,217350376968691712)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨20,217367969154736128,13884597652258046155,6⟩,217367969154736128)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨48,73252849799405568,13880938477559759051,6⟩,69355854635008)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨57,73252849799405568,14024772190658904267,6⟩,1193056704667648)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨36,217614259760406528,13880094258788057291,6⟩,217596667574362112)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨45,217614259760406528,13880129374440669387,6⟩,217594468551098368)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨20,217649512314052608,13880094052632772811,6⟩,217649512314052608)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨29,217649512314052608,13880094053168595147,6⟩,217649512280489984)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨48,220745857856708608,13874746028072124619,6⟩,144184664191410176)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F061
