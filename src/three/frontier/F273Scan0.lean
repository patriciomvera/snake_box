import F273Start
namespace C24Bank.F273
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨53,60895850484731904,2819253369082773643,6⟩,20363316397346816)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨45,60895850484731904,2810281354200121483,6⟩,60878120859734016)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨51,58679235043135488,507217910381445259,6⟩,22650438024171520)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨53,58679235043135488,513973309822501003,6⟩,18146700955750400)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨43,69894253646450688,504414155730616459,6⟩,69894253646450688)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨45,69894253646450688,504440544009683083,6⟩,69876524021452800)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨53,56939807379558400,3828059685613764747,6⟩,20347922966122496)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨45,56939807379558400,3819087670731112587,6⟩,56937470917349376)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨53,38960524521639936,1526720276027441291,6⟩,2368640108204032)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨54,38960524521639936,1535727475282182283,6⟩,2931452620574720)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F273
