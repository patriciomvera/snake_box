import F144Start
namespace C24Bank.F144
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨57,6987131910436683776,720575940865863819,6⟩,4680723752246312960)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨63,6987131910436683776,9799832789644783755,6⟩,33574085776637952)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨51,6987131910436683776,578712552603693195,6⟩,6949414263557455872)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨43,6987131910436683776,576469548883030155,6⟩,6987125313366917120)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨54,16914200185156927488,18014398866305163,6⟩,12261981495205298176)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨51,16911666893186662400,3377700073156747,6⟩,16298614393910853632)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨48,16911666893186662400,1407375236182155,6⟩,16906600343605870592)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨54,16911666893186662400,19140298768953483,6⟩,12259448203235033088)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨34,16911666893186662400,1125917439340683,6⟩,16911662220262244352)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨43,16933255804002238464,13194491901067,6⟩,16356792852675559424)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F144
