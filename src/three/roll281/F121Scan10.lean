import F121Start
namespace C24Bank.F121
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨57,3819121977304547328,200973134449393803,6⟩,1441219174996115456)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨58,3531164279902306304,920986124875251851,6⟩,3459102287817867264)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨57,3531164279902306304,776870936799395979,6⟩,1153261477593874432)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨43,3531164279902306304,632764544816562315,6⟩,3531157682832539648)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨27,3531164279902306304,632755748857757835,6⟩,3531164279868751872)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨60,361166703505178624,12736179747281748107,6⟩,289091517281206272)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨57,361166703505178624,11727373430750757003,6⟩,288543960457019392)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨45,361166703505178624,11583293427046989963,6⟩,361146774856925184)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨29,361166703505178624,11583258243211772043,6⟩,361166703469527040)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨58,1225884220642033664,10142106361916342411,6⟩,1153822228557594624)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F121
