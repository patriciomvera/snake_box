import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7Rup
def Sat (f : Nat → Bool) (m : Nat) : Prop := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def Bad (f : Nat → Bool) (m : Nat) := ∀ i, m.testBit i = true → f (i/2) ≠ (i%2 == 0)
def outside (m a : Nat) : Nat := m ^^^ (m &&& a)
def other (k : Nat) : Nat := if k%2=0 then k+1 else k-1
def augment (a k : Nat) := a ||| 2^(other k)
theorem bad_of_not_sat {f : Nat → Bool} {m : Nat} (h : ¬ Sat f m) : Bad f m := by
  intro i hi he
  exact h ⟨i,hi,he⟩
theorem bad_extend {f : Nat → Bool} {a : Nat} (h : Bad f a) {k : Nat}
    (trueLit : f (k/2) = (k%2 == 0)) : Bad f (augment a k) := by
  intro i hi he
  simp only [augment,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] at hi
  rcases hi with hOld|hNew
  · exact h i hOld he
  · have hh := of_decide_eq_true hNew
    subst i
    unfold other at he
    split at he
    · have eq : (k+1)/2 = k/2 := by omega
      have mod : (k+1)%2 = 1 := by omega
      rw [eq,mod] at he
      simp_all
    · have eq : (k-1)/2 = k/2 := by omega
      have mod : (k-1)%2 = 0 := by omega
      rw [eq,mod] at he
      simp_all
theorem outside_bit {m a i : Nat} (hm : m.testBit i = true) (ha : a.testBit i = false) :
    (outside m a).testBit i = true := by
  simp [outside,Nat.testBit_xor,Nat.testBit_and,hm,ha]
theorem conflict {f : Nat → Bool} {m a : Nat} (hs : Sat f m) (hb : Bad f a)
    (eq : outside m a = 0) : False := by
  obtain ⟨i,hi,he⟩ := hs
  cases b : a.testBit i
  · have t := outside_bit hi b
    simp [eq] at t
  · exact hb i b he
theorem unit {f : Nat → Bool} {m a k : Nat} (hs : Sat f m) (hb : Bad f a)
    (eq : outside m a = 2^k) : f (k/2) = (k%2 == 0) := by
  obtain ⟨i,hi,he⟩ := hs
  cases b : a.testBit i
  · have z := outside_bit hi b
    rw [eq,Nat.testBit_two_pow] at z
    have h := of_decide_eq_true z
    subst i; exact he
  · exact False.elim (hb i b he)
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)

def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (w : Nat) := readBits 8192 w
def rup : Nat → Store → Nat → Nat → Bool
 | 0,_,_,_ => false
 | n+1,s,a,code =>
   let m := get s (code%32768)
   let d := outside m a
   if d=0 then true
   else let k := d.log2
        d == 2^k && rup n s (augment a k) (code/32768)
theorem rup_bad {f : Nat → Bool} (n : Nat) (s : Store) (h : Good f s)
    (a code : Nat) (bad : Bad f a) (ok : rup n s a code = true) : False := by
  induction n generalizing a code with
  | zero => simp [rup] at ok
  | succ n ih =>
    simp only [rup] at ok
    split at ok
    · rename_i z
      exact conflict (h _) bad z
    rename_i nz
    obtain ⟨eq,rest⟩ := Bool.and_eq_true_iff.mp ok
    have t := unit (h (code%32768)) bad (beq_iff_eq.mp eq)
    exact ih _ _ (bad_extend bad t) rest
theorem rup_sound {f : Nat → Bool} (n : Nat) (s : Store) (h : Good f s)
    (a code : Nat) (ok : rup n s a code = true) : Sat f a := by
  apply Classical.byContradiction
  intro no
  exact rup_bad n s h a code (bad_of_not_sat no) ok

structure Step where
  word : Nat
  count : Nat
  code : Nat

def build : Store → Nat → List Nat → Store
 | s,_,[] => s
 | s,i,w::ws => build (put 15 s i (val w)) (i+1) ws
theorem build_good {f : Nat → Bool} (s : Store) (h : Good f s) (i : Nat) (ws : List Nat)
    (hs : ∀ w ∈ ws, Sat f (val w)) : Good f (build s i ws) := by
  induction ws generalizing s i with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    · exact insert 15 h i (hs x (by simp))
    · intro w hw; exact hs w (by simp [hw])
def initial (ws : List Nat) := build (.tip (val (ws.headD 0))) 0 ws
set_option maxRecDepth 8192 in
theorem initial_good {f : Nat → Bool} (ws : List Nat) (hne : ws ≠ [])
    (h : ∀ w ∈ ws, Sat f (val w)) : Good f (initial ws) := by
  apply build_good
  · intro i
    cases ws with
    | nil => contradiction
    | cons x xs => exact h x (by simp)
  · exact h

def run : Store → Nat → List Step → Option Store
 | s,_,[] => some s
 | s,i,t::ts =>
   if rup t.count s (val t.word) t.code then
     run (put 15 s i (val t.word)) (i+1) ts
   else none
theorem run_good {f : Nat → Bool} (s : Store) (h : Good f s) (i : Nat) (ts : List Step)
    (out : Store) (e : run s i ts = some out) : Good f out := by
  induction ts generalizing s i with
  | nil => simp [run] at e; subst out; exact h
  | cons t ts ih =>
    simp only [run] at e
    split at e
    · rename_i ok
      exact ih _ (insert 15 h i (rup_sound t.count s h (val t.word) t.code ok)) _ e
    · simp at e
def fits (s : Store) (os : List (Nat × Nat)) : Bool :=
  os.all fun x => get s x.1 == val x.2
def check (ws : List Nat) (ts : List Step) (os : List (Nat × Nat)) : Bool :=
  if ws.isEmpty then false
  else match run (initial ws) ws.length ts with
       | none => false
       | some s => fits s os
theorem check_sound {f : Nat → Bool} (ws : List Nat) (ts : List Step) (os : List (Nat × Nat))
    (h : ∀ w ∈ ws, Sat f (val w)) (ok : check ws ts os = true) :
    ∀ o ∈ os, Sat f (val o.2) := by
  unfold check at ok
  split at ok
  · simp at ok
  rename_i hn
  have hne : ws ≠ [] := fun e => by subst ws; simp at hn
  split at ok
  · simp at ok
  rename_i out e
  have g := run_good _ (initial_good ws hne h) ws.length ts out e
  intro o ho
  have z := List.all_eq_true.mp ok o ho
  rw [←beq_iff_eq.mp z]
  exact g o.1
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
def gather (ss : List (List Nat)) (is : List (Nat × Nat)) : List Nat :=
  is.map fun p => (ss[p.1]?.getD [])[p.2]?.getD 0
def indexOK (ss : List (List Nat)) (is : List (Nat × Nat)) : Bool :=
  is.all fun p => decide (p.1 < ss.length) && decide (p.2 < (ss[p.1]?.getD []).length)
theorem gather_sound {f : Nat → Bool} (ss : List (List Nat)) (is : List (Nat × Nat))
    (good : ∀ s ∈ ss, ∀ w ∈ s, Sat f (val w)) (ok : indexOK ss is = true) :
    ∀ w ∈ gather ss is, Sat f (val w) := by
  intro w hw
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok p hp)
  have a := of_decide_eq_true ha
  rw [List.getElem?_eq_getElem a,Option.getD_some] at hb ⊢
  have b := of_decide_eq_true hb
  rw [List.getElem?_eq_getElem b,Option.getD_some]
  exact good _ (List.getElem_mem a) _ (List.getElem_mem b)
end Q7Rup

namespace U25NextBalanced
open Q7Rup
def ws : List Nat := [0x22c00c004, 0x24c00c004, 0xd7a888400c004, 0x10e004, 0xe005, 0xdeb89200ca05501a8030010005, 0x1bd703281600920290120050010005, 0x6f5c0aa0440120074010005, 0x6f5c0aa04d01a8090010005, 0x1bd7d7a82a00d004901c00a4010005, 0x1bd7054019c0b005002480a4010005, 0x6f5c0aa04401a80b4010005, 0xa4012005, 0x6f5c0880350148064018005, 0xb401a005, 0xdeb82a00ca03801680a4028005, 0x37ae04401680a4028005, 0x37ae06502680a4028005, 0x1a807402a005, 0x6f5c0ca05501680a4032005, 0x6f5c0c204f01680a403e005, 0x248014809c04a005, 0x1680a404a005, 0x1a80a404a005, 0x3280a404a005, 0x2a003480a404a005, 0x37ae05502480d405a005, 0xdeb81d00d8068032811005a005, 0x66302300980308154070005, 0x2a813408a005, 0x32813408a005, 0x29006802c0134092005, 0x5200d006502c0140092005, 0x2900710328160092005, 0x3e01cc0c105f02f01700b7053028013e08e044021c080006, 0xa4012007, 0x1780a404e007, 0x1b80a404e007, 0x3380a404e007, 0x6f5c0c204f0178080018008, 0x9402a00d006701b80a4032008, 0x9402a00d00300148098048008, 0x4a01500380148098048008, 0x4a015006801b80a4048008, 0x4a015006801c00a4048008, 0x33760a803400e004c008, 0x9702500a803380dc052008, 0x5200d006102c012408c008, 0xa4032009, 0xa80510124074009, 0xa2009, 0xa8051026010c009, 0x112009, 0xa603300d806102a813408800c, 0x67a415c06e01f00c004c00e, 0x7c02e00f, 0x4c80e4032015, 0x12a015, 0x5580ec05e02c015c08c016, 0x4c80e4032017, 0x13008a0430078038018, 0x6630130018, 0x492018, 0x1c80d4052019, 0x1c80dc052019, 0x3c80e4052019, 0x3081640aa019, 0x6634462221051021803c01c, 0x198d04f027003c01c, 0x198d060828403c01c, 0x37ae06102a80d405a01d, 0x30817c0ae01f, 0xb003800c205c02b815409e020, 0x142021, 0x68ff3760f807901e0074022, 0xcf466ec144022, 0x35ea023, 0x4a015003801800a404c024, 0xdeb81f40f20650268110052024, 0x6f5c10207d0340194088024, 0x1c80a404e025, 0x1a80b4052025, 0x3280b4052025, 0x3280d4052025, 0x1a40ca025, 0x14a025, 0x1b80bc052027, 0x3380bc052027, 0x3380dc052027, 0x3480e4052027, 0xcf486b817c0aa047019c052027, 0x19c08e027, 0x1a40ce027, 0x1bc0ce027, 0x1dc0ce027, 0x14e027, 0x66ec150028, 0x6f5c0f206502a813405a029, 0x960062029, 0x1c80dc06a029, 0x3c80e406a029, 0x6f5c0f206c032811006a029, 0x3c80e406e029, 0x1b0bd2081a4092029, 0x348207203881a80d2029, 0xd7a81e40d2029, 0x6b01d80bc056829011802c, 0x6b01d80bc05682a814802c, 0x11083b01780b005702b414802c, 0x67a415802c, 0x4ba02c, 0x21d0da02e016a0ad055821806802d, 0x6a7419807d032818408802d, 0x36819409a02d, 0x5c010007103701a009a02d, 0x3881b409a02d, 0x3881b40ca02d, 0x3e81c40da02d, 0xdb3ea742e00d106482000fe02d, 0x56829411a02d, 0x4001820be05c02bc1580a6050023808002e, 0xa804c8258124013809802e, 0xa804c8258124033009c02e, 0x6b81dc0be057829811c02e, 0x67a415c02e, 0xa804c8258124033819802e, 0x3881bc09e02f, 0x97015e02f, 0xb802000e206e03601a00a0030, 0x1af5cf4823c10e08003881b00d0030, 0x6d01780b805a8290126034, 0xda03d01780b805a8290128034, 0xda03d01700b505902b4128034, 0x22107903a81cc0bc05c02d41640ad0510270130034, 0x6854168034, 0x4ca034, 0x685416c036, 0x9240b2039, 0x4081e40ea039, 0x172039, 0x1a410e004001700b5056828008003a, 0xcdd832009003a, 0xcdd833009803a, 0x1b0bd2083a81c008103e01c80e203a, 0x6a6b37603a, 0x3b, 0x17e03f, 0x2480e004001820b804e82640c0040, 0x2480e004001fa0c105c02800c0040, 0x8003781820b704f826411c040, 0x1b670e004001e40c105c02b413e040, 0x36ce0f907903a01b00c105b82d4140040, 0x7002000c105f02e0140040, 0x13207002000c105f02e016a040, 0x7002000c105f02f0170040, 0x960182041, 0x1a40ca045, 0x18a045, 0x1a40ce047, 0x6904190048, 0x14409e049, 0x1840a2049, 0x1c40a2049, 0x2000f107403341920c4056821c0e004c, 0x8841d80ce066831011204c, 0xe603b01a00cd065031011804c, 0x11083b01a00ce066831011804c, 0x7301ca0cd065032415a04c, 0x6a7419804c, 0x1c40a204d, 0x9602e00f003881b80d004d, 0x7c02000f1074033416004d, 0x1a9d077839c0e004e, 0xe703c41ce0de067832411c04e, 0xd4e87381e20e706f032411c04e, 0x6a7419c04e, 0x1c40a204f, 0x6bd44b017007c03c00d004f, 0x1af512c03e01e0050, 0x6b241a8054, 0x3e81840ba055, 0x6b241ac056, 0x510218100058, 0xd6487e02000f907402e00c2059, 0x35eba4107883a40c2059, 0xd7ae904190059, 0x1b2059, 0x1be05f, 0x1af5d1f87802000d80678334140060, 0xf004001c20dc06c0340140060, 0x6bd41c0060, 0x1b6715005c01e407203881b00d0061, 0xd7a82040e2061, 0x9601c2061, 0x6bd40cc064, 0x6bd41c8064, 0x6bd41cc065, 0x6bd41cc066, 0x1bc0d2067, 0x1dc0d2067, 0xcf486b817c0aa04701c40de067, 0x1d2069, 0x36ce06b, 0x1de06f, 0x35eba41d1f87c02000f9078834015a070, 0x7f83e41e20e706c034016a070, 0x6d9c4b01f0080039c19a070, 0x6d9c1e0070, 0x542070, 0x1b6704081e40e4071, 0x66ec1a2071, 0xa801e2071, 0x1b6707e03c80f8072, 0x35ea073, 0x6d9c1f0078, 0x6bd40fc07c, 0x14409e04e0248114086, 0x2210510248114086, 0x118828813a086, 0x10e828813e086, 0x1ac7cdd8344192086, 0x324112087, 0x116087, 0x27c11e087, 0x2bc11e087, 0x31c11e087, 0xa804c8258124033011e087, 0x33c11e087, 0x126087, 0x5b826412e087, 0x1108278138087, 0x1140304142087, 0x7201d00cd0648318188087, 0x8881d00e706a8340192087, 0x8a41a00b00500238118088, 0x8b41a00b00500238118088, 0x7201f20d00648318188088, 0x7201d00d80680324188088, 0x7201d00e706c033c192088, 0x11a089, 0x324132089, 0x142089, 0x21d04f027012408a, 0x22104f027012408a, 0x11a08b, 0x11e08b, 0x15608b, 0x19608b, 0x8841b80bc050027412808c, 0xd603b01780b005682a814808c, 0x2480d603c41ca0bc05a82b415408c, 0x11e08d, 0x2b413a08d, 0x14208d, 0x33415a08d, 0x14208f, 0x33c15e08f, 0x36c0be05c02dc14c093, 0x19406a0270130095, 0x5a8274132095, 0x6a82d413a095, 0x6d81ec0be05c02dc14c096, 0x492098, 0x304142099, 0x6bd4142099, 0x6082e416a099, 0x6082e416e099, 0x7c8304172099, 0x7201f20e80680324188099, 0x7c8364192099, 0x30414209d, 0x70837419a09d, 0x3bc0fe070037c1ac09e, 0x30414209f, 0x12e87802000e106e03601a00a0, 0x3841820a1, 0x1a20a1, 0x3bc0fe070037c1ac0a1, 0x8841e40f107503a41920a2, 0x22107e83981c80a2, 0x35ea0a3, 0xd6039419a0bc05802b41540a4, 0x7282d415a0a5, 0x124039416a0a5, 0x11103b81d00e706b833c16e0a6, 0x4b20a8, 0x4ba0ac, 0x6082f416a0ad, 0x4921c0080030416a0ad, 0x1af507083641920ad, 0x7883b419a0ad, 0x7883b41ca0ad, 0x7e83b41ca0ad, 0x35eba3f07883b41cc0ad, 0x7e83c41da0ad, 0x6082fc16e0af, 0x7883bc19e0af, 0x7f83bc19e0af, 0x7f83c41de0af, 0xf804001e20ee07603a01a00b0, 0x1820b1, 0x6c816c0b3, 0x4ca0b4, 0x6082e416e0b5, 0x7c83041720b5, 0x7a83941aa0b5, 0x7e83d41aa0b5, 0x7c83d41ca0b5, 0x7e83d41ca0b5, 0x7e83e41ea0b5, 0x2210fc04001f20e807283601700b7, 0x7c83041720b7, 0x7f830417e0b7, 0x7c83dc1ae0b7, 0x6bd43f010007c83541920b8, 0x3fc1be0bf, 0x3900e806c032418c0c4, 0x6a83341920c5, 0x7283341920c5, 0x7283541920c5, 0x73833c1920c7, 0x77833c1960c7, 0x34419a0c9, 0x3c41a20c9, 0x7c83641aa0c9, 0x7c83641ae0c9, 0xd7a83c41d20c9, 0xd7a83e41d20c9, 0x72819c0cb, 0x3841a20cd, 0x7083741aa0cd, 0x7e83841ba0cd, 0x7c83841b20d5, 0x6bd41cc0e4, 0x1ce0e5, 0xa841de0e9, 0x35ea0eb, 0x5420f0, 0xdb383f81f80f2, 0x35ea0f3, 0x6bd41fc0fc, 0x37ae119, 0x37ae129, 0x37ae149, 0x37ae14d, 0x37ae157, 0x37ae161, 0x37ae171, 0x442195, 0x4421ad, 0x43a1af, 0x4521af, 0x4421b3, 0x4421b5, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4401c9, 0x4521c9, 0x45a1c9, 0x4421cb, 0x4421cd, 0x43a1cf, 0x43a1df, 0x45a1e1, 0x4381f1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4501f9, 0x4601f9, 0x9704b0248, 0xa804b8258, 0x33cd9bb, 0x6bd75399bb, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x36cdaf5, 0xd7ae8544ba22809403e41820b605400e0052007, 0x1af5cdd88a01f20bd05c02dc15a0a8043010005a008, 0x6d9c38010007903041700b7051010000c004, 0x35eb9e912c07002000c105c02dc08002c, 0xd7ae6ec38010005b82a0080007, 0xd7ae6ec4b81c105c02dc080007, 0x67a435c0be055029811c02e, 0x1af5cdd8a844ba1c105b82d410c04001c80a404e006, 0xd7ae6ec5421c106082e016e0b50540098010006, 0x35eb9bb0f804001600a801b8098048008, 0x1af5cdd83041700b605a82a005a025, 0x35eb9bb0e003041580a8, 0x6bd73761f006082b40d2029, 0x6bd44b82580e0030416a0ad, 0x1af5cdd89602020c1, 0x6bd73762a112e870016a0a80340100048008, 0x1af5d2087001820b505682a0052009, 0xd7ae6ec3800c105c02d4150025, 0x6bd737622006082d4150025, 0x35ea2580b803c00c2029, 0x6bd737622006082d4150061, 0xd7ae6ec4400c105401c40c2024, 0x6c2f5ea26412c09203e01000788324160070, 0x6bd737622006082a00e0061]
def ts : List Step := [⟨0x35eb9bb1100304150061,37,0x13f016603b40780042017002e405d0106007c02d80bc00c3000601b8029801700a2066806000d2033802180cc819802b605f00c1017b030005f80258118009804740300168⟩, ⟨0x35eb9bb1100304150025,28,0x310042804400280060041801f0178018401b80298051010c065c0ab017c02fc012c08c004c0136064c08e8191032005900b88060⟩, ⟨0x68544921c009404001820ad05401a0052024,6,0x1f802c010c00c0090003e⟩, ⟨0x1af5d20870025010006082d415a0a805001a0052024,7,0x22c016008c032a026c08e8091⟩, ⟨0x1af5d0a8920380128080030415006803000a4048008,12,0x270055004c009401160220016002b0136047408980be⟩, ⟨0x1b67d0a87002000f2060828808003901a80a400c004,4,0x110061c031808b⟩, ⟨0x1af512407002000c105c02b413209204502180c0040,6,0x6c0093012c04600a98184⟩, ⟨0x1af5cdd88801820a8,63,0x19403a009d018403b402c019b028c022005900d60214042c0d1804d034400cc09080dc000602340008000001800c4011803400640684043012e034001b80bc019f033c044c05f019d032206400b8816802c805580be0183030202400a98184030005f8025811800980188030012c0136064c08e8091⟩, ⟨0xd7a8884052009,3,0x80060023⟩, ⟨0x6bd73761c006082a0070007,32,0x30a00b80b980c20094064402a0069005a01340ab017c02fe05f40bd015300c406940d20190004a02200c48193013604740bf004b023001300300091⟩, ⟨0x35eb9bb0e00304150007,81,0xb5009002b80a280b40276033406a0154026a021008100b3027405d80b6808d033005cc0b8006800ce02f8042818e0056044c084010e01fe012408a0099032c023008f804a010c021c033006301160698012812d011006240c8015602b4056c0be017f02fa05e80c18181012005400a980d5019406100c1017b030005f80258118009804b004d8193023a05700b00161034a06900300091⟩, ⟨0x35eb9bb0f80304150069,15,0x5e408f00d0032201a006a80ca030806000bf004b0230013008e8060⟩, ⟨0x67a44421b60d704a01820b8054028810c0680148090010007,15,0x62c07b00f501b20404093807c0048017c0440029005605f8031011d⟩, ⟨0x6bd73760c105c02dc150004,52,0x19004e005500cf02a8048c09200f901ea03d006c80a80104046408f80c2018601bc043005200a20478037018a02b606100bd817e0258026c08e815d02c201540d481a802e605880b1815f02ca069c0010003034a0690030004b009804600ab017c⟩, ⟨0x35eb9bb06082e0150004,31,0x1b80c78178010c00f80318040005a009404401aa035205580be017e00960460026011d034a0180001815f02c4058c0d4017302ca069c00101a4⟩, ⟨0x1af5cdd8304150004,25,0x86025e014c04400c2004a0098016802c011606ac0d4017302ca069c001015602f805f80258118009806940d20060⟩, ⟨0xd0ae6ec1820b905401a0010005,11,0x4240830086002a005c016802c011605580be0060⟩, ⟨0x35eb9bb06082a00d0025,69,0x10d026c0234011014f001203c806c807b00a0017c07e00fb01de03d8093807f02ee057c0c6806a00d601b0083816702c605940440125010404180a88192005c053808f817802f2021806100c300da01b800b8018002c01540ab017c02fe05f40bd012c0136064c08e815d02c200100d681ac034a0690030017e009604600260091⟩, ⟨0x35922210db05582000f907283041700b705a82bc14c09904381d80b004602000d005c016,20,0x12a03cc05d81030074020c05a811a023e04e403c010501c0039406f0161020e04cc0808127⟩, ⟨0x6bd75939e911087042ac10007c83041700b704c81900b004001a00a404e016,21,0x5a01ec03d406c81af0202049c03e005e00b6015c06100c30230017c043017e02be05940b10163⟩, ⟨0xd7a83e41920c105b82d4132040,6,0x4b810d028e054c0c20107⟩, ⟨0x6bd737624906082a00d0034,43,0x67c0c801b0000c027c0d8804a0076010401c0089020c00f80ac817f02fa05e80a9818202f6060004d8193035a06b00148062023a00b0044002b035c05580be01a503480180043017e009604600260091⟩, ⟨0x35ea2580f805202000cd0328160092005,4,0x19c00840620184⟩, ⟨0xd7ae6ec3e00c806082a00d0034,32,0x1a001e405100a00014015c06101b3011c007c05c809f02ae06000bf004b023001300c981ac005206b80ab017c00c404740d281a400c0021c0d90091⟩, ⟨0x35eba9d12c08a439017006683241880b0056828010e068,11,0x51805880e801d802bc07080e301d403f80a100dd⟩, ⟨0x6f5f5eba9dcf489604421c80e084001920c105c02dc16a0ad050025410e06801680a404e005,32,0x44038009380f300f8041009d0057029c02cc06100c3003a004405401b5013a004001c815b030404b004d800400be047c0b2817702ce037807200dd⟩, ⟨0xd7aeb244901b405e02e016a0940268114068005,7,0x20c098811b0166030c00e801e⟩, ⟨0x2480da03941aa0bc05c02d4128034,3,0x20c098811b⟩, ⟨0x37afaf5d4e892045a1b406a83241780b805a82c015a0a004a0238110079034013407203401680a4048005,19,0x3ac03b807601060228099001b01a8035c038804e018606e00ad8153030803540db8182⟩, ⟨0x37afaf5d4ee7a44b024811686d035c0cc06483041700b7050025011c08803c81a0072034014809c048005,28,0x2a201f4095012902a801ec093813400f8020c02b811b0184030c03080b303720608096005f010e01b808f811e02f002180bf00a8⟩, ⟨0x1bd7d7aea773d225812408b43681ae06603241820b805b828012808703c81a0072034014809c048005,14,0x40807301a2034007101ba03080354031008700dc05e006e80a8⟩, ⟨0x1af5cdd88b43e01c106603241820a8050021c0d0034,63,0x1cc0cd8035033002f809080b3012e04e80a3804a037606dc054015802b605fc0be817a03060604048015303080608096009b02c200b0043800e023e057c0b2817702ce06d80b5011e00dc05e00d90086011000ac01481ae02ac01880d681a502fc06b00d2019300c004740258118009805ec0be0091⟩, ⟨0xd7ae6ec45a1f00e083241820a8050021c0d0034,63,0x23c027810f010001d003f00b001f0033803e00e6015e053406180e001be038c09f009d01d406d407f0142037806d806e815b030606040480150030803540bd81800258064c0d681ac00520188044002b035c05580be01a503480180037011f023c05e00d9011d010c05f80258118009805a80b28091⟩, ⟨0x6bd73762a012c078019a0c906082dc16a0ad05001c40d8068,20,0x12e051c05880af0178048405f00bf01a6056c0be017f02fa05e80a9818401aa05ec04d8193⟩, ⟨0x3617af513209604901f00800324160070,3,0x66c0678184⟩, ⟨0x1af5cdd8a804b01e0070837419a0c906082dc16a0ad05001c40d002d,7,0x35003a814b037c054c0c200d5⟩, ⟨0x6bd737622d0f807041920c105402800d0034,51,0x25c0a380b2015202a00e000bd024202f80cc00d301b806300de815b02a606100bd809b000806b001480620058022001581ae02ac05f00d281a400c002180bf004b02300130037011e02f006fc0d90087032604b008e8183030202400b78091⟩, ⟨0x35eb9bb11687c03820c906082a00d0034,40,0x1a606600c600be01cc044c08701110382056c04d8004035800a4031002c011000ac0d7015602f806940d20060010c05f80258118009805e00df81b2010e064c096011d030606040480091⟩, ⟨0xd7ae6ec3800c105401c40d0034,21,0xd3033006500d0815602b605f004d8193034a069003001ae010c05f80258118009805e00d9011d⟩, ⟨0xd7ae6ec3e00c906082a00d0034,13,0x1c202cc070c0df8183030202400960193023a021c0d90091⟩, ⟨0x6bd73760c906082a00d0034,70,0x88011c015a02b00578027022e03e803e015200de0458093813801ce03f407f8049033003040e18099011802580d0816702dc05b40b9017302ea05c00e2015b02a0054c0c2017b0300026c0c9815d02c206b4044002b00be00a40d7015602f801880d281a400c0021c007006e0358047c08f017803640474043017e009604600260091⟩, ⟨0x35eb9bb06082a00d0034,30,0x61002000b6028401781a102ce05d40da00b9013e07140d90157030005f802581180098064c0d60029035c05580be0062023a06940d20060⟩, ⟨0x1af50a401a00c2058024809c010005,5,0xc20040016c050802f⟩, ⟨0x35eb9bb0640304150068,48,0x2de04480b3014a0298052408981a1017c071c059808e0034007c05c809f02ae06080bd818002fc012c08c0193035800a4031004a00c805fc0be817a02a601300370178007c00fc0e3002c035c05580be01a50348018008e8091⟩, ⟨0x35eb9bb0e08304150068,64,0x250066003d8127017c040003e01210290015c09b00a7011c03080618008000a02cc09d017702be059c0b2815b030405ec0c9816b02d806b4044002b02fc012c08c005f0052018808f000e00dc05e001f003f023a06b00a381c8009401900e3002c035c05580be01a5034801800bf817d02f4054c0260091⟩, ⟨0x1bd7d7ae7a449022108003c41d80e806803341820b7046015406a02d014809c048005,19,0x5780b8007b0256049c094010000f8029802b809d0184002000580050258069402f800e⟩, ⟨0x1bd7d7aeb273d224811084001f20f106683241820b805b82b406a02d014809c048005,21,0x141014a029009580ab01da04f00b9816902ec051009e813a0166072809100fe025805b00a38143⟩, ⟨0x1af5cdd8304150068,63,0x350038001e024c0308095805d019601c806000cc02e605d809d00b3001002a00e58143033006840e48147039004780370178009400f8032003f038c02200160029005606b80d6815602b605f00bf817d02f4054c0c200d5030405ec0c0017e0096046002600620258064c08e81a5034801800d60091⟩, ⟨0xdebebd753ba15150096049023111108743f01c808003e41d00e70680324182065030811006a0290138054010005,28,0x27804f40a0007a015e005002b0044007a04b804400da01b6042c098013701d2051009d00b3002400340028118030400380370179⟩, ⟨0x1bd7d7aea7742a24811888a044422110e87202000f9064830415006903080a404e005,53,0x115028a04ec07700ad015e00500218007003802cc073810801fe03c409d0099011804c00430087039a003c04e00c50184017002c81550230060804d81a5019200640a180cf02da05b80b3817600dc04780bc80d000d003540c000ca0308030408e8091⟩, ⟨0x37afaf5d4ee85449022810e87203801b40d604001f20e006483041700ad034818408003401680a4010005,42,0x8a8145027603b805680af0028011401e8007002602700a680c301f401bc073810801fa03fc07880990118047c04300870192033c00c80d000d003540c000ca030805b40b700b3027405d80c10091⟩, ⟨0x35eb9bb1240304150061,94,0x1b0037024e024801d0047013402d401e0186028a03dc051810c018e02780630136014e023804e80c201860220023000800160014031803f039e02cc05b813a011600a80e700c102ac05640be018202f6018804d819302ba05840b601a503480324025006902fe05f40bd015302e005c800c8143019e02340338183030202400b5017402ce05d40bb017303500478007006e02f2034003401cc01aa06000bf004b0230013003000ca030804740d60091⟩]
def os : List (Nat × Nat) := [(413,0x35eb9bb1100304150061), (414,0x35eb9bb1100304150025), (415,0x68544921c009404001820ad05401a0052024), (416,0x1af5d20870025010006082d415a0a805001a0052024), (417,0x1af5d0a8920380128080030415006803000a4048008), (418,0x1b67d0a87002000f2060828808003901a80a400c004), (419,0x1af512407002000c105c02b413209204502180c0040), (420,0x1af5cdd88801820a8), (421,0xd7a8884052009), (422,0x6bd73761c006082a0070007), (423,0x35eb9bb0e00304150007), (424,0x35eb9bb0f80304150069), (425,0x67a44421b60d704a01820b8054028810c0680148090010007), (426,0x6bd73760c105c02dc150004), (427,0x35eb9bb06082e0150004), (428,0x1af5cdd8304150004), (429,0xd0ae6ec1820b905401a0010005), (430,0x35eb9bb06082a00d0025), (431,0x35922210db05582000f907283041700b705a82bc14c09904381d80b004602000d005c016), (432,0x6bd75939e911087042ac10007c83041700b704c81900b004001a00a404e016), (433,0xd7a83e41920c105b82d4132040), (434,0x6bd737624906082a00d0034), (435,0x35ea2580f805202000cd0328160092005), (436,0xd7ae6ec3e00c806082a00d0034), (437,0x35eba9d12c08a439017006683241880b0056828010e068), (438,0x6f5f5eba9dcf489604421c80e084001920c105c02dc16a0ad050025410e06801680a404e005), (439,0xd7aeb244901b405e02e016a0940268114068005), (440,0x2480da03941aa0bc05c02d4128034), (441,0x37afaf5d4e892045a1b406a83241780b805a82c015a0a004a0238110079034013407203401680a4048005), (442,0x37afaf5d4ee7a44b024811686d035c0cc06483041700b7050025011c08803c81a0072034014809c048005), (443,0x1bd7d7aea773d225812408b43681ae06603241820b805b828012808703c81a0072034014809c048005), (444,0x1af5cdd88b43e01c106603241820a8050021c0d0034), (445,0xd7ae6ec45a1f00e083241820a8050021c0d0034), (446,0x6bd73762a012c078019a0c906082dc16a0ad05001c40d8068), (447,0x3617af513209604901f00800324160070), (448,0x1af5cdd8a804b01e0070837419a0c906082dc16a0ad05001c40d002d), (449,0x6bd737622d0f807041920c105402800d0034), (450,0x35eb9bb11687c03820c906082a00d0034), (451,0xd7ae6ec3800c105401c40d0034), (452,0xd7ae6ec3e00c906082a00d0034), (453,0x6bd73760c906082a00d0034), (454,0x35eb9bb06082a00d0034), (455,0x1af50a401a00c2058024809c010005), (456,0x35eb9bb0640304150068), (457,0x35eb9bb0e08304150068), (458,0x1bd7d7ae7a449022108003c41d80e806803341820b7046015406a02d014809c048005), (459,0x1bd7d7aeb273d224811084001f20f106683241820b805b82b406a02d014809c048005), (460,0x1af5cdd8304150068), (461,0xdebebd753ba15150096049023111108743f01c808003e41d00e70680324182065030811006a0290138054010005), (462,0x1bd7d7aea7742a24811888a044422110e87202000f9064830415006903080a404e005), (463,0x37afaf5d4ee85449022810e87203801b40d604001f20e006483041700ad034818408003401680a4010005), (464,0x35eb9bb1240304150061)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 413 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x24611388823b11cb8e306ec35616c0b00500224110087043420c0f0870c3721b00d786ac3541920ad846c23411907e837417a0b905b82c41600ab0528284108083041020410007903781a00c206002f015409e048022010c08403d01c80c805c02100f002400e006 else (if page<2 then 0x48a24111ea8f146fa2e91688b244e226512c89343f21e90f086f427a105078834418a098fc67d63db1db4ecc7643b09d78e9c7323769bacdd46e93741b50d9e6cd3651b24d6a6b234e9a60d2e69134799e0ce867332f9934c625e72cc9514a4e52529093e492a48f else 0x757ba8dd02e7a70737f9bfadf56f9b791ba2dc66ddb5b5a72d2a692b469a32cf566bb329978caf64f3205900c7662f2ffd7fcbfa5fa2f65784bbe5c72cc5660b2058c2c255faade56dab2d544a9e546a98d4b8a4c52128f546e9da4d1267d2f49704b4a57d246920)) else (if page<5 then (if page<4 then 0x93bc91a47923691748aa44b21d90cc862429213905c82a3f91fb8f947c23cd1e48d946c633b1928b9c59e2991448a1450628113e89d448623f0f586f43761890c285342660d505c82d414a07303881b404dffefe77d13e41eeef537a7bd35e8af387903c45dd8ec4 else 0xabc55d6ae9567aa5d44ea0f505a81d4029f14f7a7b53d29e54eea72d3929b74d4a67d32a98f4c6a60d2de96d4b5a5a52c695f4a7a52d2868c143aa16509a8093fe9ef4f5a78d3c49dfceca7293929c34dda6bb3579a9cd3a697336998cc9e5cf2c595d4ada51927a) else (if page<6 then 0xc32618f0c5860c2f61770a384bc22610b065831c1860bf05d82dc0ce03efdb7e8bf15f7efbd7dcbe75f36f997cabe4dedaf637abbd3de92f3f777baddd0ae53710b81dabed39686b3fd9e6ce966ab2bd8e2c6b5fcae9573eb995c1adf56f6b675b1ad756a6b2b590 else 0x1a08d03e81b403a00cffe7fb3f99fbcfd67e73ef9f6cfae7bf3dd9ebcf4679b3c39dbceb674b3a386ec3561a70d1865))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6264 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6264 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6264 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6264 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6264 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6264 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 5, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6264 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 389) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6264 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (i)-0) := by
  by_cases hh192 : i<192
  · by_cases hh64 : i<64
    · have h := origin0Pg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · by_cases hh128 : i<128
      · have h := origin0Pg64 ⟨i-64,by omega⟩
        rw [show 64+(i-64)=i by omega] at h
        exact h
      · have h := origin0Pg128 ⟨i-128,by omega⟩
        rw [show 128+(i-128)=i by omega] at h
        exact h
  · by_cases hh320 : i<320
    · by_cases hh256 : i<256
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
    · by_cases hh384 : i<384
      · have h := origin0Pg320 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := origin0Pg384 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6264) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg389 : ∀ k : Fin 24, 6588 ≤ seedRef (389+k.val) ∧ seedRef (389+k.val) < 6665 ∧ seedMask (389+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (389+k.val)-6588) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 389 ≤ i) (hi : i < 413) : 6588 ≤ seedRef (i) ∧ seedRef (i) < 6665 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-6588) := by
  have h := origin7Pg389 ⟨i-389,by omega⟩
  rw [show 389+(i-389)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6588 ≤ i) (hi : i < 6665) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7) (i-6588) := by
  simpa only [show 6588+(i-6588)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt7 (i-6588) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6665, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State7) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs389 : i < 389
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin7Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 52 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 52, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<52) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<52) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State8]
  by_cases h : i<6665
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6665 < 52 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6665) hj
    change Sat f (wantedMask (i-6665))
    rw [q]
    exact outGood f good _ hj
