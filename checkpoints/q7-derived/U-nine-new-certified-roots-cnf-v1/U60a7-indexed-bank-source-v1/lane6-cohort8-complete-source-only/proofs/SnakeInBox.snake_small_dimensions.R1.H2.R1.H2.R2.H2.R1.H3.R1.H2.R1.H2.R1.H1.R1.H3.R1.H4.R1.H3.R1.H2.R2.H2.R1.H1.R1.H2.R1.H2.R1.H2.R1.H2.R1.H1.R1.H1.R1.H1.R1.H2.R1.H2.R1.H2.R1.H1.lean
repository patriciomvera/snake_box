import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x22c00c004, 0x24c00c004, 0xd7a888400c004, 0x10e004, 0xe005, 0xdeb89200ca05501a8030010005, 0x4a01500790148098010005, 0x1bd7d7a82a00d004901c00a4010005, 0xa4012005, 0xb401a005, 0x2a80d402a005, 0x248014809c04a005, 0x1680a404a005, 0x3280a404a005, 0xa802500a803400a404c005, 0x4a015006701c00d4052005, 0xa804b012803380e0052005, 0xa802500a803400e0052005, 0x66ec2500a803400e005a005, 0x2a812408a005, 0x29006802c0134092005, 0x5200d005802a8140092005, 0x2900710328160092005, 0x8741f20f107383581920af050826010e006, 0xa4012007, 0x1b80a404e007, 0x3380a404e007, 0xdeb830015a0a804001a008203801680a4040008, 0x9402a00d00300148098048008, 0x4a01500380148098048008, 0x4a015006801b80a4048008, 0x4a015006801c00a4048008, 0x128054019c07003501800a404c008, 0x33760a803400e004c008, 0x9402a00ce04101a80b4052008, 0x9402a00f206801a80b4052008, 0x9402a00f206803380dc052008, 0x15004a015006801e80e0052008, 0xcdd89202500a803c8194070008, 0x5200d005802a8134092008, 0x5200d005702a813c092008, 0x35eba9d0a403c41da0ad0340160092008, 0xd4e85201e20d10340160092008, 0xa4032009, 0x42009, 0x1a4052009, 0xa80510124074009, 0xa2009, 0xa8051026010c009, 0x112009, 0x9a02d00e803c01c00d4048014, 0x6601b00a004c824c110018, 0xcc03601700a004c8250110018, 0x492018, 0x104042019, 0x9402a00d006501a80c0052019, 0x2080e4052019, 0xbc02000f20760340160052019, 0x9402a00f20710338184052019, 0x3c81640aa019, 0x3c81640ae019, 0x3c81840b2019, 0x35921c8074039c1a00c904401e40b2019, 0x920132019, 0xa0030008203e01a80b4052020, 0xd7a89600fa07902080b4052020, 0x97428008002080d4052020, 0xa0030008203e01b80d405a020, 0x97428008003c810406a020, 0x50018004101f00f0070020, 0x50018007f02080f0070020, 0x50018008002080f0070020, 0x50018008002080f8070020, 0x19e912405001c00c00560200082020, 0xb0038010006102c015409a020, 0xb0038010006102c015c09e020, 0x6d9f53a16007883b41c00ad04001840b0020, 0x1a9d0b003801ac0ce04001840b0020, 0x184082021, 0x4c0218082021, 0x11888841800a204c0218082021, 0xa2021, 0x142021, 0x1a1512483f41680a805100b4052022, 0x68ff3760f807901e0074022, 0xcf466ec144022, 0x35ea023, 0x4a015003801800a404c024, 0x4a01e20b10328104052024, 0x9703900e506c034019208703380a404e025, 0x1a80b4052025, 0x3280b4052025, 0x3280d4052025, 0x5680f405a025, 0x1b80bc052027, 0x3380bc052027, 0x3380dc052027, 0x19c08e027, 0x1a40ce027, 0x1bc0ce027, 0x1dc0ce027, 0x14e027, 0x66ec150028, 0x960062029, 0x2080e406a029, 0x2080e406e029, 0x3c8104072029, 0x1a4103901a4092029, 0x1b0bd2081a4092029, 0x2c4092029, 0xd7a89602e00f004001c40a0029, 0x348207203881a80d2029, 0xd7a81e40d2029, 0x67a415802c, 0x4ba02c, 0x21d0da02e016a0ad055821806802d, 0x2080f406a02d, 0x69042800c003e818407002d, 0xd0a830016808003c818407402d, 0x3e810407a02d, 0x5c010007103701a009a02d, 0x6d9c2e00f004001a009a02d, 0x3881b40ca02d, 0x5e82b415602d, 0xa804c8258124013809802e, 0x4001e20e8073834017c0af05302380e002e, 0x6b81dc0af055029811c02e, 0x67a415c02e, 0xa804c8258124033819802e, 0x2080fc06e02f, 0x3f810407e02f, 0x3881bc09e02f, 0xb802000e206e03601a00a0030, 0x6d01780b805a8290126034, 0xda03d01780b50590290128034, 0x6854168034, 0x4ca034, 0x685416c036, 0xdeb82000f206702c0140092038, 0x68542800c005b01fc0c2038, 0x19bb12e02a0082039, 0x172039, 0xcdd832009003a, 0xcdd833009803a, 0x1ac7d2083580ac03a, 0x1a4106002040c203a, 0x6a6b37603a, 0x3b, 0x9740da03d, 0x1fc0de03f, 0x17e03f, 0xe004001f20c105a82b4140040, 0x6904180040, 0x1b6704081c80e2041, 0x1b6704081e40e4041, 0xd7a82040f2041, 0xd7a8380102041, 0x960182041, 0x29006802c012408c044, 0x18e047, 0x6904190048, 0x14409e049, 0x1c40a2049, 0x35ea25807802000e2049, 0xa804c825812402b809c04c, 0x2000f107403341920c4056821c0e004c, 0xa804c8258124023c10e04c, 0x4420ec07203701a80d0066832011804c, 0x6a7419804c, 0xe703b81c20d9067831814204e, 0x6a7419c04e, 0x1c40a204f, 0x35ea0f004001c40d004f, 0x12405c010007103701b00d0050, 0x6b241a8054, 0x3c81840b2055, 0x6b241ac056, 0x510218100058, 0x600218100058, 0xd7ae904190059, 0x1b2059, 0x1b67d85e9042000f907903a01c20d805c02800e0060, 0xd7a83e41d00d506682e010e060, 0xd7a87802000d706a8340140060, 0xf003fc1c20dc06c0340140060, 0xf004001c20de06c0340140060, 0x6bd41c0060, 0x6bd40cc064, 0x6bd41c8064, 0xce065, 0x1ca065, 0x6bd41cc066, 0x3f81e40ee067, 0x1ce067, 0x5c01e008003881b80d8068, 0x1d2069, 0x36ce06b, 0x1de06f, 0x2000f1074038419a0ad0500238110070, 0x8003dc1e20e706c0324110070, 0x6d9c4c825812407c02000f2074034015a070, 0x35eba41d1f87c02000f9078834015a070, 0xd7a87c02000e8073838415a070, 0xf803e41e20ec074038415a070, 0x6d9c162070, 0x7f83e41e20e706c034016a070, 0x7f83e41e20e706f034017c070, 0xff07c83d01e20e806f83601a0070, 0x6d9c3e010007603a01a0070, 0x6d9c1e0070, 0x542070, 0x66ec1a2071, 0xa801e2071, 0x35ea073, 0x1ea075, 0x6d9c1f0078, 0x6bd40fc07c, 0x6bd41fc07e, 0x202081, 0x45a0d806802e01600a20500264110086, 0x4620d806802e01600a20500264110086, 0x45a0c80540260112086, 0x21d0510248114086, 0x2310510248114086, 0x32c0d604f026012e086, 0x118828813a086, 0x10e828813e086, 0x34c0e605b02a014e086, 0x7181f20e6070836418e086, 0x1ac7cdd8344192086, 0x31c112087, 0x324112087, 0x116087, 0x7403841ae0c9053025811c087, 0x2bc11e087, 0x31c11e087, 0x126087, 0x5b826412e087, 0x31c12e087, 0x1c80e203e41d00e706a0324132087, 0x5b82bc14e087, 0x67832418e087, 0x8881d00e706c0340192087, 0x7201f20e706c0340192087, 0x45a0d00580280116088, 0x8b41a00b00500238118088, 0x8c41a00b00500238118088, 0xcc03e41aa0b5050026412c088, 0x7201d00d00648318188088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x7201d00e506c0334192088, 0x11e089, 0x324132089, 0x142089, 0x22d070828412408a, 0x11e08b, 0x33415a08d, 0x14208f, 0x33c15e08f, 0x19406a0270130095, 0x6a82d4132095, 0x6d81ec0be05b82c814c096, 0x6e01800b905b02d0150098, 0x492098, 0x304142099, 0x6bd4142099, 0x5c82dc16a099, 0x7c82e416a099, 0x7c82e416e099, 0x7c8304172099, 0x7201f20e80680324188099, 0x3900f9078832418c099, 0x7c8364192099, 0x7c83841b2099, 0x37c0fe06002fc16c09e, 0x6d9c4921f108003e41e40e806c03041700a0, 0x12e87802000e106e03601a00a0, 0x3841820a1, 0x7083741b20a1, 0x35ea0a3, 0x8841e80ec07403941880a4, 0x124039416a0a5, 0x39418a0a5, 0x9741da0a5, 0x10e83e41e20e7067831816e0a6, 0x8a41ec0ee074039c18c0a6, 0x39c18e0a7, 0x3c01580a8, 0x4b20a8, 0x4ba0ac, 0x9701620ad, 0x10007c83941b00cd06482e016a0ad, 0x1af507083641920ad, 0x35eba3f07883b41cc0ad, 0x1620af, 0x7883bc19e0af, 0xf804001e20ee07603a01a00b0, 0xdb389201e20b1, 0x6c81680b3, 0x6c816c0b3, 0x4ca0b4, 0x7c82e416e0b5, 0x7e02000f907b03a01b00b5, 0x7c83d41ca0b5, 0x7e83e41ea0b5, 0x7c83041720b7, 0x7c83dc1720b7, 0x7c83dc1ce0b7, 0x6bd43f010007c83541920b8, 0xd7a87e02000f907403841aa0b8, 0xfc04001fe0f9074039c1b00b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x9741da0bd, 0x9703900e806c03401920c4, 0x7283341920c5, 0x7283541920c5, 0x7a83741aa0c5, 0x3b41ca0c5, 0x3d41ca0c5, 0x73833c1920c7, 0x73835c1920c7, 0x3bc1ce0c7, 0x3c41a20c9, 0x7c83641aa0c9, 0x7c83641ae0c9, 0x7c83841b20c9, 0xd7a83c41d20c9, 0xd7a83e41d20c9, 0x7083741aa0cd, 0xa844901f008003b81d00cd, 0x7f83841be0cf, 0x7883bc1ce0cf, 0x1f80fa03fc1f20e8072037c1b00d4, 0x7e83841ba0d5, 0x7c83841b20d7, 0x7f83841be0d7, 0x7e02000f907b03d01d00d8, 0x3fc1ee0df, 0x1b6708083c81e20e1, 0xd7a84041e20e1, 0x1b6708083e41e40e1, 0x6bd41cc0e4, 0x1ce0e5, 0xd7a83e41e20e9, 0x5420f0, 0x1b6708083e41e40f1, 0x35ea0f3, 0x6bd41fc0fc, 0x37ae129, 0x37ae135, 0x37ae141, 0x37ae149, 0x37ae161, 0x37ae171, 0x37ae179, 0x442195, 0x43a197, 0x440199, 0x45a199, 0x43a1a7, 0x43a1af, 0x4421b3, 0x4421b5, 0x43a1b7, 0x4621b9, 0x43a1bf, 0x4621c1, 0x4421c5, 0x43a1c7, 0x4381c9, 0x4401c9, 0x4521c9, 0x45a1c9, 0x43a1cf, 0x4501e1, 0x45a1e1, 0x4381f1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4421f5, 0x4381f9, 0x4401f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x9704b0248, 0xa844ba249, 0xa804b8258, 0x33cd9bb, 0x6bd75399bb, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x36cdaf5, 0x45a1c80e203a01c80d806a03401920b0056828011c088, 0x12c092025006901c00d4052026, 0x67a435c0be055029811c02e, 0x1af5cdd89602020c1, 0x35ea2580b803c00c2029, 0x6c2f5ea26412c09203e01000788324160070, 0x1af5cdd88801820a8, 0xd7a8884052009, 0x35eb9bb0f80304150069, 0x1af5cdd8304150004, 0x3617af513209604901f00800324160070, 0x1af50a401a00c2058024809c010005, 0x1af5cdd8304150068, 0x35eb9bb1240304150061]
def ts : List Step := [⟨0x1af5cdd89201820a8,70,0xa6015d0100053c0a500ae000a017805d8089001e0654099008d010e04b405a8115012e02e40928116017406840af018b0322062804e819703360668061805400e006380c6018902b80510068808e00d806480c8009202f205f80b8017f0338048800480720310034803781a001aa063c0c680550230015803300c4032604840ce8093⟩, ⟨0xd7ae6ec1820a8,30,0x8a0111021c042408401a2011c01500ce006c00e0030c0d00197031c06300c48192032002480ae0193031e063402a811800ac04840330093⟩, ⟨0xd7a88b43f01c408003e41d00d006482e0160099,12,0x2ae050007780db027004d408c010a0222043c0bb00fd⟩, ⟨0xdebebd742a24911687e03e81c407c83a01920c005401c0052008,46,0x9f014e017c033c05c00ce0122027005f80bb012c057402100220086014c0438089021804340d2010f0222042801b0108006a05780b0011800ac02600c780cc02b605700a200d1032601c80c400d2024205d80bc8093⟩, ⟨0x6bd742a24811888b42500f906c03401920b905802a014009902080b4052008,13,0xbf01e6008806f8087006603d008600fd007e04600bb0168⟩, ⟨0x37afaf5d0a88c44421f80f003e41b00d006002a0140098034819c070029,37,0x15301720364048809c008c011c097805d00a0021c00e800300400188008015e02c004600338098018600b40ad815c01a201c8091018801a401bc06a818f0188064c0908093⟩, ⟨0x19e90fc06f82000f907883a01ce0d806483001720b504f01c0052027,13,0x7f00fa017807e0089018e044c097012f019a06340a20065⟩, ⟨0x37afaf5cf488c445a22211088743f00f906c03241800b905402800d2029,60,0x1c0054405c810601b2024404e0096008c04cc021004000e8041c09580870350019402800e200ae03c802d80bf0176069c0d3015e02c0046003380980198056c0ae014401a201c80c400d2024205ac0b3016f02da05e40b701a5030005c403780d5031e03100c9802d018606340468093⟩, ⟨0xd0a888843a1f80dc06c828010007c83c41d00e706c032418e0c005c82a014409804401c0052020,22,0x4b0040020c041c095808701c004bc0710142023e031c0790098031e0510039018801a404840b3016d⟩, ⟨0x1bd7d7ae7a446222d111088443a1f807c83601920c005c82a00d2029,63,0x65803d8081012c0218022810401c604b0044805d01c204cc043801d0006054801000620020046c0a0013d017e055c0d500f901f40428081005201fc06a40af01600230019c04c00c3005a056c0ae014401a201c8091018801a401bc06a818f031a03100c9812102ca05ac0b6016a02d205d80b7008d⟩, ⟨0x1bd7d7aeb273d2231116888844221d0fc03e41920c005c82a00d2029,39,0x20803e008801b0012c0250048008401d402700b0013802e80570146024a051405a01ab011a05800b1009800e404880c400d2024206940c0017100de03540c780c4032600b4061818d⟩, ⟨0x35eb9bb06c8324150069,73,0x1702ae03d809e00a50202001005200a6011e022007380030096012802100b2009c02c004e00ba028c049405a016002c402600d28180005a06900b880cc018602b809a81ac02f805fc0bf017a02f6068c0c5818302fa0324091018801a404840ad805400e006380c6018902b80510068806f01aa063c0c680550230015803300c4032606440c50093⟩, ⟨0xd7a87e02000f907403601700b5,6,0x9b815d02ae04c40980138⟩, ⟨0x1af5cdd8324150069,66,0xc8089000404d000500bf006401680ca802200e801a004381ae01ac04e409c01ad015c04d40d601a5030606000b8817c02fa05fc0bf017a02f603240910072028806200ad80d101a401500378070005a030c0af015f031606380c6018902b8035406201930322062809080660130068c0c7818d00aa046002b0093⟩, ⟨0x33760a8034019c070007,4,0x42006800c0066⟩, ⟨0xcdd88741500a2034019c070035,9,0xde000200000d80003001e05780c58066⟩, ⟨0x35eb9bb10e82a00d0035,21,0xde0006000400000080030007c02e00bb036205780c580680130068c0c7818d00aa046002b0066⟩, ⟨0x37afaf50f803a0150068033010406a029,21,0xca0132027006d0122008406180160035003e00dc02e00bf017605780b0019301aa019c0908068⟩, ⟨0x35ea2580f807202800e807283601a00c902080d4052009,13,0xd0013203680210186027e00d407c802b005800c40c980d5⟩, ⟨0x6bd73760f906c0324150035,45,0x15b027004340a0010802b404ec0c30188011201c80300022004206d007280030178003c05e81b3030205e80b981b200d005780b0018b032002480ae01930242019804c01a3031e063402a811800ac06bc0a48093⟩, ⟨0x35ea2580b804041f2029,6,0xcc00ba02b605580ae0193⟩, ⟨0x6bd737621c07c83601920a8,41,0x9900360320018004f01ca000c009012200e40618084010c011a06b80c0817a02bc0640049015c0326035404c01a3031e06bc0a481b600cc04840b1818b0110021c0da818d00aa046002b0093⟩, ⟨0x1af5d0a89601f20b905a80a404e025,9,0x5b017601c8030018601120420097010c⟩, ⟨0x6bd44b024811080a404e025,7,0x2ec00d005b000401c80058186⟩, ⟨0x1af5cdd888415006801c00b404e025,8,0x3402ec001005b002405780c58066⟩, ⟨0xd7ae6ec1f20d806482a0070008,46,0x2c80bf032803dc07980eb01dc037008800d302b40348091818800e201c80dd00fd021404200dc816802ea05c40c28184030606080d701b80042007c0af01af029206d8033012102c6062c04381b5031a015408c0056⟩, ⟨0xd7ae6ec4c82480f804001920a8033813405a027,25,0x7801320678093807f00c6017c0b1818b03240640049019301aa048403300980346063c0c68055023001580d78093⟩, ⟨0xd7ae6ec1f20d806482a00ce008,57,0x129024c04a8062807900f0026406400e50006003000e01bc0150049005e00c1017a05780c80092031c06300c4815c032603540c50067035e02200390122011800d401c00980346063c0be8183035c02340dd8087036a063402a811800ac06d8033012102c6062c0a48093⟩, ⟨0x36cfa9dcf489744622290da06b82e010007b03a01ce0d006482e01600aa053028810c08003881a009a034,19,0x40003f007f01be020c04280aa027404700a08129023c031403c8078010e0634039017d⟩, ⟨0x1a9d12408742e00f9077839c16e0a604001c40d8068,7,0x2a8055811d018402b40a180c5⟩, ⟨0xd7ae6ec1f20d806482a00e2008,62,0x47814b037c035002c00ac0154050408f01bf00e603cc03d00d30132064c06a818a02d406dc0910035007006140b6018202ea05f40c181ae011a021c0da81b602c6052409a00bf011201a4032801c00b602ec0de8072011806ec04c01a3031e063402a811800ac05780c58067024206bc0330093⟩, ⟨0x6bd73760f906c0324150008,32,0x332033006881c002fa060c01a81ae007002340dd8192032002480c980980346063c0a481b600cc04840b1818b0110021c0da818d00aa046002b0093⟩, ⟨0x35eb9bb07c83601920a8,10,0x6f0003000200000040018038206dc08c0066⟩, ⟨0x9201f20ec07403941a00cd064831816a088,6,0xba00f8023204f008d0130⟩, ⟨0x1af5cdd83e41920a8,61,0x17a025204740a6815703860194044801c003c003000400f1010e01c804780e700060134021012a02880618026004a0162012402701980210027005d00ae022205180a38145016807080db014902bc05800b101630316064c0c8818a00ce048403300980346063c0c68055023001580d78093⟩, ⟨0x1af5cdd8324150087,48,0x1d203a80768090017401fc044803c007200e8032005f0048042001a80bb0290002c006815a01a4019400f8011000c0020001815e02c8062c0c80092035e01a8033009a01ae071006a80980346063c0c68055023001580c98093⟩, ⟨0x6bd737624907883a01920a8,51,0x55c09e803e027605d40bc0187016e055001280ae0174024002380fd021400ec01e803c006c00ac084003502bc05800c5815c032206280d7806a00cc03940c80092016802c80e2809a01ae071006a80980346063c0c68055023001580c98093⟩, ⟨0x1af5cdd89202000e806482a0110008,37,0xa8037803ec0bd8174011002ec05e01b900460098010801f02bc062c0c501af00d4019805a00b2038a026806b81c401aa02600d1818f031a015408c0056032601c80c30121⟩, ⟨0xd7ae6ec2000f10740324150088,43,0x21004a819901b0022004a017b008201100240047033600b001781c702c0058c0c581920320024803381af00d4019804d00d70388035404c01a3031e063402a811800ac04a80c98072030c07180908093⟩, ⟨0x6bd73760f10740324150099,47,0x42c01a0167011604140cd80d8015c006c03b0075015e013805d0155039003f4085003f02c0062c0c8818a035e01a803300b40164071404d00d70388035404c01a3031e063402a811800ac064c0390122030c07180908093⟩, ⟨0x35eb9bb07883a01920a8,26,0xd804f006007240910072030c07180c58121035e01a8033009a01ae071006a80980346063c0c68055023001580c981c5⟩, ⟨0x37afaf507803001500800340104070029,12,0x3601c8028802f031001b809000d102b4058c0c98121⟩, ⟨0xd7ae6ec1920a8,19,0x7280a401cb013401a806b81c4035e062c0c980d500cc02600d1818f031a015408c0056⟩, ⟨0x1af5cdd83c4150038,42,0xbd80c903740488039018801a4015004c809b01b402c80018021003e001c0af018e031806240ae0193024202600d1802a031401ac06a8066016600b805001cc031e063402a8056023005840c58093⟩, ⟨0x8003e41e20ee07603a01c20d906a034019e0cd06402b415008e04301c009c04c,15,0x56005380e4022e02a406300dd02f605f80bb817202f4032c0890101⟩, ⟨0x35eb9bb07883a0150081,78,0x8e80bf01cc017c07a800e01fe03c000180ec01d00738094010302020290055007c011e00a001380b0015c054009b01ae030605f40bf017a01a4032c04c809c02bc064c0c8806d005402340448069006a00e0044008700d000a4091008c031402cc03580d5005c02800e60161036c015003501cd0130068c0c7818d00aa04600c7018c0312057002b00660242058c0c58093⟩, ⟨0x1af5cdd83c41d00a8,61,0xbf023a05e8030809f019202a804f00a20142004c00a80ae016c067c032808f0038005000600030162073c0db005401120488039006a00d2023004681cd005405780b08163031606380c6018902b806440c50067024202600d180b300d60354033002e014007300c7818d00aa015808c0093⟩, ⟨0x1af512c03c0092041,5,0x99014603440c980d5⟩, ⟨0x6bd73760a8,22,0x2a015900d407400e681d10140073004c01a300cc04840c7018c031205700c7818d00aa046002b0093⟩, ⟨0xdebebd41000790388160092038,8,0x11402ec051001602c2000c0588118⟩, ⟨0x6f5f5ea0c003c81dc0ce058024810407002d,10,0x3b804701b00144060008a02c0026806a8193⟩]
def os : List (Nat × Nat) := [(418,0x1af5cdd89201820a8), (419,0xd7ae6ec1820a8), (420,0xd7a88b43f01c408003e41d00d006482e0160099), (421,0xdebebd742a24911687e03e81c407c83a01920c005401c0052008), (422,0x6bd742a24811888b42500f906c03401920b905802a014009902080b4052008), (423,0x37afaf5d0a88c44421f80f003e41b00d006002a0140098034819c070029), (424,0x19e90fc06f82000f907883a01ce0d806483001720b504f01c0052027), (425,0x37afaf5cf488c445a22211088743f00f906c03241800b905402800d2029), (426,0xd0a888843a1f80dc06c828010007c83c41d00e706c032418e0c005c82a014409804401c0052020), (427,0x1bd7d7ae7a446222d111088443a1f807c83601920c005c82a00d2029), (428,0x1bd7d7aeb273d2231116888844221d0fc03e41920c005c82a00d2029), (429,0x35eb9bb06c8324150069), (430,0xd7a87e02000f907403601700b5), (431,0x1af5cdd8324150069), (432,0x33760a8034019c070007), (433,0xcdd88741500a2034019c070035), (434,0x35eb9bb10e82a00d0035), (435,0x37afaf50f803a0150068033010406a029), (436,0x35ea2580f807202800e807283601a00c902080d4052009), (437,0x6bd73760f906c0324150035), (438,0x35ea2580b804041f2029), (439,0x6bd737621c07c83601920a8), (440,0x1af5d0a89601f20b905a80a404e025), (441,0x6bd44b024811080a404e025), (442,0x1af5cdd888415006801c00b404e025), (443,0xd7ae6ec1f20d806482a0070008), (444,0xd7ae6ec4c82480f804001920a8033813405a027), (445,0xd7ae6ec1f20d806482a00ce008), (446,0x36cfa9dcf489744622290da06b82e010007b03a01ce0d006482e01600aa053028810c08003881a009a034), (447,0x1a9d12408742e00f9077839c16e0a604001c40d8068), (448,0xd7ae6ec1f20d806482a00e2008), (449,0x6bd73760f906c0324150008), (450,0x35eb9bb07c83601920a8), (451,0x9201f20ec07403941a00cd064831816a088), (452,0x1af5cdd83e41920a8), (453,0x1af5cdd8324150087), (454,0x6bd737624907883a01920a8), (455,0x1af5cdd89202000e806482a0110008), (456,0xd7ae6ec2000f10740324150088), (457,0x6bd73760f10740324150099), (458,0x35eb9bb07883a01920a8), (459,0x37afaf507803001500800340104070029), (460,0xd7ae6ec1920a8), (461,0x1af5cdd83c4150038), (462,0x8003e41e20ee07603a01c20d906a034019e0cd06402b415008e04301c009c04c), (463,0x35eb9bb07883a0150081), (464,0x1af5cdd83c41d00a8), (465,0x1af512c03c0092041), (466,0x6bd73760a8), (467,0xdebebd41000790388160092038), (468,0x6f5f5ea0c003c81dc0ce058024810407002d)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 418 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x28f1410a044fc27d128c94249324511f489c4252100cc444822010e086842a21010608044001f00f587383881c20dd86e83721b70d806bc3561aa0cd846c2340fd07a82f41700b7057028813c09d04d024410608104001ac0aa048021010005c02100f002400e006 else (if page<2 then 0x478a35517a8b4452224d0fa87a43321890b8852427a1050787e33eb1f14f747b63d89e08ed87633af1cc8dda6eb3751ba4dd06cd3651b24d4c69d34c1a5cd2667633a19cccbe64d31a98c4c4c61c30d9864bf25f82f41794bc05cd2e49720b8a5bf2d6169cb485a1 else 0x7a2bcdde48f20788ba8dd06e8073eb91dc66dfe6feb795bc8dd16e136edaaad376953495a3ecaf64431a58bcc436182ffd7f4bf45ee2e4d71cb7e5b9adb56beb38589ab2d590ab25512a794e2a69531a971484a2e50c28113b49a24cfa59d2be92048223f91f28f5)) else (if page<5 then (if page<4 then 0x90847f23f71f38f7c7ae3cd1e38e3c6ce3651a98d0c68232917f8b1c54e2991448a044fa25912188fc47a1eb0f4873c37a1bb0d2864430e1810bb85d42e215d0a684cc1ca0d505a82940e206d02280ac015ffeffd7f5bfa1fcefe57e23ee1f44f907bbbd6deb4f59 else 0xac4d61eaf1575ab45506a4d524a8f545ea27509a82540e9f14f6a7ad39a9c94dba6c535a99f4c6a6052da95f4a4a51d2868c1459a2ad10a873434a1850b28193fe9e3cefe7653ae9c74d8e6bb3599abcd4e69f34c9a3ccda66332798f4b9257b2b693d49de48d214) else (if page<6 then 0xc1960c706182fc1760b7033818bf6df7efbd7dcbeddf56fa17cebe1defaf6d7b1bd5de92f1b786bc1ddf2eef76fbaddd0ae076f0b685abed0d67fb3ad9d2cb3638b1ad8b6c57627b0ed83ac11606aff57dabc35e0aead73eb7d5bdada56ceb635aead0564ab2158a else 0x3479a38d19e8af431a14d08e84340fa00cfd67a33818abc3761ab0d3868c32e1930c7862c30617b0bb851c27612f089843c21610307f834))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg384 : ∀ k : Fin 20, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6264 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 404) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6264 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6264) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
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
theorem origin1Pg404 : ∀ k : Fin 1, 6264 ≤ seedRef (404+k.val) ∧ seedRef (404+k.val) < 6320 ∧ seedMask (404+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (404+k.val)-6264) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 404 ≤ i) (hi : i < 405) : 6264 ≤ seedRef (i) ∧ seedRef (i) < 6320 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-6264) := by
  have h := origin1Pg404 ⟨i-404,by omega⟩
  rw [show 404+(i-404)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 6264 ≤ i) (hi : i < 6320) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh1) (i-6264) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 6264+(i-6264)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt1 (i-6264) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg405 : ∀ k : Fin 5, 6588 ≤ seedRef (405+k.val) ∧ seedRef (405+k.val) < 6665 ∧ seedMask (405+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (405+k.val)-6588) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 405 ≤ i) (hi : i < 410) : 6588 ≤ seedRef (i) ∧ seedRef (i) < 6665 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-6588) := by
  have h := origin7Pg405 ⟨i-405,by omega⟩
  rw [show 405+(i-405)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6588 ≤ i) (hi : i < 6665) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7) (i-6588) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 6588+(i-6588)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt7 (i-6588) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg410 : ∀ k : Fin 8, 6665 ≤ seedRef (410+k.val) ∧ seedRef (410+k.val) < 6717 ∧ seedMask (410+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (410+k.val)-6665) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 410 ≤ i) (hi : i < 418) : 6665 ≤ seedRef (i) ∧ seedRef (i) < 6717 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-6665) := by
  have h := origin8Pg410 ⟨i-410,by omega⟩
  rw [show 410+(i-410)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6665 ≤ i) (hi : i < 6717) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8) (i-6665) := by
  simpa only [show 6665+(i-6665)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt8 (i-6665) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6717, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State8) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs405 : i < 405
  · by_cases hs404 : i < 404
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin1Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin1Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
  · by_cases hs410 : i < 410
    · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin7Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin8Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 51 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 51, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<51) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<51) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State9]
  by_cases h : i<6717
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6717 < 51 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6717) hj
    change Sat f (wantedMask (i-6717))
    rw [q]
    exact outGood f good _ hj
