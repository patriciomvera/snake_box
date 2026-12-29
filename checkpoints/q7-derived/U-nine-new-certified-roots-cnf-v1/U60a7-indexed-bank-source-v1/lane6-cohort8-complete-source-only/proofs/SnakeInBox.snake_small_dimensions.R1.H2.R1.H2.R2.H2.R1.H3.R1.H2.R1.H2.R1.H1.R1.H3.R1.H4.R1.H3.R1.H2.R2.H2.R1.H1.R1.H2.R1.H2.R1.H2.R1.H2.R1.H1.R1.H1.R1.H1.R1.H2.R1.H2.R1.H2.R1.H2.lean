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
def ws : List Nat := [0xd7a888400c004, 0x10e004, 0xa4012005, 0x16005, 0xb401a005, 0x26005, 0x1a807402a005, 0x26412404d00e803c01c00d4032005, 0x21502080e8042005, 0x12400d404a005, 0x4a00d003801680a404c005, 0x9401a007003501800a404c005, 0x37ae05502480d405a005, 0xa603300ca05c028013405a005, 0x29006802c0134092005, 0x6bd42900e003c8198092005, 0x124012007, 0x23009802c00dc06a0220100064014008, 0x5200b00500248118088008, 0x5200ae0550278124088008, 0xa401a00ce05702a8124088008, 0x5200ce05802a8134092008, 0x35eba9d0a403c41da0ad0340160092008, 0xd4e85201e20d10340160092008, 0x5480e4052009, 0x112009, 0x42003a00f007002400a, 0xf8828810c00b, 0x6f5c0fa05501a808003a00c, 0x9601b007803001680a804800c, 0xa603300d805c028013408800c, 0xb403a00d, 0x4200d, 0x13405a00d, 0x67a415c06e01f00c004c00e, 0xa200f, 0xdb382d010207e01c00d4048014, 0x10007903c41d40d005c02a41440a004c8218050018, 0x6bd74820f907283601aa0720380180092018, 0x6601b00a004c824c110018, 0x6630130018, 0x492018, 0x104042019, 0x3c8104072019, 0xdb383e01800800340160082019, 0x3c81640aa019, 0x3c81640ae019, 0x3c81840b2019, 0x6634462221051021803c01c, 0x198d04f027003c01c, 0x10404201d, 0x2080f405a01d, 0x10404201f, 0x2080fc06e01f, 0x3f810407e01f, 0xa0030008203e01b80d405a020, 0xa0030010007902080dc05e020, 0x97428008003c810406a020, 0x50018004101f00f0070020, 0x50018007f02080f0070020, 0x50018008002080f0070020, 0x50018007d02080f8070020, 0x50018008002080f8070020, 0x12c03841b20c9060021c074021, 0x184082021, 0x4c0218082021, 0x26412e0300082021, 0xa2021, 0x1a41060026010c021, 0x142021, 0x68ff3760f807901e0074022, 0xcf466ec144022, 0x35ea023, 0x14e027, 0x4620e8068031c15a0a9050021c05a028, 0xd403a01700ad054823405a028, 0x6bd74820b805481c4092028, 0x10007883941a00b805482200e0028, 0x5c02a410e028, 0x6a01d00b80548290110028, 0x6a01d00b80548298110028, 0xd403c41ca0b805682a4110028, 0x12406a01d00e505c02a4110028, 0x6a01d00b80548298148028, 0x6a01e20c90548298148028, 0x66ec3500f10648298148028, 0x6a01d00b805a82a414c028, 0x35ea24808003e41c20c905c02c0152028, 0x66ec4901a80728324170028, 0x4b2028, 0x1a1509402a414e08703400d4060029, 0x2080e406a029, 0x2080e406e029, 0x3c8104072029, 0x5481a4072029, 0x1a4103901a4092029, 0x960152029, 0x4a805c02b, 0x6b01d80ad055029011802c, 0x67a415802c, 0x4ba02c, 0x9601e20ee07603a01a00af05682a414c08e04401c005c02d, 0xa0030010006102080e006a02d, 0x2080f406a02d, 0x500180079030810406a02d, 0x3e810407a02d, 0x342a0f905c82a407a02d, 0x2e014c0a502000e2068033817009a02d, 0x3e81c40da02d, 0x5682ac14a02d, 0xa804c8258124033009c02e, 0x35c0ee05f02bc11602e, 0x6b81dc0be057829811c02e, 0x67a435c0ee05f02a814c02e, 0x67a415c02e, 0x2080fc06e02f, 0x3f810407e02f, 0x82031, 0x198c11086d01d80bc05c02d41600ad052028810c034, 0xda03f41f20b505682a4128034, 0x6854168034, 0x4ca034, 0x2080e406e035, 0x3e810407a035, 0x3c81d40ca035, 0x3e81e40ea035, 0x685416c036, 0x3f810407e037, 0x50018008002080f8078038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x1a4107381e4082039, 0x342a2580d403a01ce0ad0548220082039, 0x9240b2039, 0x172039, 0xcdd832009003a, 0xcdd833009803a, 0x1ac7d2083580ac03a, 0x1a4106002040c203a, 0x42807e03e01c80d403a, 0x36179bb04301f80f803a, 0x6a6b37603a, 0x3b, 0x6f5c10007d03a01b00b803c, 0x17a03d, 0x2040fe03f, 0x17e03f, 0x1b6704081c80e2041, 0x1b6704081e40e4041, 0xd7a8380102041, 0x960182041, 0x328154092045, 0x18a045, 0x33815c092047, 0x6904190048, 0x1a9d07f83c41d80e106302240a2049, 0x348207903901a80d2049, 0x192049, 0x11683b01c80d006683201600ad050022010e04c, 0x8841d80ce066831011204c, 0xe603b01a00cd065031011804c, 0x11083b01a00ce066831011804c, 0x2a013209604900f1077833c19604c, 0x6a7419804c, 0x14409e04d, 0x2480b803c4100079038819c09e04d, 0x1ce07f83c41c20d0067831811c04e, 0x6a7419c04e, 0x6b241a8054, 0x3c81640ae055, 0x3c81840b2055, 0x3c81d40ca055, 0x6b241ac056, 0x510218100058, 0x600218100058, 0xd6487e02000f907402e00c2059, 0xd7ae904190059, 0x1b2059, 0x2040fa05d, 0x1ba05d, 0x1b67d85e9042000f907903a01c20d805c02800e0060, 0x8b03c00f207883a81d00e106c02800e0060, 0x35eba3f11087802000d8068033410e060, 0x22d08003841b80d80680248114060, 0x36ce1e008003c81c20d806a834013e060, 0xd7a87802000d706a8340140060, 0xf004001c20dc06c0340140060, 0x6bd41c0060, 0x6bd40cc064, 0x3e81e40ea065, 0x6bd41cc066, 0x1bc0d2067, 0x3c81c40d2067, 0x1ce067, 0x1a4112e01e40d4069, 0xd7a81e40e2069, 0x36ce06b, 0x2040fa06d, 0x2480f804001e20e806802c00fa06d, 0x1da06d, 0xd484001e20e706802b4152070, 0x10007e83c41d00d506682d415a070, 0x1af5d1f87c01e20e8070831c15a070, 0x35eba41d1f87c02000f9078834015a070, 0x23007903c41dc0ea0740384160070, 0x7f83e41e20e706f034017c070, 0x542070, 0xa801e2071, 0x1b6707e03c80f8072, 0x35ea073, 0x2040fa075, 0x6d9c1f0078, 0x6bd40fc07c, 0xfe07d, 0x6bd41fc07e, 0x6f041fc07e, 0x45a0d806802e01600a20500264110086, 0x4620d806802e01600a20500264110086, 0x2210510248114086, 0x2310510248114086, 0x32c0b604f026012e086, 0x32c0d604f026012e086, 0x118828813a086, 0x10e828813e086, 0x38c0d6067032018e086, 0x7181f20e6070836418e086, 0x1af50e403a01b00d00668324110087, 0x2a4112087, 0x116087, 0x2bc11e087, 0x126087, 0x1108278138087, 0xd7a86a01e20b805b82a4148087, 0x5782a414e087, 0x31c14e087, 0xd403a01700b505782b4152087, 0x3900f10738360192087, 0x4620d00580280116088, 0xd403a01700b00548298148088, 0xd403e41ca0b805682a414c088, 0x2000f9074039c1b00d006482e014e088, 0x1f80e404001f20e50708324170088, 0x7201d00d8068032418c088, 0x7201d00e506c0334192088, 0x11e089, 0x142089, 0x324152089, 0x22d070828412408a, 0x22207403601a00c9063028812408a, 0x13a08b, 0x33415a08d, 0x36c0be05c02dc14c093, 0x1a6093, 0x1d40e203d01c80d806a8348190094, 0x19405a0270130095, 0x3280f90708364138095, 0x6d81f20e705b82c8152096, 0xeb03fc1ec0e106c035c1a4096, 0x492098, 0x6bd4142099, 0x5c82d4152099, 0x5c82dc152099, 0x7c82e4152099, 0x7c8364192099, 0x7c83841b2099, 0x3780fc06002f416809c, 0x7083741aa09d, 0x4420fd07c83d41cc0a2, 0x35ea0a3, 0x8841e80ec07403941880a4, 0x5a82b41520a5, 0x7282b41520a5, 0x8741ec0ee074039c18c0a6, 0x5b82bc1520a7, 0x7382bc1520a7, 0x5c82dc1520a7, 0x7382dc1520a7, 0x5f82bc1560a7, 0x39c18e0a7, 0x3dc1ce0a7, 0x12c09203580e506682f01540a9, 0x3c41620a9, 0x5c82dc16a0a9, 0x7c82e416a0a9, 0x7c82e416e0a9, 0x7201d00d806803241880a9, 0x7201d00e106c032418c0a9, 0x3900f106c032418c0a9, 0x7201d00e106b833c1920a9, 0xd7a83c41d20a9, 0x6a815c0ab, 0x4ba0ac, 0x1af507083641920ad, 0x35eba3f07883b41cc0ad, 0x7e83c41da0ad, 0x7f83c41de0af, 0x6c81680b3, 0x4ca0b4, 0x7c83d41ca0b5, 0x3ec0fe07b83981ac0b6, 0xd7a87e02000f907403841aa0b8, 0x7e02000f907b03a01b00b8, 0x7e02000f907b03d01d00b8, 0x7c83dc1ea0b9, 0x8a02000ff07b03b81bc0be, 0x7283541920c5, 0x3d41ca0c5, 0x3bc1ce0c7, 0x3dc1ce0c7, 0x3c41a20c9, 0x7c83841b20c9, 0x3c41a20cd, 0x7f83841be0cf, 0x7f83c41de0cf, 0x3c41c20d1, 0x7c83841b20d5, 0x7e83841ba0d5, 0x7c83841b20d7, 0x7c83dc1ea0d9, 0x45810107903c41d40e1, 0x1b6708083c81e20e1, 0x6bd41cc0e4, 0x4420fe07c83d41e40e5, 0x35ea0eb, 0x1b6708083e41e40f1, 0x35ea0f3, 0x6bd41fc0fc, 0x37ae119, 0x37ae129, 0x42812b, 0x37ae12d, 0x37ae135, 0x37ae141, 0x37ae149, 0x42214b, 0x37ae14d, 0x37ae171, 0x37ae179, 0x442195, 0x43a197, 0x462199, 0x4381a9, 0x4401a9, 0x4441a9, 0x4581a9, 0x4621a9, 0x4421ab, 0x4421ad, 0x43a1af, 0x4621af, 0x4421b3, 0x4421b5, 0x43a1b7, 0x4421bd, 0x4421c5, 0x43a1c7, 0x4401c9, 0x45a1c9, 0x4601c9, 0x4421cd, 0x43a1cf, 0x4421d5, 0x43a1d7, 0x4461e1, 0x45a1e1, 0x4601e1, 0x4381f1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x43a1f7, 0x4501f9, 0x4581f9, 0x4601f9, 0x9704b0248, 0x9944b8258, 0xa804b8258, 0x542259, 0x33cd9bb, 0x6bd75399bb, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x36cdaf5, 0x3781af5, 0x67a435c0be055029811c02e, 0x6c2f5ea26412c09203e01000788324160070, 0x1af50a401a00c2058024809c010005, 0xd7a87e02000f907403601700b5, 0x6bd73760a8, 0xdebebd41000790388160092038, 0x6f5f5ea0c003c81dc0ce058024810407002d]
def ts : List Step := [⟨0x6bd737625807c03c4092041,49,0xc901a002a003c0140017a02ac03e000f017806380c68081010402200918064010c00380bc004e000200a4056802c01380250069814d02a205f80a280d1018806180c2017d024201800c60096016002740c10180008e0430024008e⟩, ⟨0x6f5f5eb9e912c03e41e20a90400160082038,48,0xca01b0063801d01ca03a4093806100e403580458149027401cc03f80080176020001e006600d40010091806402f0002403f010200f00470083011b009c038c00080ad0294053008600d1018806180c0012100ea018004b008e⟩, ⟨0x45a22108003841b00d5068027810e060,5,0x10a016e039c07300e4⟩, ⟨0x37afb67d6488c445a22108003e41e40e106803001680a204c02040fa060024810407803801b80d405a005,21,0x35007400c00208191017004ec003002801500090003800c0012052c0a6016c0252040806a80d2⟩, ⟨0xdebebd75939e90f883e41e20c005c82a410207d024810407002d,73,0xe0022004e00808112019a04bc0a080fd004c03f009d80da015001bc093801c003e01c8018002800e600d40490011007403f800800dc0082037806f801b000000040c900d601aa051c0a6010c00900484058009d02880514045018201260618068813a012a05c80b9816902a405880b7816a02a605700b1816e020c01a803c011b00fc04700c0008e⟩, ⟨0x6f5f5ebac9cf487c41f20f106002e4152081024810407002d,29,0xb7027804ec054000c0002039807200440076034006a019300f001a8083011b029803440a20145030c02280c10180027402540b9008e⟩, ⟨0x6c2f5eba410fc06a01f20f107083601700ad05481c00c0028,11,0x50408b805100a003d409680b4024205100a28186⟩, ⟨0x3783a9dcf488843ec14807c83dc1e20ec07403981ca0e106c83181520a7052022410206702c0154092030,19,0x8808880910256035c05f809b004600500090098021a04f80248099015804f40c20019⟩, ⟨0x1af5cdd89601e20e60538124082038,77,0x130012404e409c003d014203400990142021604b80cb0088002a0064087805101c2049405f0141029805340c3807502de058c0ba016e009602a00960121008204200ca817502e205640b9808a030a060c046804e0328032c091818102fe05f009d009502880514032017a019c024c0c300d1032002c004e81820300063c04b018402fa011c086004802fc01800c6008e⟩, ⟨0xd7ae6ec4b00f10538124082038,61,0x7700f0034001b803d00e601f803901140224065c0a6015f01fe05480b780de008204200ca817502e205640b9808a030a060c046804e0328032c091818102fe05f009d009502880514032017a019c024c0c300d1032002c004e81820300063c04b018402fa011c086004802fc01800c6008e⟩, ⟨0x6bd73762580788124082038,72,0xe6062003f0092020000e80a0806701e801b4087812800f0014002980560330010406e8108027a065406f804e032805d40ac816002b8054c0af017102e605b80b780cb024601900bd00ce0274024c0450095032005300bf018102fe05f00c28183011a03440c2017d024201800c60096016002740c10180008e04300240144031e05140c3008e⟩, ⟨0x35eba150db06c83500f907402b41520a604b0104072028,10,0x80007e028201e8087812800f0014c02b0086⟩, ⟨0x6bd753ba1512c07383681a80a403e41e20e7054829c12805702a8124082039,31,0x5180530077014e01e0009807a012e01f807a00190178045808a008401820484091817a019c013009d0095015c01380430060012c02c004e8182⟩, ⟨0x35eb9bb12c03c4092041,98,0x8a8122026004600510138021204a404f80a002640508085812a011004b800a81960032043c02880e1024a02f80a0819b0334040806e80ac01fe042009e80a8032a04b0025817501bc056406f817402c0058c0a9816802ce05840af815e02b605680a9017102e605b80b780cb0274048c032008a012a05e805700ce009c013004301990288063c058009d029a05f80c0817f02f806140c1808d030e05140c3018402fa06080c0004702180120090807500c0063004b008e⟩, ⟨0x6bd75920f907883941920b805682a4082028,20,0x17602bc07880ad02ee0594049815902b00134028810c01a2048407b0135028805140c3004e⟩, ⟨0x6bd7593a1512c03e41e20c905682a4082039,24,0xae02ec04280af015c024c0bb80c802b202100a0819d01a2048408c809601ec04d40a20145030c01380430060⟩, ⟨0x35ebac9d0a89601f20f106482a4082039,14,0x570093010a03380bc017a024606780270086030c03440300096⟩, ⟨0x6bd73d22580a003e41e20c905602a4082038,31,0x62c0bb007801b0019c027003c020e0418081809302040338021017802f205e80318123021803440c001210232018004b00f6026a05100a28186⟩, ⟨0x2000f9074039c1b00d006482e0152028,10,0x9a012d01e405dc0b2815902b0014007800f6⟩, ⟨0x6bd75920f907883241800b805682a4082028,13,0x95015c04d805881a1028206740270121026a05100a28186⟩, ⟨0x6f5f5eb9e912c03e41e20d906482a4082038,4,0x12a064009b00b1⟩, ⟨0x67a43901ae0d405001e20e706c032418e0c005682a413004101b80d405a028,10,0x388073012401b401b80540082045809980ec⟩, ⟨0x6bd737625807c83c4102041,73,0x1e014802c8062806e011801cc01d80370082008407500a300aa03cc087814103480260079011d02b205940ae017302e405b806580ce0126053c0c0817f02f806140c1808d01a2060809080f6026a05100a28186025201e008d807e023801a80320178020404180d101a00298025803001a3033e06000c2017d010e06700c60047021801200bf008e⟩, ⟨0x35eb9bb12c03e41e2041,59,0x1b0066001d02ba01840380149024e039407480080012035806a0072000201fc03980920088008005d8080007801980d2806a00c805e003f010200f00470083011b034406800cf814a029805f80a18145030805f40c10180008e04300240121023201d4030018c012c021c0ce008e⟩, ⟨0x35eb9bb12e89604600f1056821c082035,49,0x6b018002f8051814e0166032807600e2003402e808f0140007e00c801a0045017600e4034014c029e05400bf018102fe05f00a2817d0242025807b018c026a021c0ce009401a60698068818600060014000816602da05cc032008e⟩, ⟨0x6bd737625812408c04420f1056821c082021,50,0x3580be0186028c05980ec031202d805d01240280053805d801a008000c801a0045029e05400bf018102fe05f00c28183011a05140be8119031804d4043819c0128034c0d300d1030c000c002800102cc05b40b9806400f2069c0bc008e⟩, ⟨0x6bd737625812408c01e20ad053021c082038,33,0xd400fe01a401f003c0350055802a807e021c046803c01a700c805e00a6017e0300011c0860048012c021c0ce009401a606980688186009c01800c6008e⟩, ⟨0x35eba1512485001800b90548200082038,12,0x1a801fc03d807e00f000f801e0105020800a80810029⟩, ⟨0x1af5cdd89604600f1056821c082038,31,0x10005d8038024801c808f807e01d203a808981a902cc021c0ce01aa009c018004a00d3034c03440c3009603180600023810c009005300bf008e⟩, ⟨0x35eb9bb12c08c41e20ad043810405a021,52,0x17801ac00680a30166030c05b00ba016a05ac0b2816401f004780920140029c02ec00d004a008000c801a00450086053c0a8017e030205fc0be010c028605140be812100c0063009a80870338025006981a601a2061807200e600060014000808e⟩, ⟨0xd7ae6ec4b00f1056821c082038,29,0x7e00fe046806a007800d200e401f003c035806ac0320178035401380a6017e0300011c086004800c0063004b009401a606980688186⟩, ⟨0x35eb9bb12c06a01e20ad02080fc07a02d,20,0x222015403f0072021c01fc03a007801a8019c0348180008e043002400600318021c0ce008e⟩, ⟨0x35eba1512488c42800d006002c01520880430200082038,7,0x36408181aa0204043005880ae⟩, ⟨0x35eb9bb12406a01d00c906002e015a08002080e005a028,21,0x8000ce01cc03c007e00e4043808a01120282013c0280058029805f80c000470218012007b018c⟩, ⟨0x69044620d806803001600a20440218082021,7,0x36c01380ed005401100228154⟩, ⟨0xd7ae6ec4b023107882b4082038,31,0x6b801f003c036201900bc01af02b205300bf01820300011c0860048023203d80c60135010e067005880ae035a025804a00d3034c03440c3008e⟩, ⟨0x1af5cdd89744b00f10568104070020,47,0x3e401880da00ec03ec088811a00fc01c806f816002be049801b007f00e804380aa815601a0035003c01ae012401a40198090007200f801e014c02fc05140c000470218012008c818c012c025006981a601a206180d68064⟩, ⟨0xd7ae6ec4ba25807882b4082038,55,0x23c063007d011801fc040006700fc01e008281040166009405d0140005202ec0150040008801140d98064029805f80c28183011a050c0a281820300011c086004802420464030018c026a021c0ce00b1015c06b404b009401a60698068818602da05cc0d9008e⟩, ⟨0x6bd737625807882b4082038,46,0x5c813f011202a005d80d8020600b8016802f035404080148178036805b40d900b1015c06b40a6017e030602340a18145030805f40c10180008e04300240119012c03d80c60135010e067004a00d3034c03440c3008e⟩, ⟨0x35eb9bb12c03c4082038,47,0x5b405c8140035e022405400bb009c040c017002d005e00b00d50102005203080bc0123036a05300bf0183011a0514062018402fa06080c000470218012008c8060012c03d80c60135010e067004a00d3034c03440c3008e⟩, ⟨0x1af5cdd89601e2041,59,0x29c05281200194022405d80a9015402a0051813101e6047408f817002ca055c0ac0123016201480bc00ae017c0504014804e010600ac04301b60128034c0d3013501ec021c0ce009600c005400bf0183011a06040bf817c030c03440c2017d03040600023810c009004840c6008e⟩, ⟨0x6bd7483a3f07c83c41d00b805a82b40e0059,10,0xb880cb02ea04d40c580b0016205100a28186⟩, ⟨0x6bd73760f10568200082039,40,0x134005c09a80cb02e0055c07400ad037004380a20078008c01f802d805d00b8017800c0086029a05f80c0817f02f805140c3017d03040600023810c009004840c60059019e05ec0db808e⟩, ⟨0xd7aea774821480788344052005,8,0x1c017c05180b0013404dc09a80d1⟩, ⟨0x3e212807603a01700b505802b415208c04381a0070029,14,0x500620092048807700eb021c0004071815a02b605bc0ac8173⟩, ⟨0x6bd73760f907883201700ad0438160082038,50,0x7b809e017603bc0c5005a001601e00dd80fa01100058007005f013405200688121023201d407200e601c60630001017202b205cc06581ba000201640be814d02fc06040bf817c03040600023810c009005100a28186019e05ec0db808e⟩]
def os : List (Nat × Nat) := [(399,0x6bd737625807c03c4092041), (400,0x6f5f5eb9e912c03e41e20a90400160082038), (401,0x45a22108003841b00d5068027810e060), (402,0x37afb67d6488c445a22108003e41e40e106803001680a204c02040fa060024810407803801b80d405a005), (403,0xdebebd75939e90f883e41e20c005c82a410207d024810407002d), (404,0x6f5f5ebac9cf487c41f20f106002e4152081024810407002d), (405,0x6c2f5eba410fc06a01f20f107083601700ad05481c00c0028), (406,0x3783a9dcf488843ec14807c83dc1e20ec07403981ca0e106c83181520a7052022410206702c0154092030), (407,0x1af5cdd89601e20e60538124082038), (408,0xd7ae6ec4b00f10538124082038), (409,0x6bd73762580788124082038), (410,0x35eba150db06c83500f907402b41520a604b0104072028), (411,0x6bd753ba1512c07383681a80a403e41e20e7054829c12805702a8124082039), (412,0x35eb9bb12c03c4092041), (413,0x6bd75920f907883941920b805682a4082028), (414,0x6bd7593a1512c03e41e20c905682a4082039), (415,0x35ebac9d0a89601f20f106482a4082039), (416,0x6bd73d22580a003e41e20c905602a4082038), (417,0x2000f9074039c1b00d006482e0152028), (418,0x6bd75920f907883241800b805682a4082028), (419,0x6f5f5eb9e912c03e41e20d906482a4082038), (420,0x67a43901ae0d405001e20e706c032418e0c005682a413004101b80d405a028), (421,0x6bd737625807c83c4102041), (422,0x35eb9bb12c03e41e2041), (423,0x35eb9bb12e89604600f1056821c082035), (424,0x6bd737625812408c04420f1056821c082021), (425,0x6bd737625812408c01e20ad053021c082038), (426,0x35eba1512485001800b90548200082038), (427,0x1af5cdd89604600f1056821c082038), (428,0x35eb9bb12c08c41e20ad043810405a021), (429,0xd7ae6ec4b00f1056821c082038), (430,0x35eb9bb12c06a01e20ad02080fc07a02d), (431,0x35eba1512488c42800d006002c01520880430200082038), (432,0x35eb9bb12406a01d00c906002e015a08002080e005a028), (433,0x69044620d806803001600a20440218082021), (434,0xd7ae6ec4b023107882b4082038), (435,0x1af5cdd89744b00f10568104070020), (436,0xd7ae6ec4ba25807882b4082038), (437,0x6bd737625807882b4082038), (438,0x35eb9bb12c03c4082038), (439,0x1af5cdd89601e2041), (440,0x6bd7483a3f07c83c41d00b805a82b40e0059), (441,0x6bd73760f10568200082039), (442,0xd7aea774821480788344052005), (443,0x3e212807603a01700b505802b415208c04381a0070029), (444,0x6bd73760f907883201700ad0438160082038)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 399 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x3079734b985c92e41714b7e5b62d61640b1a5802a394fca4a52128113f09f44e126511f489c4412100f6477a3331838b0053829214689f84c225e11f08b444821310088003d41d90ea07402720fe05f82dc1500a1046822c11007a03901a00b4055025012003c009 else (if page<2 then 0x4f3a76937c9bb4d8a68d34499f4b7256124a8fe47ca3c51dc8df467a2e914089643b21a50cc855429214108684141e2084ffa7f63d89e2cf0476c3b19d5ce7073739a1cc4e5c72c3959c74e3071638a1c40e0870037a1bc8dda67332f9934c62630313187cc36619 else 0x7a6bd15e60f11751ba05cfae617283921c68e33704b821bfcdfd6f9b795bc8dd16e4b709b7cdbb692b461966cb2657b2ad902c8063b318d86ac256002fd1796bc25d52e396fcb6d5afab2d594ab65542a8953ca94541a9c54d2a6352e290946ea2c51428514269f7)) else (if page<5 then (if page<4 then 0x961cad6551295946491a42b21290847fe3f91f38f7c7ae3c11d78eb473a3551a48c1c60a2f51778b3c51227d12188ec45e1e90f086f43761a50d186443121770ba85842ba1550a684cc1c60d505c82d40e200affa7f3bf85fbefd47ccbe61f2ef907b6bd8deb4f4e else 0xb135856c0d5feafe57aabc75e0ae6d6d2b5d5a1ad0562aaf1548a99d4a6a4d517a7d53da9c94d8a6552de96d4afa50d26e92d485a4152068ff472a35d1a28cd462a2c515689944aa24d11e88d43fa0e506e8193fe9f04e226dd3639aecd1268334099b4c9e5f72ea) else (if page<6 then 0xc3161830bd85dc29e1470a184bc22610f085839c1960c706182fc1760b7035819c0bdffeff57edbf45f82fbf7dcbeadf42f7f7b6bd8deaef537a4bcfde66f2f796bca5e4ef25787bbe5ddeedf75bb885c1ee076f0b685af2d696afb4e5a1acff675b3558fec6b627 else 0x69bf4dda6dd24e8cf40f9e8c37e1bb0d5869c3461970c9863))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg384 : ∀ k : Fin 8, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6264 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 392) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6264 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6264) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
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
theorem origin7Pg392 : ∀ k : Fin 2, 6588 ≤ seedRef (392+k.val) ∧ seedRef (392+k.val) < 6665 ∧ seedMask (392+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (392+k.val)-6588) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 392 ≤ i) (hi : i < 394) : 6588 ≤ seedRef (i) ∧ seedRef (i) < 6665 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-6588) := by
  have h := origin7Pg392 ⟨i-392,by omega⟩
  rw [show 392+(i-392)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6588 ≤ i) (hi : i < 6665) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7) (i-6588) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 6588+(i-6588)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt7 (i-6588) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg394 : ∀ k : Fin 1, 6665 ≤ seedRef (394+k.val) ∧ seedRef (394+k.val) < 6717 ∧ seedMask (394+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (394+k.val)-6665) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 394 ≤ i) (hi : i < 395) : 6665 ≤ seedRef (i) ∧ seedRef (i) < 6717 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-6665) := by
  have h := origin8Pg394 ⟨i-394,by omega⟩
  rw [show 394+(i-394)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6665 ≤ i) (hi : i < 6717) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8) (i-6665) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 6665+(i-6665)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt8 (i-6665) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg395 : ∀ k : Fin 4, 6717 ≤ seedRef (395+k.val) ∧ seedRef (395+k.val) < 6768 ∧ seedMask (395+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (395+k.val)-6717) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 395 ≤ i) (hi : i < 399) : 6717 ≤ seedRef (i) ∧ seedRef (i) < 6768 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (i)-6717) := by
  have h := origin9Pg395 ⟨i-395,by omega⟩
  rw [show 395+(i-395)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 6717 ≤ i) (hi : i < 6768) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9) (i-6717) := by
  simpa only [show 6717+(i-6717)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt9 (i-6717) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6768, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State9) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs394 : i < 394
  · by_cases hs392 : i < 392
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
  · by_cases hs395 : i < 395
    · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin8Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin9Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 46 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh10) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 46, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<46) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<46) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State10]
  by_cases h : i<6768
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6768 < 46 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6768) hj
    change Sat f (wantedMask (i-6768))
    rw [q]
    exact outGood f good _ hj
