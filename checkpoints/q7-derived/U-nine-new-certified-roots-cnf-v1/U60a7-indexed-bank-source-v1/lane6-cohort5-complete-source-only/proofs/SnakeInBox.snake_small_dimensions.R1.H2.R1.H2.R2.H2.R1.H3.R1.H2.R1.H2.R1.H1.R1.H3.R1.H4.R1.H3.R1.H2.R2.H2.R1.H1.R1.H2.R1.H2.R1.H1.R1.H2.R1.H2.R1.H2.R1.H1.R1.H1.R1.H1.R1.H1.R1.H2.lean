import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x130018009002800c004, 0x22009002800c004, 0x198e04c006000c004, 0x66e800c004, 0x37afaf4d6383941920c501680a4032005, 0x198c12e04601820a102c0100040005, 0x29006802c0134092005, 0x5200d005802a8140092005, 0x2900670308154092005, 0x5200ce06102480a4032007, 0x2b812408e007, 0x33812408e007, 0x33815c08e007, 0x36cc2210a403e41d00e505c02a410c07103081600760300148048014008, 0x36cd9e80a403a810c06a03401840ae04901d0048014008, 0x500180080016008, 0x6f5c0c204f0178080018008, 0x6c2c2e014807802180fc07c03881840b005702a8124052008, 0x5200ce0580280124088008, 0x5200d00580280124088008, 0x5200d006102c012408c008, 0xd85828c0d00580278134092008, 0xdeb82a40c2009, 0x67a014400b, 0x337400b, 0x684b3741ac060828c09a00d, 0x76013, 0xdb303a8144013, 0x331e013, 0x3374013, 0x37ae07d03080b403a014, 0x12a015, 0x1a9c0640260090018, 0x1a9c051026010c018, 0xcdd026010c018, 0xcc03601700a004c8250110018, 0x3d81b00d705f02e016e0a30500264110018, 0x19bacc686601ae0d505c0264110018, 0x492018, 0x1c80d4052019, 0xcdd046013008602c00dc052019, 0x3c80e4052019, 0xbc02000f20740340160052019, 0xd85828c100079034016006e019, 0x259080024c072019, 0x3c81840b2019, 0x679813801c, 0x1a3e0e006d028010007f83041780b8051828013208002080e005a020, 0x684835c14005182000fa04101c00dc06a020, 0x50010004101f00f0070020, 0xcdd046013008602c0154070020, 0xb0038010006102e01600a0020, 0xb0038010006102f01600a0020, 0x4c02180c2021, 0xcdd02180c2021, 0x1900ac0430120058022, 0x1900b40430120068022, 0x3f01f00e406a0330190074022, 0x146023, 0x331c023, 0x36cc023, 0x3780023, 0x6f5c0ec06e034019c08c026, 0x5480e4052027, 0x9204620fd07c83941c00c105c02a4080028, 0x6a01700b0054828c110028, 0x4b2028, 0xdebe6e813008602c00d4060029, 0x5480e4062029, 0x3c80e406a029, 0x1b0b12e05e0146079030816006a029, 0x5e00fe079032816006a029, 0x3c80e406e029, 0x1bd7d85828c1000790308124070029, 0x5481a4072029, 0x68fc1e00c803881a4074029, 0x290067030815c092029, 0xd85e6e82900a3030815c092029, 0x36cdb0b03501a4092029, 0x960152029, 0x4ba02c, 0x3e810407a02d, 0x68fb37598d0da02e01640a404c810407a02d, 0x34241ae077028c11c02e, 0xd0a679c15c02e, 0x3881bc0ce02f, 0xdebe6e813008602c0140070030, 0xa800e2031, 0x1a4005b02d006c034, 0x2000f406082f01700b50518280080034, 0x1f40da03e01a80b805a828c128034, 0x6d01e80b805a828c128034, 0xda03d01780b805a8290128034, 0x9203681a407a03a41c80b805a82c8128034, 0x1a3e0da02f01700b20520274132034, 0x347c1b406a83041700b20568290132034, 0x68f82000fc07c030417c0bc05c028c140034, 0x6d01e80bc05c02d4146034, 0x1a40d0986d01aa0bc05c02c8148034, 0x1a40d0986d01e80bc05c02c8148034, 0xd20684c168034, 0x4ca034, 0x66e823009804301e40c2035, 0x6c2c1fe0f807303900ea035, 0x34800ff06082fc138036, 0xd20684c16c036, 0x68f816c036, 0xd85828c1000790340160070037, 0x3c81dc072037, 0x34241ae051810407e037, 0xdeb83c01900b8038019c074038, 0x5e00fe07903a01a00b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x6081e4082039, 0x9640d2039, 0x4c825c12403800f2039, 0xd7a6b1f47e10007c83941a00b8044015009003a, 0x6c2f47e0e905481c009003a, 0xdb36c2f47e0ea07482a409003a, 0xcdd832009003a, 0x1a9cd1f832009003a, 0x358f9bb07802180e003a, 0x1ac7d2083c00e003a, 0x36179bb04301f80f803a, 0x6a7348203a, 0x64021809003b, 0xd8581980c803b, 0xdb283c00e003b, 0xd8583e419203b, 0xdb283c01a203b, 0x6e4c1d603b, 0x36ce03b, 0x684b3741ae05181fc08203f, 0xcdd09702300e004c02180b0040, 0x7e83e41e80f207403901b00d106082e01520a2050022010c040, 0x4001d00c105e02d41520a60520280110040, 0x2000ec06082f01700ad0518280118040, 0x2480e004001c00c105c0274132040, 0x7e83e41d00d806082d4140040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0x1b6711087002000c105c02b4146040, 0xdb387c42000c105c02b4146040, 0x4900e507002a414a040, 0x1fa0f907a03a01b00d106082b4152040, 0x13207002000c105f02e016a040, 0x7002000c105f02f0170040, 0x4900fd070030417a040, 0x36161b607f830417c0b805b828c0b0041, 0x1b0b07802040c2041, 0x1b9307c02040c2041, 0x7083040c2041, 0x6082fc17a041, 0x924182041, 0x960182041, 0x974182041, 0x328154092045, 0x18a045, 0x1dc0ce047, 0x18e047, 0x1ac80788344098048, 0x1b66d4e032010c048, 0xdeb032010c048, 0x1840a2049, 0x3c81840b2049, 0x192049, 0x3591a9b0e603c41a00ca06202b411804c, 0x7301e20dc066831015a04c, 0x1ac8d4d87301e20dc068031015a04c, 0xd646a6c19804c, 0x3e81840ba04d, 0xd646a6c19c04e, 0xf003881ac0d0050, 0x1c40c2051, 0x1ac806603200c2051, 0xd7a6b1c1a8054, 0x3c81840b2055, 0x3c81d40ca055, 0x3e81e40ea055, 0xd7a6b1c1ac056, 0x3c81840b2057, 0x3f81e40ee057, 0x5801c008003081780b8058, 0x5e010007903b01d00d0058, 0x510218100058, 0x4081e40c2059, 0x1b2059, 0x1f40ea05d, 0x1ba05d, 0x1fc0ee05f, 0x4081fc0e2061, 0x36160e607202040e2061, 0xf907483901700a904302040f0061, 0x3041700a905182180f0061, 0x3c41820b805482180f0061, 0x3e01820b805482180f0061, 0x3f01820b805482180f0061, 0x36160e607202040f2061, 0x1b0b07802040f2061, 0x1bd60780218102061, 0xd7a83c0102061, 0xdebe6e84620e0068028011c061, 0x7083641a2061, 0x9601c2061, 0xd85828c0cc064, 0x36160f003f01f00e0064, 0x3e81e40ea065, 0x1ca065, 0x1b0b07803980e0066, 0x3f81e40ee067, 0x1d2069, 0xd8583c00e006b, 0x2040fe06f, 0x1b0b0748324152070, 0x7c02000f1077033415a070, 0x1b0b07803981c8070, 0x6d9c1e0070, 0x542070, 0x66ec1a2071, 0x1ea075, 0x2040fe077, 0x1ee077, 0xdc983cc10c078, 0xdeb03f8146079, 0x1f2079, 0xd85828c0fc07c, 0x1fa07d, 0xd8583f414607e, 0x6f041fc07e, 0x1fe07f, 0x2210510248114086, 0xcc60248114086, 0x118828813a086, 0x10e828813e086, 0x6798144086, 0xd4d02e0152086, 0xd8502e0152086, 0xdb303501a2086, 0x3724086, 0x19806b83541700b5050026412c088, 0x12406601b00b8050026412c088, 0x6a01d00b805802a4146088, 0xd403a01700b00548298148088, 0x8003e41ca0d50680324170088, 0x7201f20d00648318188088, 0x11a089, 0x11e089, 0x2a4132089, 0x142089, 0x324152089, 0x1a2089, 0x22104f027012408a, 0x22d04f027012408a, 0x14608b, 0x15608b, 0x33cc08b, 0x4b010007603041700b5056828c14008c, 0x11483b01780b005702b414808c, 0x1a208d, 0x1a208f, 0x146093, 0x33cc093, 0x19406a0270130095, 0x5a8274132095, 0x6a8274132095, 0x6a82d4132095, 0x6b827c132097, 0x6b82dc132097, 0x7601c00d906b0350190098, 0x492098, 0x6d81fe0b805b828c13e099, 0x36c0c105b828c13e099, 0x304142099, 0x6c835c1aa099, 0x110828c13c09c, 0xcdd663413c09c, 0x679813c09c, 0x3b80e006e835019809c, 0x30414209d, 0x4b81ac06082b414609d, 0x6082f416a09d, 0x7e830417a09d, 0x7083741aa09d, 0x30414209f, 0x7f830417e09f, 0x37c17e09f, 0xf004001c20de06e03601a00a0, 0xcdd66341820a1, 0x1a20a1, 0x14a0a3, 0x14e0a3, 0x9703580fd078830415a0a3, 0x1660a3, 0x1ca0a3, 0x1ce0a3, 0x1e60a3, 0x33180a3, 0x34820a3, 0x35ea0a3, 0x6d9b6160a3, 0xd6039419a0bc05802b41540a4, 0x8b01e80ec07403941880a4, 0x8c01e80ec07403941880a4, 0x7282d41520a5, 0x6d81ec0be05c02dc1640a6, 0x1b60d903d81e40be05c02dc1680a6, 0x5b82bc1520a7, 0x5f82dc1660a7, 0x7883a41ca0a9, 0x7c83a41ca0a9, 0x7883a41ce0a9, 0x36cdb0b07883a81d20a9, 0x4ba0ac, 0x6082f416a0ad, 0x8881fa0e8072831016a0ad, 0x7883b419a0ad, 0x7e83b41ca0ad, 0x7e83c41da0ad, 0x6082fc16e0af, 0x1820b1, 0x7e830417a0b5, 0x7e83d41aa0b5, 0x7f830417e0b7, 0x7f83dc1ae0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01d00b8, 0x88c2000fd07a03b01b80bc, 0x8c02000fd07a03b01b80bc, 0x3f41ba0bd, 0x3fc1be0bf, 0x3fc1de0bf, 0x1b6708083c81e20c1, 0x8083f41f20c1, 0x7283341920c5, 0x6e83641aa0c5, 0x3841a20c9, 0x7c83641aa0c9, 0x7c83841b20c9, 0x7281980cb, 0x3c41a20cd, 0x7e83741aa0cd, 0x7e83c41da0cd, 0x3c41a20cf, 0x3c41c20d1, 0x7883bc1d20d1, 0x7c83641ae0d5, 0x7c83841b20d5, 0x7e83e41ea0d5, 0x7c83dc1b20d7, 0x7f83841be0d7, 0xdeb6c2c1cc0e4, 0x1ce0e5, 0x1d60e5, 0x7e83e41ea0e5, 0x1fa0eb, 0x5420f0, 0xdb383f81f80f2, 0x1fa0f3, 0x1fe0fd, 0x37ae119, 0x37ae141, 0x37ae149, 0x37ae161, 0x37ae171, 0x37ae179, 0x442195, 0x438199, 0x440199, 0x444199, 0x450199, 0x45a199, 0x4421a5, 0x4401a9, 0x4441a9, 0x4521a9, 0x4581a9, 0x4421ad, 0x4521af, 0x43a1b3, 0x4421b5, 0x4581b5, 0x4621b5, 0x43a1b7, 0x4401b7, 0x4441b7, 0x4381c1, 0x4401c1, 0x4461c1, 0x4501c1, 0x4621c1, 0x45a1c9, 0x4601cb, 0x4381cd, 0x4421cd, 0x4601cd, 0x4601d9, 0x4601dd, 0x4461e1, 0x4421f5, 0x4381f9, 0x4401f9, 0x4441f9, 0x4501f9, 0x4601f9, 0xa804b8258, 0x337598f, 0x33cd9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x35e9ac9, 0x36c9b0b, 0x15004001fa0e807283041700a90500220080028, 0x3041700a904c82180f0061, 0x3041700a904301e00c2059, 0xd7a6b1f481a130fc04602000f9074039c1b20d505e02e015a0a904c02200b00220100064014008, 0xdebebd358fa40d09e6e83f010007e83e41d00d905c026010c07303081600aa05001800b4032008, 0x3a01ce0c105c02a410c078038818409203a, 0x3a01ce0c105c02a410c078038818409003a, 0x7203401820b805482180f0061]
def ts : List Step := [⟨0x1ca0c105c02a410c07803801840ae049,46,0x9e812f027202400200195019801cc026000e02c804380d0809602c404d806200d4003603640b180c5003001e80cc819b00f60670076006e014c02000cf809e00240290068816001da05a800b00c80172068806100c3⟩, ⟨0x7e02000f907a03a01ae0b8,3,0x5740a30145⟩, ⟨0x3941b00c105c02a410c0780380184092029,66,0x968139015403fc00280060282022c09800e7000201900160009004e01380278140033003ac01a809602d005a8010819d033c068406a007b0078006c06c8163003001b805300c801a205800bc8191022803a40ca00ea032006a405a01a8019202e40d1013602c4053406280c4018401e80ce00ec0100030c0cf80ed⟩, ⟨0x9204620fd07c83941820b80548184080028,3,0x3300200042⟩, ⟨0xe506082e015208603c01c00c2049,42,0x58000802b400040d50009035606500d480b403500534087009602d40320010819d033c032405c81a20342058809b00c401a2058001e001b01b2058c06280c2003001e80ce00ec0100030c0cf80ed⟩, ⟨0x37afaf4d6383e41e80ec07283401920a905201d80dc06702b80e405a029011006402400a,12,0x30e04b807a800400020030050003e009400fc09b00fa⟩, ⟨0xdebebd33742a00fc03f41f20e506803241820b8054826010c076037019c0b004001c8088032012,29,0x116029c045c0a4012f031a068002001ad027a04e402800900128021805a0152035205140ce00ec021c05a00b10136003003d007d014d⟩, ⟨0x6803041700a904301e00e0061,60,0xb805040980064004e041c0d580e902f805b80ca0191035c00c803a80f401f402880d600dd01aa006c01e00ce01a201ec03d008001b2067c0ce00ec0334066007580e302c605340b2010e006a02580768168019000840ce819e019202e40d100c301840684068016002c4069c06280c4⟩, ⟨0xd85ebd3537a130b805202300fd07c83c01d00e506c830413008603f01c40c205802b812408003a01c80a4032008,39,0x51c0aa813b027a02a809c8006010c00040a0815b0014027803200b00028004c0138011009606700cd014d02c4003c02b8164006a02b801e80e502ce029803e819d033c007403e00e3⟩, ⟨0x2a00fc03f41f20e506403041700a904c0184080028,19,0x53c0a4012f027a043409c8090012806300ca80cc035601080870145035204d80b1014d⟩, ⟨0x1f806803041700a904301e00c2049,43,0x1580d8007c00fe01300d880b4035205140ce00ec033003ac071814d012c03b40b4016a02d800580640021033a067806481a101a005880628136034e0310057005702c8030c05f81af0172068806100a6⟩, ⟨0x6f5f539a130e006d035010007e83d01d00e506082e015209804301f80b004001d00c0052019,19,0x3cc07c81340118018c0a08130012401900328069008600a003e007d01da05000718168⟩, ⟨0xfc83401820b805482180f0061,41,0xd010800680d981ab030c05dc0be0194032606440cc00eb029a043804b00ed02d400840ce819e019205880628136034e031005f800f00ae059001a81a1002c032005c81a20184030c05701af⟩, ⟨0xdebebd33ce1f807e83e41e00e506803241820b8054826010c07e03901c40b005002000e8052019,43,0x5dc0c280f3012604cc09f805400aa06b801c8069015a00a00250140033005a0068003d01ca059c06f0146033601f40ce819e003a015803e00e301da015c0b200fa012802400a9014502c4053409b010e⟩, ⟨0x6803041700a904301e00c203a,58,0x8b014e022e0520097818d034006ac0da813d034804e402800900128021803a815201e803e803c807c00fa0670076019a033003ac071810e012c03b40b40016019000840ce819e01920684057005702c8030c05f81af01720688061014502c405340628136034e03100d901b4⟩, ⟨0x3401820b805482180f0061,7,0x1f804081b6036406d007680c4⟩, ⟨0x7203041700a904301e00e0061,50,0xc901840346023009c8094010c032c043815c01dc00f003d00d901b0067007600df01de0660075814d018a043801a809602d000580640021034203ec09080170332066c03e8082036e067c076819d033c032406180c10172068806100c4⟩, ⟨0x1d00e706082e015208603c01c40c203a,2,0xd301a5⟩, ⟨0x3901820b805482180f0061,13,0x1b9018006e006080c4017206880610082036e030c0cf80ed⟩, ⟨0x3041700a904301e00e0061,35,0x4e4048808602a2054003c80ee035801e806c819c01d806680cc00eb034202580b400c8033a067806480b90344030804101b70186067c0768162018a04d80dd00c4⟩, ⟨0x1820b805482180f0061,49,0x102027a04e404301850266032c046008801160504098006900c800a002180db00ae06ec0d00136037401f4041012101f6040c0db8021033a05a00cf00960190032405c81a203420590061814d018803140cc00eb0184067c0768140⟩, ⟨0x1a3e11086d835c14007f83541820b8056828c13208003e8104070020,12,0xd4043c018011300be04600cd0122024a05e40be009c⟩, ⟨0xd1f08843801b60d704001fe0d806b83541900c105c026411008604001f40f20480208088040018,18,0xa2002400d401b4018809900a200bc01b81bd00e405a4051811101d606600cd017c⟩, ⟨0x7e03a41c80d006082e015208603801840b203a,54,0x8f811b0114045408e814a011a06f80c7018402fe05e8071017102de05c80b800e6004a05300b280b001680360096012b0250049c07400eb0200041808880f8007606600110036032c0668013007800ec00b405880b5014a02e805d819c01d806f006b00ed⟩, ⟨0x1b0b072030410c0790308160092041,10,0xaf8049024e02e4021009700e4026c07780e1⟩, ⟨0x1a40cdd66342000ff07083601ae0d50680304170099044010006c018,10,0x8d8068023e02340c7018402e20094088815e⟩, ⟨0xd8585e014608003e81e40d005802a812408e045,5,0x9f019a02e004e80b3⟩, ⟨0xdebec2f5379ba07f83c41b00d506803101820b8051826411008003c81840b004902000a4040018,30,0x5480ab017a04e40c5003300e805c00e0802500ca02d00240045009a01240ce00a4025204a80cf012b02d405ac0a60128025803880730026⟩, ⟨0x36ce2a008003041700a90518220080028,9,0x8e030804e40bb0175032a01040210140⟩, ⟨0x37afb0bd4de6e81fe0f106a83401880c105c026411008604001e40c20580248100052018,9,0x1120168070c0268036033804ac05c816a⟩, ⟨0x684c2000ff06a83041700a304c810006c034,16,0x2260464087806202fe05f00c101830124050c0348064024404940950065⟩, ⟨0x1f80e406803041700a904c821810007003401840b0049,36,0x32e07140cc0029038c01200228049038802c00e1009e01c4005000980e6029800580b6816a02ca03600af812c025604a009380b9033803b006d00a4038006f007680f8⟩, ⟨0x6c2c1d20e405482040f2061,3,0x4dc06380c6⟩, ⟨0x3f01d20e406082e015208603801840b203a,42,0x80053003205e80bc817202e002b001280a102ae056405800b4033c0360095812701d003ac08001060330008801b0016033403ec0820078014601d80df802d016202d4052819c01d806f006b00ed⟩, ⟨0x1b0bd4d83c41a20a30340160092008,7,0x5405500ac02a8055c0cf012b⟩, ⟨0x1bd7d85828c1000790308124052019,2,0x148049⟩, ⟨0x1bd7cdd0a801e20d006203041700a904c021810007d0308160092040,32,0x14e054c05400ab017a062c0c401390066032807b00f7032a03300e200420396048001100ec037804a40cf012b02d60530094012c017203b40520035⟩, ⟨0x1bd7d85eb1f42610007f83041700a304001e40d006102c0124080029,26,0x66804c019e02d005c014401bc04c40bf81820124050c034806400ca0120022804902460494095812a02d405b407100e6⟩, ⟨0x7e03901820b8054821810007003401840b0049,61,0x13200d205fc0bd814b020201b006f018901ae04f003800b8015202a804780bc015602f409c803301f203d80ca80cc038801080e68198032e073001a81c70394027800981c00148067007601bc01b4048c095019e025605a80b5816d002c057c0a600d8024e03880730165025804a007680b9⟩, ⟨0x1b0bd63e8f81fe0e907203201820b804c82181000790308160090041,33,0x5d02f805d00850180016004c40a180de01660370035003800e201c00358046008401c804d009c0136034c01d0123024a04ac0b6815f024e038807300b9⟩, ⟨0xd85e8f82000ff07203201820b804302000f206802c0120080038,21,0x1840302024801c00650262050c06f006700d401c4038006b01c200e8091812502da057c09380b9⟩, ⟨0xd1f0a802000fc07483901900c105c02a414009904301840b0048,30,0x87817f022606080c18119012401800a1806a00700194024004503a007100e780f8033803b007080d3007405940960128017207200de00ed⟩, ⟨0x1f80e907203041700a904301c00c203a,56,0x2f8060002d809501b807400150029003e010800f0195005c00dc09c8119027401800a1806a007000ac033002003a20660090019a00f001d80e700e201cc06740a6016d02d005940cf00d802be04b009581290250049c01d00b90392038406d00d301ac07200de00ed⟩, ⟨0x347d9ba0da06b83580fd07883201820b804c821810007f03c8120082020,19,0x14801b803102480214039009c02d2028c01d819601d004000830122024a03ac0cc019a⟩, ⟨0x1d20e406082e015208603801840b203a,53,0x11f023c056008a009402340524046008d03a606380c2017a02f805e40b8817202e000940a600b001680360072012c0256049c07400eb020004180cc011101f000d80cd0022004c01e003b002d016202d405280bb033803b006b01c8037803b40b301d2⟩, ⟨0x66e833210007e83041700a304c810006c034,13,0x1100228016008d0141011806100bf817102de04a40950111⟩, ⟨0x3617ac7cdd05202000fd06082e014609904401a00c2058024811c08a04001b00d0052018,13,0xb00060334003809d016000940ea80b4009a04a409580a4⟩, ⟨0x1b0bd638a802000fd06082e01520a304c82000f20680308160092040,35,0x44c084011000b405fc0c7817c028406080c180590118050403480640330065c0eb0048008a072c02481c4022203e0070812a0258004c052001402d400580700167⟩, ⟨0x33742a007e83c41820b8054828c1300860400184092040,21,0x89027c04e404a00f6032a03300e2004203960088090012901c0059c0de014c02cc04b0076810e⟩, ⟨0x1a1308003f41aa0c105c028c080034,14,0x7e8117023805f402c8062028403f80828122024a0504032012a⟩, ⟨0xd85eb1f42610007e83041700a9051826010007903401840b004902000a4040018,21,0x1c0000000800580cd000e027405801d9001e011402200490256004c052001402d400580700167⟩, ⟨0xdb38a804900fd07883041700a90518184080028,12,0x11204f809c809401f203d80ca80cc038801080a60166⟩, ⟨0x2a007e83c41c80c105c02a410c08003401840b0049,20,0x3b4072c0ed8198032e076001a810e03ae07000ce00ec01c0059c0de014c02cc04b005c80ed⟩, ⟨0x6c2c1fa0f1064030417008604001e40d006102c0120082020,32,0x290055805e80af02fc02dc01a0061028202f806e003800e201bc0230042013001c804e009b007403900cf012b02d605b407001670298059809600b9⟩, ⟨0xd85eb1f47d9ba08003f41900c105c026411008604001e40d00580240100070029,24,0x1e002c00ea8038021802c802380b4019a02d8069006a00e201bc035803a025603900b680e002ce048009480b9⟩, ⟨0x1a3ecdd0a802000fd06403041700a904c82181000790340160090040,26,0x8a011000bc05fc0be0182030602300a0806a0070012002281de038803e00ce00ec00740488092812c01da048009480b9⟩, ⟨0xe907203041700a904301c00c203a,39,0x1640a080dc007000a80ed8066004004380ef81dd024000d803c007603b806740a6016d02d0067806c00e0025804ac0948127007402e40ea016602ce074806d00d301ac07200de00ed⟩, ⟨0x3727b0b07482a40e003b,5,0x1380100020c042019f⟩, ⟨0x3a41820b805482180e0061,16,0xee02940cd00b90330036406380eb026a04980b081e003c203bc07681bc⟩, ⟨0x3a01b00d706a82e01600a90518280132018,13,0xfc02160424078802302e605e00ba80f201f0009807f0105⟩]
def os : List (Nat × Nat) := [(424,0x1ca0c105c02a410c07803801840ae049), (425,0x7e02000f907a03a01ae0b8), (426,0x3941b00c105c02a410c0780380184092029), (427,0x9204620fd07c83941820b80548184080028), (428,0xe506082e015208603c01c00c2049), (429,0x37afaf4d6383e41e80ec07283401920a905201d80dc06702b80e405a029011006402400a), (430,0xdebebd33742a00fc03f41f20e506803241820b8054826010c076037019c0b004001c8088032012), (431,0x6803041700a904301e00e0061), (432,0xd85ebd3537a130b805202300fd07c83c01d00e506c830413008603f01c40c205802b812408003a01c80a4032008), (433,0x2a00fc03f41f20e506403041700a904c0184080028), (434,0x1f806803041700a904301e00c2049), (435,0x6f5f539a130e006d035010007e83d01d00e506082e015209804301f80b004001d00c0052019), (436,0xfc83401820b805482180f0061), (437,0xdebebd33ce1f807e83e41e00e506803241820b8054826010c07e03901c40b005002000e8052019), (438,0x6803041700a904301e00c203a), (439,0x3401820b805482180f0061), (440,0x7203041700a904301e00e0061), (441,0x1d00e706082e015208603c01c40c203a), (442,0x3901820b805482180f0061), (443,0x3041700a904301e00e0061), (444,0x1820b805482180f0061), (445,0x1a3e11086d835c14007f83541820b8056828c13208003e8104070020), (446,0xd1f08843801b60d704001fe0d806b83541900c105c026411008604001f40f20480208088040018), (447,0x7e03a41c80d006082e015208603801840b203a), (448,0x1b0b072030410c0790308160092041), (449,0x1a40cdd66342000ff07083601ae0d50680304170099044010006c018), (450,0xd8585e014608003e81e40d005802a812408e045), (451,0xdebec2f5379ba07f83c41b00d506803101820b8051826411008003c81840b004902000a4040018), (452,0x36ce2a008003041700a90518220080028), (453,0x37afb0bd4de6e81fe0f106a83401880c105c026411008604001e40c20580248100052018), (454,0x684c2000ff06a83041700a304c810006c034), (455,0x1f80e406803041700a904c821810007003401840b0049), (456,0x6c2c1d20e405482040f2061), (457,0x3f01d20e406082e015208603801840b203a), (458,0x1b0bd4d83c41a20a30340160092008), (459,0x1bd7d85828c1000790308124052019), (460,0x1bd7cdd0a801e20d006203041700a904c021810007d0308160092040), (461,0x1bd7d85eb1f42610007f83041700a304001e40d006102c0124080029), (462,0x7e03901820b8054821810007003401840b0049), (463,0x1b0bd63e8f81fe0e907203201820b804c82181000790308160090041), (464,0xd85e8f82000ff07203201820b804302000f206802c0120080038), (465,0xd1f0a802000fc07483901900c105c02a414009904301840b0048), (466,0x1f80e907203041700a904301c00c203a), (467,0x347d9ba0da06b83580fd07883201820b804c821810007f03c8120082020), (468,0x1d20e406082e015208603801840b203a), (469,0x66e833210007e83041700a304c810006c034), (470,0x3617ac7cdd05202000fd06082e014609904401a00c2058024811c08a04001b00d0052018), (471,0x1b0bd638a802000fd06082e01520a304c82000f20680308160092040), (472,0x33742a007e83c41820b8054828c1300860400184092040), (473,0x1a1308003f41aa0c105c028c080034), (474,0xd85eb1f42610007e83041700a9051826010007903401840b004902000a4040018), (475,0xdb38a804900fd07883041700a90518184080028), (476,0x2a007e83c41c80c105c02a410c08003401840b0049), (477,0x6c2c1fa0f1064030417008604001e40d006102c0120082020), (478,0xd85eb1f47d9ba08003f41900c105c026411008604001e40d00580240100070029), (479,0x1a3ecdd0a802000fd06403041700a904c82181000790340160090040), (480,0xe907203041700a904301c00c203a), (481,0x3727b0b07482a40e003b), (482,0x3a41820b805482180e0061), (483,0x3a01b00d706a82e01600a90518280132018)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 424 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x3ef1f54eec7753b99dace9a74639e9cb0e566f637a1b48d826b835798c8bf65c72d8164cb0a5802be14dca38518286134c9a44bb2280fe47ce3e61f20f806dc30a1840b7454a2a214c0a5c5002100f787943c61da0eb07543781500a605281960a50070014002000 else (if page<2 then 0x6123045808bf35f5afa9776bba5dc2ed1766b9b5cb2e0d6e4b715b82d35680b3b59a2cc165cb2d58a2c395eaaf15772bb55ccae056dab6158eaba55a2acd526a8d53f29914a8a3e510a6b535898549ba3b51c88e3461a2e914a89a44ba259124886441a18107281f else 0x851bfc1fdafeb7f13f4df92fc77e0befdf72fb47d7beb5f4ef9f7adbd5de6ef037513a39cf6e7a72eb851bd2dd96e6b731b7edb96dc3681b0ed6c6b5b5a9accd36699b4c5a44d0e6853425a06d0268033fd9f0cf6678b3619a6cd1662b28591ec6f630b1798b8c38)) else (if page<5 then (if page<4 then 0xa0ad052817408a024ff27f33f79f7cfba7bf3d99e64f2a7873c197ecbce5cd2e596e4b625af2c095d4aa254f2a49514a5652729293d49b64d926a92548ba4592218ecc7463251778b2c52225f12688fc40e1ef0db868c32618b0c085c42de1690b385942c615d0a7 else 0xb605adad696b1b555a96d43693b48da42d1f650b22d8dec6d61fb08583ec11603b015806bff5feafdd7eabe75f0af1d78ab875bfad7d67eb3b591ac2d5feafb578ab955aeacd565ab1556ea59526a92d48aa3b4faa7bd2e296d4b5a58d24a90f47fa285092841417) else (if page<6 then 0xcda66cf3659afcd4669733b994cc9e64b323986cc2660f305981cc065d72db959ca064071dd89ac43e1eb0ef871c32e0fb073835c19e0130077febfc5fd6fd17e6bec5f52f997c9bde5ec2f5b7a9bbfddbeebf759ba35d16e77739b9b5c96e41705b815bcaddf6d2 else 0xd576ab754faa3d516a5b505a80d3869ab4d1a67d32698f4c5a61d2e696b49fa42d2068ff47da3dd196857419a06cf5679b3cb9e4ceee7333959c9ce4671f36d9b5))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6775 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6775 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6775 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6775 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6775 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6775 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 32, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6775 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 416) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6775 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6775) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank69970) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg416 : ∀ k : Fin 8, 6775 ≤ seedRef (416+k.val) ∧ seedRef (416+k.val) < 6831 ∧ seedMask (416+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (416+k.val)-6775) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 416 ≤ i) (hi : i < 424) : 6775 ≤ seedRef (i) ∧ seedRef (i) < 6831 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-6775) := by
  have h := origin1Pg416 ⟨i-416,by omega⟩
  rw [show 416+(i-416)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 6775 ≤ i) (hi : i < 6831) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh1) (i-6775) := by
  simpa only [show 6775+(i-6775)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25FreshAt1 (i-6775) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6831, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25State1) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs416 : i < 416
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 60 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh2) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 60, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<60) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<60) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25State2]
  by_cases h : i<6831
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6831 < 60 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6831) hj
    change Sat f (wantedMask (i-6831))
    rw [q]
    exact outGood f good _ hj
