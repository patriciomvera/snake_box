import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0xdeb81c40c202d0100038018008, 0x5200d00500248118088008, 0xdeb82a40c2009, 0x6f5c0b803c010007402800c, 0x13405a00d, 0x5681b405a00d, 0x11e00f, 0x6601c20b804c82200b2015, 0x7e035819808003e41d00c906002e01600ad0518274080018, 0x9703300f507083601800b804c82200c0018, 0xcc03601700a004c8250110018, 0xcc03601700a004c8258110018, 0x19807083601aa0b804e8264110018, 0xcf306601b00b805b82d4110018, 0x3a01b00d706a82e01600a90518280132018, 0x492018, 0xd1f05001800b4040010405a019, 0x50018008002080dc05e019, 0x3c8104072019, 0x4c8164072019, 0x2c8154092019, 0x2c815c092019, 0x308164092019, 0x3c8164092019, 0x3081640aa019, 0x3c81640aa019, 0x3081640ae019, 0x3c81640ae019, 0x3c81840b2019, 0x35e9ac706b03500b2019, 0x920132019, 0x4900c0030010407a01d, 0x3e810407a01d, 0x5801c0080030817809a01d, 0x2080fc05e01f, 0x3f810407e01f, 0x50018008002080f0070020, 0x50018008002080f8070020, 0x50018008002080f8078020, 0x3500e805c02a4146028, 0x6a01d00b80548298148028, 0x4b2028, 0x3c8104072029, 0x35380b10300120080029, 0x6d9c18008003c81c40de06d0340184082029, 0x2c4092029, 0x5c01e0080038819409a029, 0x361617007802a414608003e81c409e029, 0x15005c010007f038819c0a0029, 0x5c015207903881b00c2029, 0xd858a802e00a303881b00c2029, 0x1a9b0b803c019c0cc04001c40ca029, 0x1b0b07c01c40d2029, 0x28c0d2029, 0x960152029, 0x1a1415002c405c02c, 0x68f81700a304e826406802c, 0x6b01780ad055029011802c, 0x6b01d80bc05682a814802c, 0x684815802c, 0x4ba02c, 0xdeb82000fa074030813406a02d, 0x3e810407a02d, 0x6d9c2e00f004001a009a02d, 0x3881b409a02d, 0x5c01e008003881b809a02d, 0xdb385c01e008003e81a00c202d, 0x3881b40ca02d, 0x1b67d646a6c2e00e106882000d002d, 0x3e81c40da02d, 0x97015a02d, 0x34241ae077028c11c02e, 0x34241ae077033c14602e, 0x3f810407e02f, 0x3f81c40de02f, 0x68f8168034, 0x12e0104072035, 0x3e810407a035, 0xd20684c16c036, 0x68f816c036, 0x3c8104072037, 0x12e0104072037, 0x3c81a40b2039, 0x3c81d40b2039, 0x25c12401e40c0039, 0x6f5c10007d03a01b00b803c, 0x17a03d, 0x1fc0de03f, 0x1f20e906002a4090040, 0x1a9c0640300090040, 0xfc06002180fe040, 0x5c01e007103701a00c2041, 0xdb3eb235360e106881fc0d0041, 0x18a045, 0x1bc0ce047, 0x1ac80708344098048, 0x1c40a2049, 0x3081640aa049, 0x3c81640aa049, 0x3081640ae049, 0x3c81640ae049, 0x1b0b05181c40d2049, 0x4001d80e106e036019a0c405002300c004c, 0x3591a9b15009904b024806701c40de04c, 0xd646a6c19804c, 0x1840a204d, 0xdb385c01e008003881a00ce04d, 0x5c01e008003e81c40d004d, 0x1dc0e806c033c1940c9063023811004e, 0xd646a6c19c04e, 0x1c40a204f, 0x3f81c40de04f, 0x5c01e008003881b00d0050, 0x36ce0f004001b80d0050, 0x5c01e008003881b80d8050, 0x6d9f617a9b0b803c019c0cc05181e40e2050, 0x1c40c2051, 0x1a2051, 0x6b1c3f010007e83e41d00d805c01e00ac054, 0x6b1c3f010007f83e41d00d805c01e00ac054, 0xd7a6b1c1a8054, 0x3c81840b2055, 0xd7a6b1c1ac056, 0x30817c0b2057, 0x3c81840b2057, 0x600218100058, 0x35e9ac706b03500c2059, 0x35e9ac706b03500f2059, 0x1b2059, 0x1ba05d, 0x1fc0de05f, 0x36160ff07c83a01b00b805182800e0060, 0x1af08003f41c20d80678248114060, 0x35210007f83e41d00e106802e0132060, 0x33cc1e008003841b00d706a8340140060, 0xf003841bc0dc06c0340140060, 0xf003fc1c20dc06c0340140060, 0xf004001c20dc06c0340140060, 0x36ce1e008003dc1ea0e106c0340140060, 0xd8588b44460f906c0334146060, 0x1b6711684001c20d806a8340146060, 0x1b67d8588b42000d806a8340146060, 0xd858380146060, 0x26412e0920180060, 0x9241c2061, 0x9741c2061, 0xd85828c0cc064, 0x36160f907482a40cc064, 0x1b6703f01c40da065, 0x1b0b12e028c0f2069, 0x1d2069, 0x1da06d, 0x1de06f, 0x6c2c1d20e607202a40f0070, 0x1b6708003e41e20ed07403601920b8054828c110070, 0x7c83c41d80d0054828c132070, 0x6d9c162070, 0x6d9c1e0070, 0xa801e2071, 0x1ea075, 0x1ac70d403e41700b0054828c132078, 0x6c2c1d20b8054828c132078, 0x6d9c4c825c12404041e4078, 0x6d9c1f0078, 0x1f2079, 0xd85828c0fc07c, 0x1b0b07303900fc07c, 0xd8583f414607e, 0x1fe07f, 0x6082e0152086, 0xd4d02e0152086, 0xd8502e0152086, 0x146087, 0x6a01d00b805802a4146088, 0x11a089, 0x11e089, 0x2a4132089, 0x142089, 0x324152089, 0x1a2089, 0x14608b, 0x6b01d80bc05802b414608c, 0x9703580bc05682a814808c, 0x27412a08d, 0x33415a08d, 0x1a208f, 0x146093, 0x5a8274132095, 0x6a8274132095, 0x6a82d4132095, 0x1f80ca03f41f20e807082e0138095, 0x2f413a095, 0x37413a095, 0x6e835418a095, 0x7a83741aa095, 0x9941ea095, 0x6b827c132097, 0x37c13e097, 0x6f835c18e097, 0x7b835c18e097, 0x7b837c1ae097, 0x492098, 0x1f808003fc1f20f106b82e0152099, 0x7201d00d50668324152099, 0x110828c13c09c, 0x7083741aa09d, 0x70837c1ae09f, 0xf004001c20de06e03601a00a0, 0x14a0a3, 0x14e0a3, 0x6a01f20c905c02c01520a3, 0x1560a3, 0x1660a3, 0x1ca0a3, 0x1ce0a3, 0x1b0b08083e41e20a3, 0x1e60a3, 0x33180a3, 0x34820a3, 0x35ea0a3, 0x6d9b6160a3, 0x2c415a0a9, 0x3c41620a9, 0x7201d00d806803241880a9, 0x7201d00e106c032418c0a9, 0x7201d00e106b833c1920a9, 0x7883a41920a9, 0x7c83c41d20a9, 0x4ba0ac, 0x4ca0b4, 0xfc04001f20e806c03541700b5, 0x7c83d41aa0b5, 0x7c83dc1ae0b7, 0x7e02000f907b03a01aa0b8, 0xfc04001fe0f907403601ae0b8, 0x7e01fe0f907a03a01b00b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x4041fa0bd, 0x26412e09201c00c0, 0x6a83341920c5, 0x6b833c1920c7, 0x7201d00d706a833c19a0c9, 0x3841a20c9, 0x3c41a20c9, 0x7281980cb, 0x3841a20cd, 0x7083741aa0cd, 0x3dc0fe07803bc1cc0ce, 0x3841a20cf, 0x3c41c20d1, 0x7e83841ba0d5, 0xa803e010007883b81d00e1, 0x1b6708083c81e20e1, 0x1b6708083e41e40e1, 0xdeb6c2c1cc0e4, 0x22808083f81e40ed, 0x4041fa0ed, 0x3fc1ee0ef, 0x5420f0, 0x1b6708083e41e40f1, 0xdb383f81f80f2, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae161, 0x37ae171, 0x442195, 0x444199, 0x450199, 0x45a199, 0x4381a9, 0x4401a9, 0x4441a9, 0x4521a9, 0x4581a9, 0x4621a9, 0x4421ad, 0x43a1af, 0x4421b5, 0x43a1b7, 0x45a1c9, 0x4421cb, 0x4461e1, 0x4501e1, 0x45a1e1, 0x43a1ef, 0x4461f1, 0x4401f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x9704b0248, 0xa844b8248, 0xa844ba249, 0xa804b8258, 0x542259, 0x34259e7, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x35e9ac9, 0x663413801c, 0x663413c01e, 0x21803c01c, 0x2180c2021, 0x26010c018, 0x218082021, 0x218042019, 0xd4e68fc190048, 0xcc686601ae0d505c0264110018, 0xd4e68fc180040, 0x66341c20a1, 0x26010c009, 0xd4e68fc2800c004000f8070020, 0x6f5c4620e0068028011c061, 0xc005a0218080034, 0xc80600218090040, 0xc8056021809002c, 0x6634142099, 0x34241ae05181fc08203f, 0xdb02e016e0a304c81fc08203f, 0x198d0a0030010007f02080e005a020, 0x96014602c, 0x1600a6038019808604001b00c2050027813401e00c, 0x1a9c0640300090021, 0x347d98d0da02e01640a404c810407a02d, 0x3a41700a904c82180e2068, 0xd603b01600ad051810407a02d, 0x490140060021810007f0300104070020, 0x2480a0030010007d030010407a020, 0x6c2c1d20c00548218082020, 0x37ae0f0060028c13008003f81c4082029, 0x4b80f906c03001700a9051810407a02d, 0x3fc1f20e006c03001700a905182000c2041, 0x6c2c3520fd07c83a01b00b805802b4146060, 0x6a6c35216007e83e41d00e005c02c015a0a304001840bc059, 0x1a807c83a01700b0054828c082039, 0xf906002e015a0a9051820008202d, 0x3500e805c02b01520a30400184080029, 0x6601700a905181e40c2059, 0x1f20b805882a4146080, 0x9601f20d405c02a414609d04c8200090018]
def ts : List Step := [⟨0x1f20d705c02b41520a304c82000c2018,49,0xd70010027409f003202a6025c01c80b501a0034c06e010a01fe035806a81150246045005b80bf001404a0014815700c201e006d80cc0188002c058010e02260440050012c015400380a000d901420290055808000fa02a40560156⟩, ⟨0xf906b82e01520a304c82000c2018,54,0x22013f019e038006400c701da028807780e402b000d4014815701ca030005d8061019801e0062000e01b004b806d80dc021403fc06b00d5014202ac0880119023a048c08a000f0014002c058008000fa02a4087011301400558052012c015402b00a000d9⟩, ⟨0x9701f20d605c02a41460990400184052018,60,0xd6017c04e80a5019e03f005400c20204041407600e9017c031405100ef0198039405e00bd00c601f806c012e01b8042807f80d601aa0284055810b0220047408f811102460450007800a001602c0040007d0152043808980a0014805580a000d900f4036c09600aa015800d40940036⟩, ⟨0x4b80f906b02e01520a304c8200052018,23,0x3b007f0009011c056806c00dc010001f405480b0014202ac08701130246045005000a4025802a80560156⟩, ⟨0x1f20b805682a414609904001a00c002d,25,0x85020a011007f0150011c036009700db01b8042807f80d601aa020003e80a9014202ac05000a4025802a80560156⟩, ⟨0xf906b02e01520a304c8200052018,41,0x680042032c097813e0178024403d806300fc05700a980e40078056c01a812e021203fc06b00d5014202ac08c800a021c044c05000a402ac02c00a000d9010001f4054807a01b604b005500ac⟩, ⟨0x1f20e005c02a41460990400184080018,35,0x1a001080cb025e04f805e007b00c601f803d0159001404b806d810901fe035806a808000fa02a40a000d9016002840558119021c044c05000a4025802a80560156⟩, ⟨0x2a007c83c41b00c905c02a4146099,11,0x26804d80f4013c035c06e00b00142029005580ac⟩, ⟨0xf905c02b41520a304c82000c202d,55,0x3c4036006d0130051400300410000010004e815f00d2001007a8068019601e003d013e024c006000d0016003c05780488002026404b806d80dc0210042408500ff01ac0354040007d01600284055811a0220046408980a0014804b0055015602a602a40560046⟩, ⟨0x7c82e015a0a9051826410002d,30,0x2c806501e6020c042810501fc05700a8008e02c0054c06c012d025c036c06e008000fa02a40a000d9014202ac05000a4025802a80560156⟩, ⟨0x97036819806402e01520a304c820009002d,29,0xd009e012c0098051009804a4012012a028e051809b005901a0035006c812d025c036c08300ff0156035806a808000fa02a405600b0⟩, ⟨0xf906482e01520a304c820005a018,32,0x11601a00ac803f02ba00d40af8029024a0490007812e01b6037008500ff0156035806a808000fa02a408981110140029009600aa015805580720161⟩, ⟨0x1b0bd6388b44460f907403341920a905182640b2019,7,0x6003c008b0196036c0400119⟩, ⟨0x25907c83241700a9051826410002d,28,0x7e00d40af80290250037008500ff01ac0354040006802c8058c08881130140055805080a400fa02a409600ab015402b009700db⟩, ⟨0x3f00f907882e01520a304c81840b2019,17,0x10500ec032803d00180034036006d80dc025802a804000a10148035c05580ac⟩, ⟨0x7c83241700a9051826410002d,31,0x228047016601da03b007a00d70206049c0b2816301b8020003e80a90280036405080ab023a044c09181140140029009600aa015805580720161⟩, ⟨0x6d9f58e1f808003e41e40e805c0164092019,7,0x41403b0077002a005004000a4⟩, ⟨0x8003e41700a9051826410002d,36,0x2b20574047802901860490005000f02d003b006c00dc010001f4054814001b202c005080ab024604500b1016701c805840870113022e044005000a4025802a80560156⟩, ⟨0x3e41700a9051826410002d,27,0x1e80318159002c023807f016902c4059c072016101b0036c06e00ab00fa02a408b8110021c044c05000a4025802a80560156⟩, ⟨0x3e41700a90518264100018,29,0xbb01ca033004780c402b20574005800a001e020003e80a9028003640580110021c044c05000a4025802a80560156007800a40a2016a⟩, ⟨0x3e41700a90518264100060,43,0x248019806a013a03e407d008a01da03b003400fe0116023806c012e01b6037008500ff01ac0354040007d0152050006c80a10156044408e81130246045005000a4025802a80560156006a00a40a2016a⟩, ⟨0x6d9f58e1f808003e41e40e806c02e00ac054,4,0x20a01d803b80a4⟩, ⟨0xd8586b02020fd076030014608003780e0058020,16,0x25400ec09d803a00ae03b805380d001a604b409700db020c03fc06b00d5⟩, ⟨0x1f20b8054828c132080,55,0x1a00b2006b027c02940a780a8020a05b80b68071012e01d0019009d02cc006000d0016012005b0009801e026a05ac01a8029025005100b50123022a045008881130220028005080d8025c036c06e012c0154042807f80ab01ac0354040007d015202b00520156⟩, ⟨0x1f808083fc1f20e805c02a4146080,53,0xf200ce00a40340072006a00f40228042007804640778113027a039406900e7013e04f805280eb029e02a0097010a01fe035806a808002ac0324081801600e80274082007a003401e000c008e01fc036006e00ab00fa02a4099816f025802a805600db⟩, ⟨0x10107e83e41d00b8054828c100028,39,0x1a002080b8010402d40a8811501c804400920144005000a406800d1025c036c0550109021403fc06b00d500fa02a40ab00c902de023807f009d0208036006e00a7015602b008080ee⟩, ⟨0x8083f41f20e805c02a4146080,41,0x3b02a203480950043010404f809c009200e205340180032006a05c4053812d025c036c0550109021403fc06b00d502ac040c00b013302de01f40548074013a041004700fe01b0037005580ac⟩, ⟨0x4041f20e805c02a4146080,21,0x11201a4048409f0170029e04140b9008002ac005804700fe01b00370055813302de01f405480ac⟩, ⟨0x2020f905c02a4146080,15,0x1600a60173002c023807f00d801b802ac03e80a9026a04cc0b780ac⟩, ⟨0x6c2f537a1208003e41d20d806a82a414608003f0180092008,32,0xba019800080f70170017801d8068012601140358094014a04b806d810700e2037004b807000c0025804c80a401c6042807f80d601aa04e404700d9⟩, ⟨0x6c2f53610007c83a41800a90518200032008,35,0x210024006d00de012802d01750130023803c0071002c0050095006000b004e004c80e30298025806a80b401740358096812e01b60370096008000fa029009a80ac⟩, ⟨0x4001f20e805c02c01520a30300164092019,18,0x5980ad01180448091012100f005a000a00d801b6037009600aa0100023805580ac⟩, ⟨0x6a01f20b8054828c100060,28,0x2960294012014a02a40164069012d025c036c08300ff01ac0354064813502ee05d809d00aa015605d0099816f02ac01f405480ac⟩, ⟨0x3e41aa0b8054828c100060,36,0x78023c00800e5026c016407300f3011804b409700db01b8041807f80d601aa0200064808e02ee05d809d00aa015605d0099816f02ac01f405480ac0226048c08a0178⟩, ⟨0x1f20b8054828c100060,51,0x44023812a009e03e009b005901d003a807c80f301f402e400e808a02f203b40760123023a047808b01140226043c0bc01770272023806c812d025c036c06e012c020c03fc06b00d5010001f40ab017602e804cc09d016f015402a405580ac⟩, ⟨0xf905c02a4146080,52,0x7602d80a70056004802440950152027804d802c80b1015c02bc05980d2015a044808a8123024204800b68018003400580bd017602e804d4099813a02de055806800d301b004b409700db01b804b0055010601fe02ac06b00d5010001f405480ac⟩, ⟨0x1d00b8054828c100061,36,0x58016c018803402a8009c06f009c01ba04480070140021a01e803c013302aa01f003c801c01b2036c09600aa021403fc06b00d5010001f405480a302f6037005580ac⟩, ⟨0xd8589201800a30400180082038,10,0xa580a50048052808300ff01ac035409a00ac⟩, ⟨0xd8589204501e00d603401800b0056828c12a080030010407a02d,21,0x100011202a006000a6025e05240a5801f01b0041807f80d601aa020003e8139011c036409a00ac⟩, ⟨0x1b60d702e014609903f810407e036,4,0x9c05040a100da⟩, ⟨0x3a01700a90518200082018,62,0x18005025e015406000810110041405380a502fe00980bf00070014043808e8118022c04540890113021e044006e80440050039001e005200a60140015005402fa02c0099800f01a0034406c012e01b602a8083010a01fe035806a808000fa02a4051817b01b804e4047017c0156036409a00ac⟩, ⟨0xe806c03541700a905182640fc060024010407e03d,33,0x11d0110044c07980ad026c00dc0668038004404a0097813102880414010004d007c029c05280d802560368096812e01b6037009c808e015602b006c80b0⟩, ⟨0x1d00b8054828c100041,55,0x44808e00ad010e00dc02e00ce0250025407d8130028800f008280490046050c05401810160032403c007a02fa009001280190036005c00901800268036009700db0256036809600aa020c03fc06b00d5010001f405480a302f6037009c808e02f802ac05600d9⟩, ⟨0xd403a01700a90518180090040,10,0x1580ad004e04b409700db016404f805480ac⟩, ⟨0x1d00b8054828c100019,39,0x1cc037009d01e001b407e80df01c2023408c8113030603cc03c007a027c006400d801701b004b806d812c0154042807f80d601aa020003e80a9014605ec06e008e02f802ac0560182⟩, ⟨0xd483a01ae0d005c02a4146080,36,0x18c0380043813e018001880660078018804dc06d812c0154028c0bd80dc0304044008c811d0014002c08701130160020003e80a90266061009c808e02f802ac05600d9⟩, ⟨0x6a41d00d005c02a4146080,37,0xc1010e037c062813e01980190006007a00fe061406d812c0154028c0bd80dc0304044008c811d0014002c08701130160020003e80a90266061009c808e02f802ac05600d9⟩, ⟨0x3617a9b0708344146079,11,0x1cc04e80f601f203e803a80dc021403fc06b00d5⟩, ⟨0xe805c02a4146080,18,0x168183015a009c0c30187016004cc0c20182011c05f005500a302f6037005580ac⟩, ⟨0x2e01520a30400180080018,38,0x8d810c010c04dc03d007800c8018802c80fd01c402740a400b002660360096008000fa02580c4013901b2061c04700a302f6037005500ab025204a809c00a9015804b409700db⟩, ⟨0xd8583c01520a304001a009e029,11,0x1bc0530071005e01b808500ff01ac035404e80dc⟩, ⟨0x6c2c1e00a304001a009a029,9,0x92005c01a808500ff01ac035404e80dc⟩]
def os : List (Nat × Nat) := [(344,0x1f20d705c02b41520a304c82000c2018), (345,0xf906b82e01520a304c82000c2018), (346,0x9701f20d605c02a41460990400184052018), (347,0x4b80f906b02e01520a304c8200052018), (348,0x1f20b805682a414609904001a00c002d), (349,0xf906b02e01520a304c8200052018), (350,0x1f20e005c02a41460990400184080018), (351,0x2a007c83c41b00c905c02a4146099), (352,0xf905c02b41520a304c82000c202d), (353,0x7c82e015a0a9051826410002d), (354,0x97036819806402e01520a304c820009002d), (355,0xf906482e01520a304c820005a018), (356,0x1b0bd6388b44460f907403341920a905182640b2019), (357,0x25907c83241700a9051826410002d), (358,0x3f00f907882e01520a304c81840b2019), (359,0x7c83241700a9051826410002d), (360,0x6d9f58e1f808003e41e40e805c0164092019), (361,0x8003e41700a9051826410002d), (362,0x3e41700a9051826410002d), (363,0x3e41700a90518264100018), (364,0x3e41700a90518264100060), (365,0x6d9f58e1f808003e41e40e806c02e00ac054), (366,0xd8586b02020fd076030014608003780e0058020), (367,0x1f20b8054828c132080), (368,0x1f808083fc1f20e805c02a4146080), (369,0x10107e83e41d00b8054828c100028), (370,0x8083f41f20e805c02a4146080), (371,0x4041f20e805c02a4146080), (372,0x2020f905c02a4146080), (373,0x6c2f537a1208003e41d20d806a82a414608003f0180092008), (374,0x6c2f53610007c83a41800a90518200032008), (375,0x4001f20e805c02c01520a30300164092019), (376,0x6a01f20b8054828c100060), (377,0x3e41aa0b8054828c100060), (378,0x1f20b8054828c100060), (379,0xf905c02a4146080), (380,0x1d00b8054828c100061), (381,0xd8589201800a30400180082038), (382,0xd8589204501e00d603401800b0056828c12a080030010407a02d), (383,0x1b60d702e014609903f810407e036), (384,0x3a01700a90518200082018), (385,0xe806c03541700a905182640fc060024010407e03d), (386,0x1d00b8054828c100041), (387,0xd403a01700a90518180090040), (388,0x1d00b8054828c100019), (389,0xd483a01ae0d005c02a4146080), (390,0x6a41d00d005c02a4146080), (391,0x3617a9b0708344146079), (392,0xe805c02a4146080), (393,0x2e01520a30400180080018), (394,0xd8583c01520a304001a009e029), (395,0x6c2c1e00a304001a009a029)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 344 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1fb07d21f107ac1ea079c1e347791ddc7641d5c74f1d147401cfc7371ccc7311cb47141c346f91ab86a31a8057b15ac56714a852313e84ee13b44bd12984a0126849912604971228488121c48611b0468111c4440fa43df0f403cb0f243c00dfc36f0c3c2ab090824007d41c906180f0 else (if page<2 then 0x35d4d6d3578d4e3530d4934ecd333468d19343ccee337ccdb3354cd132d0ca33274c803114c4030d0c272f54bcc2e80b812e00b7f2df8b762d64b512ce4ad22b00a6228f4a3c28d0a2028489a526849a0254c9522524947248091d243887b21c085e210c81a201480420087fd1fc07ed else 0x491d24348f923c48ed20c48111c746c11a74695198462118045f517b45d117345310f04195064418d02d40a501d406901840550113ff8ffd3fb8fd73ed0f7b3d0cf353c80f193c40eee3ba8ea43a08e813998e643838e023800dff37f8dfc37e4df837dcdf43740dc736a0d843608d77)) else (if page<4 then 0x56ed5b256b15aa561157055855605555552551953354c952d54514f953594c852a14a6529549b526948951d546b5199422505940d50154014ffd3e64f8d37e4df537c4de93794de13764dd536d4d953624d853604cc13254c1d2e64b152c24a9d2974a512934a2527f4965258494d248 else (if page<5 then 0x63b58e0636d8cd62a589f624188a621d87a61d986a6185850613d83760d97ef5fb57ec5fa57e85f997d75f557d25f417cf5f217c75f197c45ed17ac5e7979d5e717675d9173b5cd97295c9171c5c6d71a5c657185c5d70b5c297095bf16e05b1d6955a2167557f95fa57e55f757d95f4 else 0x6931a4b6929a496905a3f68f9a3c68e5a3368b99e367799c966a19a0666997a6579954650d91c646d907))) else 0; (w >>> (14*(i%64))) &&& 16383
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6140 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6140 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6140 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6140 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 47, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6140 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 303) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6140 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (i)-0) := by
  by_cases hh128 : i<128
  · by_cases hh64 : i<64
    · have h := origin0Pg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · have h := origin0Pg64 ⟨i-64,by omega⟩
      rw [show 64+(i-64)=i by omega] at h
      exact h
  · by_cases hh192 : i<192
    · have h := origin0Pg128 ⟨i-128,by omega⟩
      rw [show 128+(i-128)=i by omega] at h
      exact h
    · by_cases hh256 : i<256
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6140) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg303 : ∀ k : Fin 27, 6176 ≤ seedRef (303+k.val) ∧ seedRef (303+k.val) < 6576 ∧ seedMask (303+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (303+k.val)-6176) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 303 ≤ i) (hi : i < 330) : 6176 ≤ seedRef (i) ∧ seedRef (i) < 6576 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6176) := by
  have h := origin2Pg303 ⟨i-303,by omega⟩
  rw [show 303+(i-303)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6176 ≤ i) (hi : i < 6576) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-6176) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 6176+(i-6176)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-6176) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg330 : ∀ k : Fin 3, 6576 ≤ seedRef (330+k.val) ∧ seedRef (330+k.val) < 6658 ∧ seedMask (330+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (330+k.val)-6576) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 330 ≤ i) (hi : i < 333) : 6576 ≤ seedRef (i) ∧ seedRef (i) < 6658 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-6576) := by
  have h := origin3Pg330 ⟨i-330,by omega⟩
  rw [show 330+(i-330)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6576 ≤ i) (hi : i < 6658) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3) (i-6576) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 6576+(i-6576)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt3 (i-6576) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg333 : ∀ k : Fin 11, 6658 ≤ seedRef (333+k.val) ∧ seedRef (333+k.val) < 6733 ∧ seedMask (333+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (333+k.val)-6658) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 333 ≤ i) (hi : i < 344) : 6658 ≤ seedRef (i) ∧ seedRef (i) < 6733 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-6658) := by
  have h := origin4Pg333 ⟨i-333,by omega⟩
  rw [show 333+(i-333)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6658 ≤ i) (hi : i < 6733) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh4) (i-6658) := by
  simpa only [show 6658+(i-6658)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt4 (i-6658) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6733, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State4) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs330 : i < 330
  · by_cases hs303 : i < 303
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
  · by_cases hs333 : i < 333
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin4Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 52 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh5) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 52, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh5]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State5]
  by_cases h : i<6733
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6733 < 52 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6733) hj
    change Sat f (wantedMask (i-6733))
    rw [q]
    exact outGood f good _ hj
