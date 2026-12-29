import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x1b94d37036807402200e002800c004, 0xdca69b800c004, 0x13401a005, 0x35e9a9b06a033008a005, 0xaa01e40ca05c02c01540a4005, 0x6b202980cc03601840b6005, 0x2b806402e007, 0x11c02e007, 0x2b813c08e007, 0x33815c08e007, 0x8c02600ae0380100064028008, 0x8c02600b0038010006402c008, 0x11804c01e40aa0350148080032008, 0x14609803c81a00b605002480e0040008, 0x9402a00f206801a80b4052008, 0x198e0248048014009, 0x1a009, 0x16c052009, 0xa2009, 0xb600b, 0xa603300b8050026812808800c, 0xa603300d805c028013409400c, 0x1ac8d4d853019806c02e014009400c, 0x53019806502d814009a00c, 0x1e00d, 0x4200d, 0x13405a00d, 0x11a00d, 0xa703380bc050027812808c00e, 0xa703380dc05e028013c09400e, 0x11e00f, 0xb6013, 0x5500b805802a8148088014, 0x12a015, 0x5580bc05802b814808c016, 0x5580ec05e02b814808c016, 0x3b815c06e017, 0x12e017, 0x4c02180b6018, 0x1c906d03601ae0d505d02e01400990490228110018, 0xcc03601700a004c8250110018, 0xcc03601700a004c8258110018, 0x492018, 0x184042019, 0x33d19bb0d402c014c0a404401e4072019, 0x2ac07602d815c08c019, 0x2c00e0030816c092019, 0x3081640aa019, 0x3081640ae019, 0x3c81840b2019, 0x58010007903881840b6019, 0x920132019, 0xcdd021803c01c, 0x337998d04f027003c01c, 0x337998d060828403c01c, 0xcde663c03c01c, 0xb601d, 0xb601f, 0xb002000c205e02e01600a0020, 0xb003800c205e02e01600a0020, 0x5801c0079030816c0a0020, 0xb0038010006102f01700a0020, 0x62021, 0x184082021, 0xa2021, 0x142021, 0x146023, 0x2a00b6028, 0x19e8cdd86a01e20c90580298148028, 0x4b2028, 0x36cc0a303501a4092029, 0x6d981d40a303c81a80d2029, 0xd602f01600ad055029011802c, 0xd603b01600ad055029011802c, 0xd0a679c15802c, 0xd0a679c16202c, 0x4ba02c, 0xd6405301e20ed05681840b602d, 0xcc05181c40b602d, 0xd20684c4900e006082f4080034, 0x2d00b6034, 0xda03d01780b50590290128034, 0xd20684c16c036, 0x3b819c0ae037, 0x25c12401e40c0039, 0x172039, 0x34dda3f06002e808003a, 0xd3704a410c07e03e01c80d403a, 0xd37690417403a, 0xb603b, 0x1c008003fc1700ad05182800b6040, 0xd3703000b6040, 0x4001d80da06082f01740b8056828c118040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0x2c00e003881840b6041, 0x7083040c2041, 0x924182041, 0x960182041, 0x53019806c02e0134094044, 0x18a045, 0x5580ec05e02c015c0a4046, 0xd7a05581ac079033816c0b0046, 0x6b2353614e06701b80b6046, 0x18e047, 0x1840a2049, 0x3081640aa049, 0x3081640ae049, 0x3c81840b2049, 0xd646a6f4299e70a603f41e20ed02e014009a04a, 0xb604b, 0xd646a6c19804c, 0x14409e04d, 0x1840a204d, 0x1c40a204d, 0xd646a6c19c04e, 0x1840a204f, 0x1c40c2051, 0xa840da051, 0xb6053, 0xd7a6b1c1a8054, 0x3081640ae055, 0x3c81840b2055, 0xd7a6b741ac056, 0x3c81840b2057, 0x5801c008003081780b8058, 0x1b2059, 0xba05b, 0xbe05b, 0x1b930f004001b00d5068028c0c005b, 0x33760ea07303800c005b, 0x6b235361c80a705301d00d806b83541a00c904401940c205b, 0x9704b016007001e40c205b, 0x5801b20c904c82000c205b, 0xd4d835c1920c705181c40ce05b, 0xd605b, 0x1b930f803c41d00cf06683040e005b, 0x1b930f804001e20e806783340e005b, 0x37262580f804001ee0f107403400e005b, 0xe605b, 0xfa05b, 0xfe05b, 0x28c11205b, 0xcc6838414205b, 0x37261f808003e41d00d806b835417005b, 0x1b605b, 0x1b9308083c41c205b, 0x33cc05b, 0x353405b, 0x36ce05b, 0x372a05b, 0x6d981d40e607203800d4060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0x4081e40e2061, 0x37260fe07e02040f2061, 0x7002000e106082f8170061, 0x9241c2061, 0x9601c2061, 0x9741c2061, 0x36cc0ea05181a80cc064, 0x7882040e206d, 0x1da06d, 0x1de06f, 0x8003c41d80e806802e01600a90530290110070, 0x2000f107603401920b805802a4146070, 0x8c01e40f107703a81d00e106d02e8160070, 0xf804001e20ec0740340160070, 0x12c07c02000f1074034017a070, 0x7c02000f107703a01a0070, 0x542070, 0xa801e2071, 0x1ee077, 0x1b9307c01f80f8078, 0x372610107883040fc07c, 0xde06e4c1f807c, 0x6f041fc07e, 0x202081, 0x146087, 0x8a41a00b00500238118088, 0x8b41a00b00500238118088, 0x6a01d00b805802a4146088, 0x5400f106c03401920c405c02a4146088, 0xd403a01700b00548298148088, 0x7201d00d00648318188088, 0x7201d00d80680324188088, 0x22207403901a80d0066032418c088, 0x7201d00d8068032418c088, 0x8b41b40ba04f027012408a, 0x14608b, 0x27412a08d, 0x33415a08d, 0x27c12e08f, 0x146093, 0x6a8274132095, 0x5b827c132097, 0x6b827c132097, 0x492098, 0x3500f907882a4146099, 0x6082e4152099, 0x12e87002000fd07c830415a099, 0x6082e416e099, 0x7c8304172099, 0x9603800f9078830417c099, 0x3900f9078832418c099, 0x708364192099, 0x7c8364192099, 0x3b80fc06e835019809c, 0x6082f415a09d, 0x37417a09d, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x1660a3, 0x6b741760a3, 0xdeb6b741b40a3, 0x1ca0a3, 0x1ce0a3, 0x1d60a3, 0x1e60a3, 0x33180a3, 0x35ea0a3, 0x37240a3, 0x4b20a8, 0x7c83041720a9, 0x4ba0ac, 0x7e830417a0ad, 0x15007c02000f107703a01c20b0, 0x1820b1, 0xa801e20b1, 0x7e02000f907b03a01b00b8, 0x8841fc0fc07903a81b40ba, 0x88c1fc0fc07903a81b40ba, 0x8b01fc0fc07903a81b40ba, 0x3f41da0bd, 0x3fc1de0bf, 0x3fc1ee0bf, 0x6a83341920c5, 0x6c83541920c5, 0x1c407203501980c5, 0x1c407203641980c5, 0x6b833c1920c7, 0x6c835c1920c7, 0x3c41a20c9, 0x7083641aa0c9, 0x7083641ae0c9, 0x7c83841b20c9, 0x3c41a20cd, 0x7f83c41de0cf, 0x3c41c20d1, 0x3f41da0dd, 0x3fc1de0df, 0x3f41ea0ed, 0x37ae119, 0x37ae14d, 0x37ae14f, 0x37ae155, 0x37ae157, 0x37ae161, 0x45a199, 0x4441a9, 0x4521a9, 0x4581a9, 0x4621a9, 0x4421ad, 0x4581ad, 0x4621ad, 0x4421b5, 0x4461c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x45a1c5, 0x4401c9, 0x4441c9, 0x4521c9, 0x45a1c9, 0x4601c9, 0x4421dd, 0x4461e1, 0x45a1e1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4501f9, 0x4581f9, 0x4601f9, 0x9704b0248, 0xa844b8248, 0x542259, 0x33d19bd, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3729a6f, 0x358da9b, 0x35b9ac7, 0x35e9ac9, 0xdc983e00f005b, 0x1b93d6407c02c014e07883a01c00cd03801840b6058, 0xdc9eb234281c90b005381e40f107503a019a0ba03801840b6058, 0x6e4f5e99bc08c03841b20c904301840b6058, 0x69b81e20e8066832414607903801840b6058, 0x2000f107603a01b40c105e02e81700ad05182800e0040, 0x96049010007883b01d00e0051828013207002d8124080030, 0x4b00f107403801b20a3030816c0b0049, 0x25907883a01c00a3030816c0b0049]
def ts : List Step := [⟨0x7883a01c00a3030816c0b0049,68,0x52030008180b3021c043402d00b0006a02bc06800e200b8032805f80f7015a013804d0133009a03840260134024204d40720056007e010401f0026005402c401d802e00fa023001c0080007201fc0468127024a024c05900dc01bc023809600dd01fc040806b809102480498094005801ac04ac095009400b204a404b0069⟩, ⟨0x9641820b905181840b6049,32,0x560034013012d018e038002a80b201bc003c009801f006e0490093012800b00358095812a012801640948096007200e003480df008c01140438095⟩, ⟨0xf107403841820a303801840b6049,42,0x7400ea01d6017402f00a60218041c08200b7014804dc06f806001f2027804880d201a6036806d808e01c800d801c803801b80490093012800b00358095812a012801640948096015c023406f008c⟩, ⟨0x7883a01820a303801840b6049,45,0x350188030801480280206047c04800ca00f601e0056806b00d401b003f0026026c00b809c00b201ba023808100d7012200d801c803801b80490093012800b00358095812a012801640948096015c023406f008c⟩, ⟨0x45a0f907883a01920c105c028c13e099030816c0b2018,55,0x1c400b806f014003b402980780036008c03c8052016801ec06180c0018800940340029017203300818114010001dc0438095024a024c06d008e0258037407f010101ae02440720036007200e006e0124024c04a002c00d6025604a804a00590252025807980ce⟩, ⟨0x11604001f20f107403601a00b805182640e005b,8,0x114037c07300c6023e047008300de⟩, ⟨0x22d07c83c41d00c906082e0146099030816c0b2018,46,0xe007400e603c403d801e00f202d003c00be018402f009d008000dc02f4060812c01ba03fc06b809101c803cc03400cc022800a00818036007200e006e0124024c04a002c00d6025604a804a005902520258067008e⟩, ⟨0x11683e41e20e806483041700a304c81840b6018,44,0x6a0310061007b00f00088010013c004a00840148028010001fc03b80dd0200040406b8091006c00e401c00dc02480498094005801ac04ac095009400b204a404b010300d0033003200b90228023807980ce⟩, ⟨0x8003e41e20e806482e0146099030816c0b0019,36,0x15800b4073007b023c03c4034011b019804b808a007300de04ec03a007100ea00ec040007f01bc04b006e80ff0202040806b8091025604a804a00f3019c00ac04e8033⟩, ⟨0x3e41e20e806483041700a304c81840b6019,53,0xa8010c037c050005d018c020c066010f023604140898120023c024003c007b005e00c009f00610066021c04a80da011c04b006e80fe01fe035c0488036007200e006e0124024c04a002c00d6025604a804a005902520258057008d01bc023007980ce⟩, ⟨0x1f20f107403241820b805182640c205b,30,0x7480c801d80384065812201be02ac07300c60276047c0870106027a00a809f80ce0122036806d80d6025604a804a00ae011a037804600f3⟩, ⟨0xf107403601920b8051828013207903881840b6018,30,0x5c80ed004e01e003d807a00f8013803e804c013c048809180ab0134020003f80bd0182037404700d60204035c048812b02540250079802a⟩, ⟨0x12c09201e20e806803041700a303c81c00c205b,49,0xe008e004402780430264029002680e10098018804f0121012a049404980d201a6036804700570164022c043812c01ba03f806b809101c800d801c803801b80490093012800b00358095812a012801640948096015c023406f008c⟩, ⟨0x3c41d00d806483041700a304c81840b6018,56,0xc601bc0440067014601a005480bb023404500320104020c028805b00b7014a037c0a100aa028201fc03700d201a6023809600dd01fc03fc06b809101c800d801c803801b80490093012800b00358095812a012801640948096015c023404600f3025a050006f002a⟩, ⟨0x1e20e806483041700a304c81840b6018,45,0x19002c00f00510071014a01bc06f813102840268042813000fc050c015007f00dc02c809600dd01fa03f808100d701220490093012800b00358095812a01280164094809601c802b8046808c01e604b40a000de⟩, ⟨0xf107403241820b805182640c205b,23,0x1bc098807100ea00f004e802b006600c40a2012d028004a404b00de0258037408100d7012204ac0950094⟩, ⟨0x1e20e806483041700a303c81c00c205b,52,0x1d6038c04e011a0218026c01d003c020801b403880b7014a01bc06f8131028402a8040007f00dc024c06900d3011c04b006e80fe0204035c048812800b00358095812a01280164094809601c802b804680de011803cc062802b006200980a280b2⟩, ⟨0xf107403241820b805181e40c205b,12,0x6402680a3010201ae0244095812a012800980a280b2⟩, ⟨0x12404001f20f107403241700a303881840b6019,31,0x44c05c811e01da024003c007b005e00c003f004e0076013004f0122024601d4055808000fe037406f008e0204035c048812b02540250079802b⟩, ⟨0x8003e41d00d006683241700a3030816c0b2019,16,0x22602e408f00ed012001e003d802f006001f8095812a0128037406f008e⟩, ⟨0x12407c42000e806082e014605b,33,0xe701c4016802e80e100c4048406f80b5020e043c08e81190122036806d808e01c800d801c803801b80490093012800b00358095812a012801640948096⟩, ⟨0x1f008003e41e20e806683241700a303801840b6019,34,0x3400bb00ce04c0044812e025e052405900da01b60378047012c01ba03f407f810201ae024409201260250016006b012b0254025002c8129012c028c05480f3⟩, ⟨0x7883a01920c105c028c0c205b,48,0x3a01cc07c00b0003002bc00a806d00e201bc0a580a3014402a4053814a029002b40a38026018a0514040007f00dc024c059012c01ba03f807f80d7012204a002c00d6025604a804a00590252025807200ae011a037804600f3⟩, ⟨0x3e00f107403401980c105181c00b6050,37,0x1d00e603e00580018015e0054051806d014402a4053808000fe01b804980fe01fe035c048812800b00358095812a00b204a404b00e4015c023406f008c00de025009600dd⟩, ⟨0x2220e403a01c80d0066032418c088,4,0x1dc02e805d80b8⟩, ⟨0xd0a679c3580ec055029009a00d,5,0x490096012800d001b⟩, ⟨0xf003c41b00d5068028c0c005b,9,0x920102025c043809501b0036406d00de⟩, ⟨0x4041e20a3030816c0a0020,12,0x7a0248058808000fe037808100d7012204ac0950094⟩, ⟨0x7883a01a00cc05181840b6044,39,0x27801e8123014202ac0538151023a0428025814f0034006400a00710100024c06900d4020404a002c00d600b204a404b00a200c601b803f806f0258037407f00d7012204ac0950094⟩, ⟨0x11683c41a00cc062828c0c005b,6,0xa800ef01e0044008c00d8⟩, ⟨0x3c41d00d0066031414605b,41,0xe5014e01d80390014029e047008481530124025c0a900a200c6019003f806e010e024c04a80d801a4035006c80da01bc03f806b80910250016006b012b02540164094809600de025009600dd⟩, ⟨0x3841b20d6064828c0b6046,32,0x80004050000600cc01e0013012d01e8033407b007f010e025409480960164036806f0100004401ec06e808000fc01dc08080d7012204ac0950094⟩, ⟨0xf107403641ac0c9051816c09a046,41,0x14c01920158013003f005600ec038808202aa014801200650044020003f8077024e049404980d901b400d005900390070040408100d70122016006b00590252025803f007b01ba04ac0950094⟩, ⟨0xe403c41d00c9062028c0b604d,7,0x1a00ab00f2017002e404700f3⟩, ⟨0x7883a01b20cc064828c0c205b,43,0x5340508056002c00fc00c807d007604c0038808000fe01b80938125012602c806f00fd01fc040806b809102480498094005801ac04ac09500590252025808d011202ae0550079806f012804b006e807e⟩, ⟨0x6a033014605b02b814008e00c,26,0x480000140000c00b80140070004c03f805900dc021c04a8129012c010806d00fe01ae0244095812a00de025009600dd⟩, ⟨0xa304c01e40c005b02c013408e00d,24,0x16001c02a00000098000800d0019002000e000980590252025802100fd01ae0244095812a0128031401300b2⟩, ⟨0xf107403641980c9051816c0ae047,73,0x510042014007e00ea00140030074802c014e011007c00e500e602a4055007000e40100009015901a4034c06a80db011c00d001c803801fa035c04881260250016006b012b00b204a404b0114021604440838115023404480ab815401e6024801300b200f003d0095015a025a03d806f00cd012e036004380d901b402540ac007e00de025009600dd⟩, ⟨0x3c41d00d9066032414605b,15,0x56c0aa807b01ea025c0ac0087012a04ac095009401b0036406d00dd⟩, ⟨0x22c0f804001e40f107503a01be0dd06d0340174070,7,0x3e807480a701f6039405480aa⟩, ⟨0x1e20e807083301920a3030016c0ae047,52,0x19e03440368048029e006c0ac804b009401c8027015d013202600a8007f00dc024c06900d401b4036c07f00d7012204a002c00d6025604a802c8129012c045008401160222045c08d011202ae0550079806f012804b006e815c011e037004900de⟩, ⟨0xf107403841980c9051816c0ae047,48,0xe6002007c000001ce001403680a2014e038c07280ab0244027404f807102bc024801c001300fe01b8049804201b4036c06f00fe01ae0244094005801ac04ac095005902520258088811a0224055c0aa00f300de025009600dd⟩, ⟨0xf107403301920a3038016c0ae047,52,0xe6002007c000001ce001403680a2014e02a40a8803f00b603940a680aa002601fc03700930084036c07f00d7012204a002c00d6025604a802c8129012c044408d011202ae055007980710104057c01a00b2007200e006c80da00de025009600dd⟩, ⟨0x7883a01980c9051816c0ae047,37,0xca018a02b40a6012101080158026012300be013805581600104057c0460059011a04a404b0127024a024c06c80da01bc035801a00b2007200e008100d7012204ac0950094⟩, ⟨0x7883a01980c905181c40c205b,29,0x14c0194015806280ad00be0484042009e0098048c02700ab011801640468129012c049c092809301bc035808100d7012204ac0950094⟩, ⟨0x3c41d00cc064828c0c205b,47,0x7403980f80030039c00a806d0144028c05380a902a200fc02d80e5029a02a80b10071010001fc037009301b4036c07f00ff01ae0244094005801ac04ac095005902520258088811a0224055c0aa00f300de025009600dd⟩]
def os : List (Nat × Nat) := [(310,0x7883a01c00a3030816c0b0049), (311,0x9641820b905181840b6049), (312,0xf107403841820a303801840b6049), (313,0x7883a01820a303801840b6049), (314,0x45a0f907883a01920c105c028c13e099030816c0b2018), (315,0x11604001f20f107403601a00b805182640e005b), (316,0x22d07c83c41d00c906082e0146099030816c0b2018), (317,0x11683e41e20e806483041700a304c81840b6018), (318,0x8003e41e20e806482e0146099030816c0b0019), (319,0x3e41e20e806483041700a304c81840b6019), (320,0x1f20f107403241820b805182640c205b), (321,0xf107403601920b8051828013207903881840b6018), (322,0x12c09201e20e806803041700a303c81c00c205b), (323,0x3c41d00d806483041700a304c81840b6018), (324,0x1e20e806483041700a304c81840b6018), (325,0xf107403241820b805182640c205b), (326,0x1e20e806483041700a303c81c00c205b), (327,0xf107403241820b805181e40c205b), (328,0x12404001f20f107403241700a303881840b6019), (329,0x8003e41d00d006683241700a3030816c0b2019), (330,0x12407c42000e806082e014605b), (331,0x1f008003e41e20e806683241700a303801840b6019), (332,0x7883a01920c105c028c0c205b), (333,0x3e00f107403401980c105181c00b6050), (334,0x2220e403a01c80d0066032418c088), (335,0xd0a679c3580ec055029009a00d), (336,0xf003c41b00d5068028c0c005b), (337,0x4041e20a3030816c0a0020), (338,0x7883a01a00cc05181840b6044), (339,0x11683c41a00cc062828c0c005b), (340,0x3c41d00d0066031414605b), (341,0x3841b20d6064828c0b6046), (342,0xf107403641ac0c9051816c09a046), (343,0xe403c41d00c9062028c0b604d), (344,0x7883a01b20cc064828c0c205b), (345,0x6a033014605b02b814008e00c), (346,0xa304c01e40c005b02c013408e00d), (347,0xf107403641980c9051816c0ae047), (348,0x3c41d00d9066032414605b), (349,0x22c0f804001e40f107503a01be0dd06d0340174070), (350,0x1e20e807083301920a3030016c0ae047), (351,0xf107403841980c9051816c0ae047), (352,0xf107403301920a3038016c0ae047), (353,0x7883a01980c9051816c0ae047), (354,0x7883a01980c905181c40c205b), (355,0x3c41d00cc064828c0c205b)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 310 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x2a99520a7653929a94d09f44cc24f927093449724891f48f047423911a88c845b21c10a882640c2000f8877e3b41cb8e5470e34f19b0c985e22ec1688b1c57c2b815a8ad05622a913d094848a23611a88504061f90f907a037c1bc0cd065427813a092821c02e009 else 0x60cafb97b0bce5e52edd766bb05d0ae2d6fcb485a12ba55d0ae55702a2d4f6a66531a9854b6a43512a889440a1c4faa7a93d29d14e1a6b935a99f4c726352208fb47ba35119a8c4449221907e82c4139dd4ee673c39d1cd8e5672a3761b58d2868933296e8ad855e) else (if page<3 then 0x796bc69e0aefd76b3b49da2ed075e3aedd74ea57523a09c34e14706b825beadf46eab701b70daa6cdb655b1cd836bdb5cdadcce366f33759b8cd1664b301956ca9642b1858bec5a62cb14d8a4c4c623b10d880c3f61e30e186ec36619b0c584ec26612b08d842c1a else (if page<4 then 0x9e84f266ab32e97b4bce5572a5948c9e24ed273938c94a49d23891bc8ca45d1ea8f4c77e3871c18e046ba2d916a8b3c51227711988342c215d0ab854c2a214d0a5852428a14109e84ec27209b04781e40a6051025810c07e037014808402dffcfce7e6be59ed4f4b else 0x2e15709b845c1ae0b703b815c06df3551aa8553aa97541aa054fea7d53ca8cd442a1f508a83d41a9ed4f5a7a53ce9e54dda6dd33a9454a1a50527e93d495a48523e91d48da37d1868c145da2ad1528a7452a214ff67c93dd))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5474 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5474 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5474 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5474 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 45, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5474 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 301) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5474 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5474) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg301 : ∀ k : Fin 9, 5841 ≤ seedRef (301+k.val) ∧ seedRef (301+k.val) < 5899 ∧ seedMask (301+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (301+k.val)-5841) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 301 ≤ i) (hi : i < 310) : 5841 ≤ seedRef (i) ∧ seedRef (i) < 5899 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-5841) := by
  have h := origin8Pg301 ⟨i-301,by omega⟩
  rw [show 301+(i-301)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5841 ≤ i) (hi : i < 5899) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (i-5841) := by
  simpa only [show 5841+(i-5841)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt8 (i-5841) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5899, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State8) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs301 : i < 301
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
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
theorem osLen : os.length = 46 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 46, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State9]
  by_cases h : i<5899
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5899 < 46 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5899) hj
    change Sat f (wantedMask (i-5899))
    rw [q]
    exact outGood f good _ hj
