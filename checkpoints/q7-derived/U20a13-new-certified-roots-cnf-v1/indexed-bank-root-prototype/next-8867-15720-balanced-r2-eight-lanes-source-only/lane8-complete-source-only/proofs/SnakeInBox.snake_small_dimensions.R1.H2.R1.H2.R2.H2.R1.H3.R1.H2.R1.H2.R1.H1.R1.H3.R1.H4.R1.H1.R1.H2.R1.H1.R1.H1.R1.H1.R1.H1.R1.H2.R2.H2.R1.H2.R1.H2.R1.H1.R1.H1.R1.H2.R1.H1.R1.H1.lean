import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x10e004, 0x6520114004, 0xe005, 0x34012005, 0xc8044012005, 0x1d60c804c0044012005, 0x54012005, 0x148064012005, 0x114012005, 0x4401a005, 0x13401a005, 0x4400e2050020804401c005, 0x22004f024807c022005, 0x4400a00300148080022005, 0x4400a00410148080022005, 0x26005, 0x26409a01d007803801a80a4028005, 0x6402a005, 0xd402a005, 0x15402a005, 0x6f5c0b804501e0080034005, 0xcdc0aa84e0141054026007e03801800a4040005, 0x37ae04d02480d4052005, 0x26812408a005, 0x3591a6d066032008a005, 0x208028013804001e0088030010006, 0x32ec0900090040014006, 0x4400a00200088038018008, 0x4400a00300100044018008, 0x46007002000c8058028008, 0xcdc04601300380100058028008, 0x5200d00610248118088008, 0x19760248044014009, 0x32ec0920480124024009, 0x35380eb0640248120009, 0x41206a01d00b805800a, 0x43206a01d00b805800a, 0x14a02d013809600a, 0x1d600b, 0x4400a0030010004401c00c, 0x6f5c0b803c010006802800c, 0xdeb81f40b6035010007c02800c, 0xdeb81840b603c010007c02800c, 0x6f5c0c205b01d808002800c, 0x35381100758320180090043814006000c, 0xa603300b8050026812808800c, 0xa603300d805c028013408800c, 0xd4e853019806c02e014008800c, 0x13402200d, 0x11a00d, 0x353a22107583701a000d, 0x27807c02200f, 0x2f807c03600f, 0x4f807c03600f, 0xc405e00f, 0x93c0be00f, 0x11e00f, 0xcbb0240114010, 0xca483ac120010, 0x1880b4052011, 0x2080c4052011, 0x2080c405a011, 0x3880c405a011, 0x2080c405e011, 0x388104062011, 0x42007202d01580a8012, 0x43007202d01580a8012, 0xcbb6524124012, 0xb6013, 0x1640aa015, 0x12e017, 0x19b806c034017c0a0048821c03c018, 0x19ba04f026003c018, 0x33d0091044821c050018, 0x33d00f905c82d4050018, 0x19e605c82d4050018, 0xca483ac130018, 0xcdd65dc130018, 0x66e0130018, 0x2080e406a019, 0x308164092019, 0x3081640aa019, 0x3081640ae019, 0x3645ac703081680b2019, 0x6ea83900f107583401920c604401840b2019, 0x132019, 0xcdc09c01bc0d8050026411c08804380ec03c01b, 0x4f817c03e01b, 0x16c09601b, 0x17c0b601b, 0x13601b, 0x19b80cf037814009a04c823810e01e, 0xcf037814009f04d025811c01e, 0xcf03fc14009f04d025811c01e, 0xcf037817c0a004f826812c01e, 0xcdd65dc13c01e, 0x66e013c01e, 0x49e01e, 0x1ac90b003800f206102c814004001f, 0x4f817c07e01f, 0xb003800fe06102e014008201f, 0x30817c09e01f, 0x30817c0b601f, 0xa0030010004101e00e005e020, 0xa0030010004101e00e0060020, 0xa0030010004101f00f0060020, 0xa0030010004101f00f0070020, 0x1d60b1048810407c020, 0xb0038010006102d814009e020, 0xb0038010006102f01700a0020, 0xfc07203881a808003e41c80d806482e016a0b0054822010e028, 0x1a807c83c416a0a90530244110028, 0xd403a01700a90530290110028, 0xca483ac150028, 0xcf466e4150028, 0x6798150028, 0x4b2028, 0x2080e406a029, 0x19e707580e805c02c, 0x1a1405702b005c02c, 0xf406202d, 0xaa807a02d, 0x162031, 0x3001740b405702b0080034, 0x22107a03ac1780b805b02d4128034, 0x4ca034, 0x2080e406e035, 0x3c8104072035, 0x1f407a035, 0x7a82d414a035, 0x99016a035, 0x34dc0ba05b02b8158036, 0xcf383ac16c036, 0x2080fc076037, 0x172039, 0x1a4106002e808003a, 0x15509c008203d, 0x7e82040fa03d, 0x17e03f, 0x34dc0c005d02b8158040, 0x19e70758300158040, 0x67982200a8048021c0a0041, 0x4081c40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0xd9184001f20eb06c03241780b805a82040c2041, 0x1b230fe04001d60bc05a82040c2041, 0x1640aa045, 0x18e047, 0xd4e69b4190048, 0x69bc190048, 0x3081640aa049, 0x3081640ae049, 0x1ac903081680b2049, 0x3c81840b2049, 0x1b2307581c40d2049, 0x17c0b604b, 0x6a742000eb06802440f804c, 0x1d60d006783341900a0049024410e04c, 0xeb06e034019a0a0048823811004c, 0x6a744420eb06a034019004c, 0xd646a6c19804c, 0x6a7419804c, 0x3e81c40da04d, 0xd646a6c19c04e, 0x6a7419c04e, 0x1ac704981680ac054, 0x194907581680ac054, 0xd6481680ac054, 0x1840ba055, 0x17c0b2057, 0x1ac903c81840b4059, 0x6b241d60c804c01840b4059, 0x4081840ba059, 0x4081e40c2059, 0x1b2059, 0x1840ba05b, 0x3f81840be05b, 0x375627013201840be05b, 0x1b605b, 0x1f40c205d, 0x1ba05d, 0x1ac810e83ac1ac09e04802180c205f, 0xd646a6f370091047821c0c205f, 0x1be05f, 0x4081f40e2061, 0x4081fc0fa061, 0x1d606b, 0x7e82040fa06d, 0x36fdac907482a40f0070, 0xdbf6c8c1e0070, 0x1d6073, 0x7e82040fa075, 0x1b2307a82d40f8078, 0x1b2307e83d416a078, 0xd9183e01d6078, 0x1f2079, 0x364610007c83ac1d00d805e02e016a07c, 0x6eac1f807c, 0x55a07c, 0x6eac3fc100075837817c07e, 0x6eac1fc07e, 0x202081, 0x9c01d60de06c02e01520a004c8248110086, 0x10e8248114086, 0x1148248114086, 0x1188248114086, 0x6520114086, 0x3ac1bc0cf063024811c086, 0x31c0ce057024011e086, 0x38c0e606b032018e086, 0x3ac1bc0d806783241700a004c8238110087, 0x9601d00d805c02c01520a004c823c110087, 0x4c8244112087, 0x648244112087, 0x25c112087, 0x548264112087, 0x648264112087, 0x6482a4112087, 0x4f824411e087, 0x67827c11e087, 0x3601a009f04d8264122087, 0x126087, 0x2000f907a03a01b00b80500264128087, 0x4f826412e087, 0x270132026412e087, 0x29c12e087, 0x2000fd07c83a01b00b805a8280132087, 0x6601f20d805a8280132087, 0x2000f907883ac1b00d006482e0132087, 0x31c14e087, 0x6b832418e087, 0x39c0eb06f034019e087, 0x6401600a00488238118088, 0x6401a00a00488238118088, 0xb8058028013609904b024411c088, 0x6601b00b80500264128088, 0x6601b00b8050026412c088, 0x9903300d805a826412c088, 0x3300d805c026412c088, 0x6601b00b50548280132088, 0x19907403901b00d4066032418c088, 0x6482a4132089, 0xfc83601700a004c825012208a, 0xcbb652412408a, 0x1d608b, 0x33412208d, 0xe707281dc0de06d033c18c08e, 0x7381dc0de068033c19408e, 0x67827c12208f, 0x93c17e08f, 0x6c01800b105702b0150090, 0x7f42000f10758340180090, 0x788344162091, 0x68833c19a091, 0x78834419a091, 0x78834419e091, 0x12a093, 0x12e093, 0x136093, 0x1ae093, 0x3592093, 0x6601b00b8050026412c094, 0x2d4132095, 0x12706781bc0be050027c134096, 0x35c18e097, 0x6601b00b705a828013e099, 0x7c82e4152099, 0x7c82e416a099, 0x27012703e4172099, 0xff06f82000ff075837818009e, 0x49e09e, 0x7f82fc16e09f, 0x7c82e416a0a9, 0x46010007e03c41dc0e807203301600ac, 0x1d60ad, 0x1d60af, 0x3e010007883ac1920b0, 0x7c01e20ee07603a01a00b0, 0x4ca0b4, 0x3f417a0b5, 0x7c83d41aa0b5, 0x7e83e41ea0b5, 0x7f83e41ee0b7, 0x7e02000f907b03d01b00b8, 0x1d60bb, 0xab03f80fd07a03ac1b80bc, 0xfe04001fa0fa07a03b01b80bc, 0x1560aa81fa0bd, 0x4e20c0, 0x3ac1c00c1, 0x78834419a0c9, 0x78834419e0c9, 0x7c83c41d20c9, 0x1d60cb, 0x78834419e0cd, 0x3741aa0cd, 0x3f41ba0cd, 0x1b22d6383681ac0d4, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x36fe0eb, 0x8083fc1f20f1, 0x8083f41f20f5, 0x8083fc1fa0f9, 0x5560fa, 0x55a0fc, 0x37ae111, 0x37ae119, 0x37ae135, 0x37ae141, 0x37ae149, 0x42214b, 0x37ae14d, 0x37ae161, 0x43a18f, 0x448191, 0x452191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x462199, 0x43a19f, 0x44819f, 0x44a1a9, 0x4521a9, 0x4521b1, 0x43a1bf, 0x4421c5, 0x4601c7, 0x44a1c9, 0x4421cb, 0x43a1cf, 0x4401f1, 0x4481f1, 0x4521f1, 0x44a1f9, 0x4381fd, 0x4421fd, 0x4481fd, 0x4501fd, 0x4601fd, 0x43a1ff, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x33d19bb, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3645ac9, 0x37adbab, 0xdd503ac1c00a003081640a0020, 0xd9103ac1c00a003081640a0020, 0x6eac55427013202040b603d, 0x33700de06c0340140099048822010e01e, 0x337027007c83ac1bc0d80500264122088043810404001e, 0x1babd9183e41d60d8068032416a0a004c821c102061, 0x375627008003e41d60d8050026410e07c, 0x1b23ca483ac180040, 0xeb070032414009103081640a0020, 0x1f00eb070032414008003081640a0020, 0x1bd7cdc03ac1c009804802000c205c02c8140040005, 0x1d60e0064828013008003081640a0020, 0x1babd9183e41d60c9060028013209004381840be05c02c8140080020, 0x6eaf64626507c83ac1c00d8064828013209004382000c205c02b0140082020]
def ts : List Step := [⟨0x3ac1c00c9050021c10006102e01640a0020,59,0x584098016002ca0068052800b01a602f807d0115019005580ae8147028803b409b008600f40324035006900ca0190031803700c2043c09c015e01c2057c0bb808802ec02a805c006d004c04cc09b812f024204880578139027805000b4816a02d605c80b980d902ea00080078000⟩, ⟨0x1d60e0064828010e08003081640a0020,22,0xa4015c01c8047808b81350240057c0b800c6018e02d005a8178026e04bc0908122015e05a80b98175⟩, ⟨0x1b23cdc05001f20eb06f03601920c005a8280132090043020004001e,36,0x248045809280be008001e8034808a01a2017802e0156029205040a38144020c040808180f400c0058008a012d025c04cc01d008802e2033c07a8137025e0484083810c⟩, ⟨0xd9189942800f907583781b00c90600280132090043020004001e,32,0x7801a0039007e01e40210076010a00be051c07a00cd020a059c0b2813002c205e80b10131007402200b880cf01ea04dc097812100fa041c0860117⟩, ⟨0x1bd7d9183e41d60d806483001700a004c825012609004302000c205f02e008003e014,36,0x24e045809280a1017c00c0020007a005001a402b806302ac02d80a38144014804180828104020404b4097013302c804c809e003a011005c406780f5026e04bc0908065⟩, ⟨0x1bd7d9189941f20eb0648300140099048021810006102f81700b2020,32,0xd001d401e007201e403b00b0014701e803340be0045014e01980bd810c020e045c03e8131015e04f001d008802e2033c07a8137025e048405c00aa⟩, ⟨0x1d60e0064828010006102e01640a0020,39,0x5f008080cb01e401c4043003c00d401a40228063014e018408780b202bc05f405500b800da02bc09e014002d205a80b98175007405c80440171019e05e407a816b026e04bc0908122⟩, ⟨0xeb070032414008003081640a0020,30,0x830102028c03300ad0158023c03080860107022e04800af80c6018e02d005a817e02f205d4062017301ea04dc0978121024402bc0b5016b⟩, ⟨0x6f5f64610007c83ac1920c004c024010e06102c8140080020,53,0x6e0222055c0a8814b029e045c0aa815402bc045403080da017c00a8039803e00f000ec03b8163010e00d803d002b0038006c0540009002200100288052007201380b0016702c20594046008b0226045008e80f5025604cc09b812f024202bc09c8000⟩, ⟨0x6eaf6460f907583601920c004802040c2041,23,0x45407d8156029a056c08880920122045c090015f017c0318063808e011e044c08a0133026e04bc09080ca⟩, ⟨0x6eaf64626507c83ac1b00c9060028013209004081840a0020,45,0xd00e003ec03d00e6022403c40a6814c023202040918148028e037c071816f01c80430083811700fa0450095812e027205a4000803902c00584046011301b2049405f00b902e003280678171030203d40908133⟩, ⟨0x1a9d0a604401e20d106481b00b8050010007c022005,8,0x360020019802f014a048c0920009⟩, ⟨0x7583801920a003081640a0020,53,0x7300200048085808600f603940b78183017802240600061027005780af8182017c02e40b8003903000580067800102c205940b8808c0116060406180ad015c03280bf81720226045008e80f5026604dc0978121024402bc09c813b027e05a40b5016b⟩, ⟨0x3ac1900c004c01840b2040,9,0x4e00a0058404b008c0116044c08a011d⟩, ⟨0xeb06783341900a0049024410e04c,2,0x7f009e⟩, ⟨0x353a0eb070028013009104382000c205c02c8140040014,22,0xc300a2001400a0052805900d802b00b38088030a061009b812f0242048806f000000da05000b4816a⟩, ⟨0x35380eb06402600c2059,7,0x1380b08050026002540b28132⟩, ⟨0x1d60e0050026010e08003081640a0020,35,0x14004b004d026000680b0800902e800a00c38012001e0008000002602c404c40440185026e04bc02c807d016401b4058014002d202b00b3818803080484091016a⟩, ⟨0xeb070028013008003081640a0020,14,0x980161012c058002800f40098033c082818902ce062007a8184⟩, ⟨0x75838014009104382000c205c02c8140080020,32,0x5a002800b80a201fc05b4052809c00cc01b004c816702c202580b2808c0116044c08a011d024402bc09f8184000003540c500b800da05000b4816a⟩, ⟨0xdebe9b73700e0064030014009104382000f206102e01640a004101e00d4040018,22,0x51000a01fc00a0052805900d8011c03100ab0114059c035009500fe0268057813c00da05000090000⟩, ⟨0x66e039c14c0758320122087030817c0b805a02c814009c049,23,0xb400500a10030009407f00f8027c029005b80410132025c0970126017e00980b20132001e000005c00aa⟩, ⟨0x19b813283ac1c00a0048821c10006102e01640a0020,51,0x4d80b800c6014600b800500a2017c03f8080009301d002a00528167012a06340a980c902880194033006401c805b8061818c022e01f40990133015e04fc0b5818400aa000006a818a017002a8036814002d205a8044018b026e04bc0908122⟩, ⟨0xcdc03ac1c00a0048821c10006102e01640a0020,45,0x13015000a00b38031012a03a40c6814302a6051c0a200ef010c01a8035806500ae036c0318061021e02c80af00e1031c04c8057813c027e061000000d5031402a8036814002d205a8044018b026e04bc0908122⟩, ⟨0x3ac1c00a0048821c10006102e01640a0020,30,0xc300a2001400a0009007d014a02c802c806c0132059c04b0165026005840c78088031601b409b812f024204880a0016902d4061006f0000⟩, ⟨0x1a6f06401840b4059,4,0x132059c04b0165⟩, ⟨0x6c8c1fa0eb06e036016a0a004c821c0f8078,10,0xac8145023c039006080c3024004dc09780c7⟩, ⟨0x6eaf646270075832014009904381840ba059,16,0x2ce0254055809a0324045c0af80c6018e02d005800b5026404dc09780af⟩, ⟨0x37560eb070032012409004001840b80590280100040005,39,0x8c03c8036005600a000c801c003600240090021007201f40b000b200b20198036016103220258046008b0226045008e80f50176009809b812f0242048809c8002001e01b40a00169⟩, ⟨0x1a9ccdc04401d60c8060028013209004381840be059028010404001b,32,0xac00d001c00240084006c01f803d012e00880160095017602fc0130132024202bc06f000f017002a8004803902c003d400000d8011a04c00c88059⟩, ⟨0x6dfb59211006c02e01520a004c823c10e0780280104040011,11,0x35005e807a0016009c01c000900e8003800000d8⟩, ⟨0x33702650758380140099048021c0c205f02c8140082020,52,0x17c04d0005810e019200d002b806400b6065806180ab02ce06540ae814e0292051007800d800960234098019100b20168014000e001200e40b000f5026602bc09c814002d201540c9818402d605a805c0088026e04bc0908122022e004803e8000⟩, ⟨0x4ca0eb070028010e08003081640a0020,64,0x3e026c04a00be01ee049c06e00e800be054c0a900a2003405100a2800300140024072002800280294061805900cc01b0059809a032202580b2813002c2065c009011700fa04b8013013302c404c4057813d0004003c05c006d028005a404401940320064c0c5016b000003780c2016a026e04bc0908122⟩, ⟨0xeb070028010e08003081640a0020,35,0x18014001b001200e40b001610260015c0c8803700c2043c059015e033002200ca019000da064c00000de01ea04dc0978121024404e40a0016902d405ac0c2018a⟩, ⟨0x66e01d60e0050024410006102f81640a0020,41,0x1460294041802e810d01f203240300061014802c4033006c014c030c04b809a012a059c08281010204040c07a016002cc05900990121024402bc0a0016902d405ac0c2018a019e066407a80aa⟩, ⟨0x1d60e0050024410006102f81640a0020,46,0x690109020c03400a38150020e043407c805f019a033808b8061014a010c06181050164019803600440134059c0c8809602ca04c00b0819a017004b00b1013102420488057814002d205a80b581840314033c0cc80f5⟩, ⟨0x32920eb06401840ba059,14,0x8280f402ce058004a8161013004c00538191015202c007a8132⟩, ⟨0x3757b23cdc65241d60c80600280132080030817c0b2020,45,0x7e010601a8088008a021005240a20106021a01f4064806000c202c80588066014e030c04b809a012a05940b381050202040808180f402c0044c08a011d01ea04c8057813c02d202200b88137025e048405c00aa⟩, ⟨0x75838014008003081640a0020,47,0x1d8042803d00ce01a8034007e0108042802f814701e8033408b807d020a02c80330167032205940980161033a00e80cd806d033802200b880cf0332062807a8137025e05880988121024402bc09e014002d205a80b58184⟩, ⟨0x19e60d404601f20f105a825c12208701c0080032014,8,0xde01cc003801d01ae03880230000⟩, ⟨0x6a742000f107582440f804c,3,0x3fc04e80a2⟩, ⟨0x19b80d406782300ff07c83c41d60c805a8280134098048821c0c205902080d404001e,11,0x36c02e8060033e04c004b004f00a001380090000⟩, ⟨0x3757b2307583201800a004c024410e08103081640a0020,58,0x7500ff01ec036c024802d0090005800b8050012c04c00b081a100b001680150028001406800a1814b0292056c0ad01580024024808b807d0240057c05600be019203180638167011c02400478088031006140998137025e05880988121027404fc0b480ca015a030c0570000⟩, ⟨0x66e033c0ff07883601700a004c824410e01e,8,0x1fa03ac06e805d01b6038003000d5⟩, ⟨0x1bd7d4ee6e04ca0ff07c83c41d60d8064028013209104381f40b6020,17,0x128014000c807f80a2001400a40d1814902880514072010c0024045c03e8000⟩, ⟨0x26408003fc1fa0f9075836016a0a004c8258122088,12,0x236047003e00f3028a046808c010c010403b808380f5⟩, ⟨0x1babd9183ac1900c0050024410e08103081640a0020,43,0x27c09480ff01440028014801200f6069406d8061021e04e00af00e102be06900b0819102ca0324046008b017c02e804780b901aa05c00d10113022804740998137025e048405781690194030c0570000⟩, ⟨0x37af9b80cf03fc1d60c8050026012006102e016c0a004101e00d4040005,19,0x174030005a007001180150028003600780048005009e00e4027016001ea04e409d0012⟩, ⟨0x1babd9183ac1900c0050026010e08103081640a0020,46,0x6280bd009401c80070039009a014004b013002c2069c0a481580124045c03e812002be02b006480c6018e059c0470090011e02200c4018501ea04cc09b812f02c404c409080af027205a406500ad018602b800001a6⟩, ⟨0x6f5f37026507f83e41b00a004c823810e07d02e016c04000c,14,0x2e814901c001680a200600050039001480800024045c03e8000⟩, ⟨0xdd5ec8c1d60c8060028010e08103081640a0020,61,0xfc023e046808c0127025201ec0178012014a0050015000c006a02f0030810f027005b00af015f035200e000d8009004000e40b00161032202580b280c90118022c05f00ba011e02e40b801a8034c00000898114023a03d40968026026604dc0978121015e04e409f8169019402b406180ae⟩, ⟨0x3ac1c00a003081640a0020,34,0x83010c0310059c082810102040518066015a02b0024808b812002be0318063808f02e2033c0d500c3015c03280cf018402d605a807a8137025e048409100af⟩, ⟨0x3755b2207883ac1a00c9050024411c0870308164098019,17,0x5401ce05440950142025003a804f80d60166014c0b300f6014205a00b20132⟩, ⟨0x19b81550300150098040010407e03801800a4040005,4,0x2a01a00440121⟩]
def os : List (Nat × Nat) := [(376,0x3ac1c00c9050021c10006102e01640a0020), (377,0x1d60e0064828010e08003081640a0020), (378,0x1b23cdc05001f20eb06f03601920c005a8280132090043020004001e), (379,0xd9189942800f907583781b00c90600280132090043020004001e), (380,0x1bd7d9183e41d60d806483001700a004c825012609004302000c205f02e008003e014), (381,0x1bd7d9189941f20eb0648300140099048021810006102f81700b2020), (382,0x1d60e0064828010006102e01640a0020), (383,0xeb070032414008003081640a0020), (384,0x6f5f64610007c83ac1920c004c024010e06102c8140080020), (385,0x6eaf6460f907583601920c004802040c2041), (386,0x6eaf64626507c83ac1b00c9060028013209004081840a0020), (387,0x1a9d0a604401e20d106481b00b8050010007c022005), (388,0x7583801920a003081640a0020), (389,0x3ac1900c004c01840b2040), (390,0xeb06783341900a0049024410e04c), (391,0x353a0eb070028013009104382000c205c02c8140040014), (392,0x35380eb06402600c2059), (393,0x1d60e0050026010e08003081640a0020), (394,0xeb070028013008003081640a0020), (395,0x75838014009104382000c205c02c8140080020), (396,0xdebe9b73700e0064030014009104382000f206102e01640a004101e00d4040018), (397,0x66e039c14c0758320122087030817c0b805a02c814009c049), (398,0x19b813283ac1c00a0048821c10006102e01640a0020), (399,0xcdc03ac1c00a0048821c10006102e01640a0020), (400,0x3ac1c00a0048821c10006102e01640a0020), (401,0x1a6f06401840b4059), (402,0x6c8c1fa0eb06e036016a0a004c821c0f8078), (403,0x6eaf646270075832014009904381840ba059), (404,0x37560eb070032012409004001840b80590280100040005), (405,0x1a9ccdc04401d60c8060028013209004381840be059028010404001b), (406,0x6dfb59211006c02e01520a004c823c10e0780280104040011), (407,0x33702650758380140099048021c0c205f02c8140082020), (408,0x4ca0eb070028010e08003081640a0020), (409,0xeb070028010e08003081640a0020), (410,0x66e01d60e0050024410006102f81640a0020), (411,0x1d60e0050024410006102f81640a0020), (412,0x32920eb06401840ba059), (413,0x3757b23cdc65241d60c80600280132080030817c0b2020), (414,0x75838014008003081640a0020), (415,0x19e60d404601f20f105a825c12208701c0080032014), (416,0x6a742000f107582440f804c), (417,0x19b80d406782300ff07c83c41d60c805a8280134098048821c0c205902080d404001e), (418,0x3757b2307583201800a004c024410e08103081640a0020), (419,0x66e033c0ff07883601700a004c824410e01e), (420,0x1bd7d4ee6e04ca0ff07c83c41d60d8064028013209104381f40b6020), (421,0x26408003fc1fa0f9075836016a0a004c8258122088), (422,0x1babd9183ac1900c0050024410e08103081640a0020), (423,0x37af9b80cf03fc1d60c8050026012006102e016c0a004101e00d4040005), (424,0x1babd9183ac1900c0050026010e08103081640a0020), (425,0x6f5f37026507f83e41b00a004c823810e07d02e016c04000c), (426,0xdd5ec8c1d60c8060028010e08103081640a0020), (427,0x3ac1c00a003081640a0020), (428,0x3755b2207883ac1a00c9050024411c0870308164098019), (429,0x19b81550300150098040010407e03801800a4040005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 376 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1ad8d686b23571aa0d086803241918c5461a30c17e8b705b62c715d8ae05622ae14d0a5052028e1420a004e626f135895845221a10707803b81c70df058c2c21490a1045c1e40eb06c03541a60d006582e016e0b30518280138089042020c10207d03e00a4050026 else (if page<2 then 0x3d21e58f287843b39d44da46c83589aa0cd06543299944ca063e31c9878ac454c29a14a8a3851728793c89d84e827293149724b725a92cc9584ab24f123091048723e11dc8ca46222f91748b645822690d086443120e907082840b20490187943921c58e2470e35f else 0x62230a9836c0d5feae3d702b2d590ac81630b0657dabc15deaec571ab5559aac95642ae1552a93548aa41498a4b512281d40ca024eca73d3929b04ce264931e98b4c4a5ed2f49634a2a3f91fa8fc47da3e11ec8e8473a2cd124889428a13d00c7f63fa9f7cfb07b5)) else (if page<4 then 0x76a3b49d98ea474c3a15ce8e71737b93dc52e1270737d1bb4dcf6e6372db90dc26d936b5b56da96d1b65db0cd816beb5c1adad6a6b1b581a9ad476a034b1a54d29694349da4ad12687b42d9fccfa67cb3e19eccf3675b3a999ecc56523289900c6062d31658b0c50 else (if page<5 then 0x9784b9a5c52cf95aca224f726693149864bb252923c90a48324091ec8ee47522c912470e33d19b8cbc63630116d8b5c496249110882440a1f30dd86ac30e17d0b9859421e10707e833c13e066fb87d6be9dee6f6a7b33d71e9cf2b78b3bfddf8ef5778bbc1ddeed6 else 0xaaad532a8f539a9bd4c6a6152ea96547ea2350ba74d352909477a39d1ca8e346fa35d1968c7461a24d0e2855429a13d09a84b424a0d50268114079eb4f2e78d3c39dcceb272338b9c54de26ed3759b9cdca6e33709b3cd9a6bd310))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5253 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5253 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5253 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5253 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5253 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 42, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5253 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 362) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5253 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (i)-0) := by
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
  · by_cases hh256 : i<256
    · have h := origin0Pg192 ⟨i-192,by omega⟩
      rw [show 192+(i-192)=i by omega] at h
      exact h
    · by_cases hh320 : i<320
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := origin0Pg320 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5253) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg362 : ∀ k : Fin 1, 5299 ≤ seedRef (362+k.val) ∧ seedRef (362+k.val) < 5342 ∧ seedMask (362+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (362+k.val)-5299) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 362 ≤ i) (hi : i < 363) : 5299 ≤ seedRef (i) ∧ seedRef (i) < 5342 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-5299) := by
  have h := origin2Pg362 ⟨i-362,by omega⟩
  rw [show 362+(i-362)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5299 ≤ i) (hi : i < 5342) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (i-5299) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 5299+(i-5299)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt2 (i-5299) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg363 : ∀ k : Fin 3, 5342 ≤ seedRef (363+k.val) ∧ seedRef (363+k.val) < 5405 ∧ seedMask (363+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (363+k.val)-5342) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 363 ≤ i) (hi : i < 366) : 5342 ≤ seedRef (i) ∧ seedRef (i) < 5405 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-5342) := by
  have h := origin3Pg363 ⟨i-363,by omega⟩
  rw [show 363+(i-363)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5342 ≤ i) (hi : i < 5405) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (i-5342) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 5342+(i-5342)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt3 (i-5342) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg366 : ∀ k : Fin 10, 5405 ≤ seedRef (366+k.val) ∧ seedRef (366+k.val) < 5462 ∧ seedMask (366+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (366+k.val)-5405) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 366 ≤ i) (hi : i < 376) : 5405 ≤ seedRef (i) ∧ seedRef (i) < 5462 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-5405) := by
  have h := origin4Pg366 ⟨i-366,by omega⟩
  rw [show 366+(i-366)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5405 ≤ i) (hi : i < 5462) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (i-5405) := by
  simpa only [show 5405+(i-5405)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt4 (i-5405) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5462, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State4) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs363 : i < 363
  · by_cases hs362 : i < 362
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
  · by_cases hs366 : i < 366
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
theorem osLen : os.length = 54 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 54, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<54) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<54) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State5]
  by_cases h : i<5462
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5462 < 54 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5462) hj
    change Sat f (wantedMask (i-5462))
    rw [q]
    exact outGood f good _ hj
