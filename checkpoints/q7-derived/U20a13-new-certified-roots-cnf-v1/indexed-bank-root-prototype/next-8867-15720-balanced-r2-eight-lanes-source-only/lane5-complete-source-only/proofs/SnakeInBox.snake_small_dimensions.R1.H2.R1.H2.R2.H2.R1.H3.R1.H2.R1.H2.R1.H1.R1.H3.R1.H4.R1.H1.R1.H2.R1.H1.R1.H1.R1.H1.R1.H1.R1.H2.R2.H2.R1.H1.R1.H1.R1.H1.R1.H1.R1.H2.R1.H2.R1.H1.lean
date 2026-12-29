import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0x6f5c08802400a0030010005, 0x36460eb05400e006a0300148030010005, 0x33d00a804c0044012005, 0x148064012005, 0x114012005, 0x4401a005, 0x13401a005, 0x4400a00300148080022005, 0x4400e20500148080022005, 0x19e808802a01300500180080022005, 0x6402a005, 0xd402a005, 0x1a80a404a005, 0xc8054014006, 0x4400a00200088038018008, 0x46007002000c8058028008, 0x46006e035010007c032008, 0x9402a00d003801800a4048008, 0x1d60c8054024010e009, 0x1d600b, 0x6f5c0b803c010006802800c, 0x6f5c0b803b010007c02800c, 0xdeb81f40b603c010007c02800c, 0x6f5c0c205b01d808002800c, 0xa603300b8050026812808800c, 0x4200d, 0x2f807c03600f, 0x4f807c03600f, 0xcbb0240114010, 0xcbb0248120010, 0x184042011, 0x1880b4052011, 0x1880bc052011, 0x4600b0038010006402c014, 0xdeb81f40f205c02c0154088014, 0xd4032015, 0x154032015, 0x1640aa015, 0x66e03300d805c028010e015, 0x1b807c032017, 0x19ba04f026003c018, 0x33d00c105c82d4050018, 0xca483ac130018, 0xcdd65dc130018, 0x66e0130018, 0x184042019, 0x308164092019, 0x3081640aa019, 0x3081640ae019, 0x3645ac703081680b2019, 0x3c81840b2019, 0x17c0b601b, 0x13601b, 0x87433c0de05f027c12a01e, 0xcf037817c0a004f826812c01e, 0xcdd65dc13c01e, 0x66e013c01e, 0x49e01e, 0xd6485801c008003c814004001f, 0x18404201f, 0x30817c09e01f, 0x30817c0ae01f, 0x30817c0b601f, 0x3f81840be01f, 0x6b243fc16008003ac1c00c104c02000f206102f81640a0020, 0xb0038010006102f01700a0020, 0xd3783f81c00c804001640ac020, 0xb0038010006102f01700b0020, 0x184082021, 0x30817c0b2021, 0x4081840b2021, 0x337409804802280c2021, 0xcf466e4150028, 0x6798150028, 0x1c80dc06a029, 0x35959e707580e805c02c, 0x1a1405702b005c02c, 0x6f5f4dc10007583601900c105402801200870280134080030, 0x162031, 0x34dc0ba05a02b8158034, 0xcf383ac168034, 0x4ca034, 0xbc02000fe07903a01a006e035, 0x1f407a035, 0x34dc0ba05b02b8158036, 0xcf383ac16c036, 0x172039, 0xd37690417403a, 0x7e82040fa03d, 0x15509380fa03d, 0xe004001820bc05c02c0140040, 0xe004001820be05e02e0140040, 0x4e2040, 0x808304172041, 0x80830417a041, 0x80830417e041, 0x1640aa045, 0x18a045, 0xd4e69b4190048, 0xd6569bc190048, 0x3881840a2049, 0x1ac903081680b2049, 0x2d813c09a04b, 0x7e83ac1a00bc050024c12204c, 0x7301d80d0066832818804c, 0xd646a6c19804c, 0xd656a7419804c, 0x1560aa8520270133096049c04c, 0x3881840a204d, 0x1840ba04d, 0x6e834419a04d, 0xd646a6c19c04e, 0xd656a7419c04e, 0x30817c0a204f, 0x3f81840be04f, 0x30817c0ba051, 0x1a2051, 0x194907581680ac054, 0xd6481680ac054, 0x1ac906b03500ac054, 0xd6483ac19009803081680b2056, 0x17c0b2057, 0x1ac903c81840b4059, 0x3645a6d06401840b4059, 0x4081840be059, 0x6b272ee1fe0e704001d60be04381840be059, 0xd64e6eb2ee09e04c01840be059, 0x4081e40c2059, 0x1b2059, 0x1840ba05b, 0x3f81840be05b, 0x1b605b, 0x1f40c205d, 0x1550a404e026612c09380c205d, 0x1ba05d, 0x1be05f, 0x4081fc0e2061, 0xd6487f01d60bc05a82040e2061, 0x4081fc0fa061, 0x1bab07f03f0102061, 0x1d2069, 0x6c8c3e01000758340160070, 0xdbf6c8c1e0070, 0xdbf6d441e0070, 0x1b7d07c03c80f0072, 0x1d6073, 0x1ea075, 0x1b2307a82d40f8078, 0x1b2307e83d416a078, 0xd9183e01d6078, 0x364610007c83ac1d00d805e02e016a07c, 0xdd587f02000f907582f016a07c, 0x7f02000fd07c83ac16a07c, 0x6eac3f810007d03b01b807c, 0x6eac1f807c, 0x55a07c, 0x6eac2000eb06f030417c0bc05c02c014007e, 0x1bab13207f82000eb06f030416207e, 0xdd587f82000f907582f816e07e, 0x6eac3fc100075837817c07e, 0xff04001fe0fa07b03b817c07e, 0xff04001fe0fa07b03b81bc07e, 0x6eac1fc07e, 0x9c01fe07f, 0x202081, 0x6520114086, 0x648264112087, 0x126087, 0x2000f907a03a01b00b80500264128087, 0x6601b00b80500264128087, 0x270132026412e087, 0x27012706601b00c105a8280132087, 0x6601f20d805a8280132087, 0x39c0eb06f034019e087, 0x6401a00cd0580280122088, 0x3300d805c026412c088, 0x6482a4122089, 0x7041b00b8050026412808a, 0x1d608b, 0x7381dc0de068033c19408e, 0x67827c12208f, 0x6c01e00b105702b0150090, 0x6601700a904c8258128091, 0x304142091, 0x6082c4152091, 0x4420f206d03581a8092, 0x44a0f206d03581a8092, 0x12a093, 0x12e093, 0x136093, 0x6c93592093, 0xda03d01780b805a82c8148094, 0x4420f407202f01700b505902b0150094, 0x2d4132095, 0x354132095, 0x35416a095, 0x1ba095, 0x6082e4152099, 0x6082e416a099, 0x7c8304172099, 0x2701270304172099, 0x8741f40de06e036c19409a, 0x49e09e, 0x6082fc16e09f, 0x7f830417e09f, 0x7f837c1b609f, 0xd203ac1500a5, 0x4b20a8, 0x6082e416a0a9, 0x6082e416e0a9, 0x1d60ad, 0x1d60af, 0x7c02000f107703b01d00b0, 0x26407f830417e0b1, 0x7883a41a20b1, 0xd903ac16c0b3, 0x4ca0b4, 0x7c83041720b5, 0x7c83d41aa0b5, 0x4ce0b6, 0x7c83041720b7, 0x7f830417e0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x1d60bb, 0x4e02640fe03e81f20f407883b01b80bc, 0xfe04001fa0fa07a03b01b80bc, 0x15509c01820bd, 0x7f83dc1be0bf, 0x8083fc1e20c1, 0x8083fc1f20c1, 0x78834419a0c9, 0x78834419e0c9, 0x7883a41a20c9, 0x7c83c41d20c9, 0x1d60cb, 0x1560aa8520270133096049c0cc, 0x78834419e0cd, 0x7c02000f107703b01d00d0, 0x3f41ba0d5, 0x7e83e41ea0d5, 0x3dc1be0d7, 0x7f83e41ee0d7, 0x5220e0, 0x1d60e5, 0x7c83dc1ea0e9, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x6c8b2920eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x6d436460eb, 0x6df36460eb, 0x36fe0eb, 0x5560fa, 0x55a0fc, 0x37ae111, 0x37ae119, 0x37ae129, 0x37ae14d, 0x37ae161, 0x37ae179, 0x438191, 0x440191, 0x448191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x43a19f, 0x45019f, 0x4421a5, 0x4401b1, 0x4481b1, 0x4521b1, 0x4421b3, 0x4421b5, 0x4381c1, 0x4401c1, 0x4481c1, 0x4501c1, 0x4581c1, 0x4421cd, 0x43a1cf, 0x4521cf, 0x4481f1, 0x4521f1, 0x4401f9, 0x44a1f9, 0x4581f9, 0x4421fd, 0x4481fd, 0x4501fd, 0x43a1ff, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x33d19bb, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3645ac9, 0x1acb, 0x3755b23, 0x1b25, 0x2ac1550a404e025807f83301820bf, 0xd6483ac1820b005002040e2061, 0x93c0be00f, 0x6f5c1d60e006082a410e061, 0x6b2043a0eb066832414009a04b02380c205f, 0x6f5c1d60e006082a40c2050, 0x6f5c2000eb0700304152061, 0x6f5c1d60e006082a4120061, 0x37ae101075830415209104301840b2051, 0x4041d60e006082a412409104301840b0051, 0xdeb83ac1c00c105c02a40c2040]
def ts : List Step := [⟨0x6f5c1d60e006082a40c2040,34,0x14803b004604b0012802f00a2036802b002c01a4034c06380580288017808300d401aa038808180fb014e02d009981350180050c0a10141028004fc09e8139⟩, ⟨0x6f5f29210107583041780b8054824c122071030817c0b0051,53,0x24012400980740077014800fc0200041005800e803180b8016c01a8088013e02400434085810c013802c0059006900d60190037006601f403e007680930270040407e0076017402e405f80be017a04bc07e8133026a01d40388073026403fc0600139⟩, ⟨0x6f5f292101075830417c0bc05c02a4126091030817c0b0051,31,0x48805a8114016c00e001d00410148039c048014600e201cc04480f901da040809900ff027003f003b00b9017e02f809780fd026604d40600139⟩, ⟨0x37ae0eb0700304152061,25,0x69013801bc0430045028e018402f8060008c05140a1814201720504053014000ec04fc09c00fc014e04f408480b4⟩, ⟨0x1ac913806602200ff075830417e0b10540280120087030817c0b2050,15,0x78040000b015a033006d00ce01ae02d009800fe010400000280047⟩, ⟨0x3647ac90d884402000eb06082e01620a8050024010e06102f81640a0040,33,0x1f001600b405700da0062025c096007800f800ec04200410148052402e811e0220046008b813001fc0208054800001ca017808180fb0270014003d8047⟩, ⟨0x6c8f59227012c05801fe0f507883ac1c00d106082fc16a06102f81640a001f,18,0x32007201d203bc09d0104012c019c01e0040007c03d407f810301f601f80238137⟩, ⟨0x33d0110054027812008702800c004001e,8,0x12012800f803a007204c00548000⟩, ⟨0x1bd7d91eb244e010007f83c41d60e0068830417e0b80588280120087030817c0b2050,21,0xe0012e052c01e014c024e036808900ce01ae0524082810901fc03440a4008200a001f802380d8⟩, ⟨0x6f5f647ac908003fc1d60e006883041700b1050024010e06102f81640a0040,18,0x95811b014201740a680a501ca017808180fb0270022405b814a020a03540a400d4⟩, ⟨0x37ae2ac13309382000fe07883ac1c00d106082a014009004382000b20560280100060020,11,0x11002780e901dc01b407a810301f60344041005e⟩, ⟨0x1bd7d9189382000fe07883ac1d00e006883041700b6054028012008704001e00b20560280100060020,23,0x30806300d901c80464094012501c00258082014f01ba035007b00f80104039404b80da0258040c07d805e⟩, ⟨0x37afb23d6484001d60e006883041700b1050024010e06102f81640a0040,41,0xb003e02cc03f803702560484089811b00ba03340a8007c029800ec04200410148053806c00b70294041406a00d5016803f80a4008201520000072805e020603ec09c0050011201ec03f0047⟩, ⟨0x1bd7d9184001d60e006883041700b1050024010e06102f81640a0040,15,0x7c004812e009604bc07e8133026a05440238105029002a40000050⟩, ⟨0xd6489c04b01fc0cc05801fe0eb07003601820bf058828012008703881840bc050,18,0x218049010e02b404580dd0198036806f80ce01ae03d405a013001fc039408180fb⟩, ⟨0x37561fc08003ac0c205d,5,0x9b010c022007c00fb⟩, ⟨0x6c8f59216008003c01d60e006c03041700b1054028012008703081780a0040,33,0xda025802b401d8049007a010c0aa008a0148054c02e811e022004a008c0117022c02dc04880d401aa02d0081013001fc0344072805e020603ec09c0100⟩, ⟨0x6f5f64629013809602000ff07583a01b00d106082fc1700b5050026410e07802e00f0040014,32,0x6c0058065800800e002ec036813a01e8039808200e101b8025809380aa0224043808780c3015a03e8076810301f602a400000cc019c037406f8097⟩, ⟨0x1bd7d9189c02000ff07583a01c00d106082fc1700b1050024010e06102f01640a0020,40,0x24015c002804a025e00b4097001e0016055802a8098012e02040218087001a03740a600cc01b4014c06f80ce01ae03d40828106021202d009800fe01a20520041000001ca040c07d8050⟩, ⟨0x27011086601fe0f9075837c1b00d605c0280132087,12,0x19e033005d812c0188036805580ae01f4040c07d80a9⟩, ⟨0x6f5f647ac908003fc1d60e006883041700b1050024010e06102c8140080020,48,0x25a041006d00f201b801e40190031005a0078005815801c0025c04080f3008602880508154024c04400958128023a046c08e005d02ae029408280b401f204c007f000001ca017808180fb0270014006c015502a402080a40109⟩, ⟨0x6c8f59227008003ac1d00bc05c01840ba059,11,0x36804c012d012e027403e00860106040c07d8082⟩, ⟨0x37afb23d6484001d60e006883041700b1050024010e06102c8140080020,22,0x6d012d0130027404b808c0102010c05201590270056806c015502a402080a4010901ca040c07d805e⟩, ⟨0x1bd7d91eb242000eb07003441820b8058828012008703081640a0040,63,0x1f004b00680208006803900ee00d803a807480060028000c02600c200ae036406e80cd00ba0464059810f0266030c05680fd01b4014c025012f025804b801c803b003c012401e80200036056c0ad00d802aa03d4084010901a802d007b013001fc03440a400820000039402f010301f601400a90137⟩, ⟨0xdebec8c2000eb07003441820b8058828012008703081640a0040,15,0x24010001f025c012c09780fd026604d40ae0050020a05200548000⟩, ⟨0x1bd7d91eb244e01c108003ac1c00c10500278120087030817c0b2050,43,0xc40150078003800d400b005b002002640020007012e007c0210080015a003406d0053025803300828109026003f80a4008201520000072810301f604ac08d8110023a0550094011c027001ec03f0047⟩, ⟨0x6eac4e010007f83ac1bc0c105c02c014009f,6,0x4f00ce014a039408180fb⟩, ⟨0x37afb23d6489c038210007583801820b80580280120087030817c0b2050,35,0x80070004000e012800f802e005a02b406d0053004e0188018812c00f000ec04200410148057c0af007b0112040c07d813001fc052004100a9000004e0088011d⟩, ⟨0x6b241d60c804c01840b4059,8,0x25e00b807e803200ca01e80338137⟩, ⟨0x1bd707582d813009003e816c078035010007c010005,13,0x57002404bc016812e003c001c00c0106016804c007f000d⟩, ⟨0x6f5f757ac913807042000ff07c83ac1900c105f82801200870308164040008,29,0x6501fa00c0097802a007405880b0805b013202b406d00530258033006f80ce026003f8041000001ca040c07d81280238044008e8137⟩, ⟨0xda03d01aa0bc05c02d41640a4,2,0x6280c1⟩, ⟨0x1bd7dd5eb244e01c108003fc1f20f107583041700b005202801200870308164040008,38,0x78810401c604b406d0164017802140b080d901ee056007980a0014402780b180a501f4020805480e5020603ec094011902340470095811b0220047407600d601f2049008f00f8⟩, ⟨0x37afb23d6489c038210007583801820b8058028012008703081640a0020,32,0x1b404b404c809d011802900b2801401d80358048009702760204021810901f003e408100e5020603ec092011e02a804a009c00d0022a04700a40160⟩, ⟨0x4e019807583601820a0048021c0c2021,11,0x36809600ad0076012401e80b4020603ec09800fe⟩, ⟨0x6f5f64610007583801a20c105c028012008703081640a0040,55,0x368056812c005c00ec018001700c80164075813101ac01380480021004400280048007003e00a0097004b025e03f4099813502cc059c0aa0124022004a008f011d023801700ae810501a8035407100f801f203fc0810148010402a400000e500bc040c07d8138⟩, ⟨0x1bd7d91eb242000f007583801820b8058828012008703081640a0040,9,0x14a02aa02dc082810901a803540a40082⟩, ⟨0xdebec8f59210007f83c41d60e006f03601a00c105c02d41500a004c824010e0800280100060020,33,0xf7012e030801e00f0014603640a601240256046406f80ce02220438087805d015602cc06181050212035005a00f601f003e407f00e5020603ec052805e⟩, ⟨0x1bd7d91eb242000ff07883ac1c00c105c02d414009004381840be0590280100060020,25,0x12b0236028402e80ce01000078005816a014a041405a013001fc0520041000001ca017808180fb027005a0044807e⟩, ⟨0x33210007c83c41d60de068021c09c048,13,0x6401d801c807800af02480484088810e01f003e407f8137⟩, ⟨0xdebec8f59210007883ac1c00c105c02d414009004381840be0590280100060020,28,0x3c00b400580ad02d800c404b807800ce01f001d807401080104052016b00f6022408280b4026003f80a400820000017809c0168⟩, ⟨0xdebec8f59210007f83ac1c00c105c02d41620a004c824010e06102c8140080020,58,0x3380650030013c004006d020801540760096012a025c040804301840034078015401b203740a600cc00a6049008c812801be033806b8111021e017405580b3018603d4082810901a802d007b00f801f203f8068814801040000072805e020603ec09c016802da05a40280137⟩, ⟨0x6f5f647ac908003fc1d60e006082e016a0b1050024010e06102c8140080020,35,0x1e407a00dc01c20380093012301e003b0032809701fa00c80188030006804bc016812e003c002c0b70105016803e007c813001fc0520041000002d001400b48137⟩, ⟨0x1b230fe05802000fe075838016a06102f01640a0020,9,0x9a012e02300468081008605500520138⟩, ⟨0x6601b00b805a8280132087,2,0x5580c3⟩, ⟨0x37afb23d6484001d60e006082e016a0b1050024010e06102c8140080020,34,0x760065012e03f40180034025e00b4097001e001605c40780124022004a8094817002de05b40828109016803e007c813001fc0520041000002d001400b48137⟩, ⟨0x6c8c4c816008003fc1e20eb07003401820b8058828012406102c8140080020,36,0x1ee039004b80f1010202ec02180cf01e6022407800a2013e04900958128023c046c08e005d01ae029407d00f801f2039409c0104019804b0043009d025a017808180fb⟩, ⟨0x1bd7d91eb242000eb07003041700b1050024010e06102c8140080020,20,0x86023002080a402e6021801d809d025804b406d01720212040c07d80a900bc04e00b40169⟩, ⟨0xdebec8f59210007583801820b8058828012008703081640a0040,59,0x3b004b801400a8004c04a004c0184015c06c80a4019a033804700c3001c017407800da00a60128097811f02480464096012e022404440878039007600780b38049009000f4010017402d2041c08500d4016803d807c00f9026003f80a400820000039402f010301f604e00b40050⟩, ⟨0x6f5f64610007583801820b8058828012008703081640a0040,15,0x24010001f025c012c09780fd026604d40ba8050020a05200548000⟩, ⟨0x37afb2308003ac1c00c105c028012008703081640a0040,27,0x7c005012e009604bc07e8133026a059804781670248044008f011d00b805d80b4010502900208054800001ca017808180fb⟩, ⟨0x1bd708003ac1c00c105c028012008703081640a0040,46,0x5600b101b402a00b8802e006601f400c802800b20440098811d009c0170010802200a000240038020003e04b8025812f01fa04cc09a813602ee041406a00d501c404d009900ff02900208054800001ca017808180fb⟩, ⟨0x36fa11007583041720b505402400c205902800c0040005,12,0x5a007801a000b0124032006d80b401f4024c09800fe⟩, ⟨0x1ac90b003800f206102c814004001f,2,0x1e0081⟩, ⟨0x6f5f647ac913803ac1c00c105c82400c205902800c0040005,30,0x14805700220014006004a025e00b4097001e00160378064809702f400ec09600da02f2041408301090168040c07d813001fc052002c0101⟩, ⟨0x9c01d60c105c82400c2021,7,0x32801d8049007a02d009800fe⟩, ⟨0xcf304401500900438140060020,7,0x7c004812e009604bc0548000⟩, ⟨0xdeb89c01d60e006082e412008703081640a0030,10,0xbd8136026a04cc07e817d020a0520000017c⟩, ⟨0x37afb7dd6489c01d60e006082e416a09004381840b2050,32,0x1a0064029804d000e04b00108022025e007c01d802b005c00b40bd007c0068024806400db021203e8049810301f604c007f00a9000005f00bf0137⟩, ⟨0xeb05a026002a005,7,0x4bc029002e001a003c00a8001⟩, ⟨0x37af9e812783f41c00a804c01f40c20500100050022005,13,0x5a002c010c00e813c0020001000381050212033001d8086⟩, ⟨0x1bd7d91eb244e00eb070030417209004381840b2050,34,0x14805700220014025012f005a04b800f018103000378064809702f400ec082009d025804b406d017f020c042405a010301f604c007f0148000001600be0101⟩, ⟨0xdbee6e01d60c105c82d40c2059,7,0xd001700920190036c07d0093⟩, ⟨0xdebec8c4e00eb070030417209004381840b2050,35,0x5c043003b013a0034096012d00a203680c18059026201380108022000e007c097004b025e03f409981350304040406a00d501c4040c07d8148015200000be017e⟩, ⟨0x37afb22d6381840b203b0100064018005,3,0x640060033⟩]
def os : List (Nat × Nat) := [(325,0x6f5c1d60e006082a40c2040), (326,0x6f5f29210107583041780b8054824c122071030817c0b0051), (327,0x6f5f292101075830417c0bc05c02a4126091030817c0b0051), (328,0x37ae0eb0700304152061), (329,0x1ac913806602200ff075830417e0b10540280120087030817c0b2050), (330,0x3647ac90d884402000eb06082e01620a8050024010e06102f81640a0040), (331,0x6c8f59227012c05801fe0f507883ac1c00d106082fc16a06102f81640a001f), (332,0x33d0110054027812008702800c004001e), (333,0x1bd7d91eb244e010007f83c41d60e0068830417e0b80588280120087030817c0b2050), (334,0x6f5f647ac908003fc1d60e006883041700b1050024010e06102f81640a0040), (335,0x37ae2ac13309382000fe07883ac1c00d106082a014009004382000b20560280100060020), (336,0x1bd7d9189382000fe07883ac1d00e006883041700b6054028012008704001e00b20560280100060020), (337,0x37afb23d6484001d60e006883041700b1050024010e06102f81640a0040), (338,0x1bd7d9184001d60e006883041700b1050024010e06102f81640a0040), (339,0xd6489c04b01fc0cc05801fe0eb07003601820bf058828012008703881840bc050), (340,0x37561fc08003ac0c205d), (341,0x6c8f59216008003c01d60e006c03041700b1054028012008703081780a0040), (342,0x6f5f64629013809602000ff07583a01b00d106082fc1700b5050026410e07802e00f0040014), (343,0x1bd7d9189c02000ff07583a01c00d106082fc1700b1050024010e06102f01640a0020), (344,0x27011086601fe0f9075837c1b00d605c0280132087), (345,0x6f5f647ac908003fc1d60e006883041700b1050024010e06102c8140080020), (346,0x6c8f59227008003ac1d00bc05c01840ba059), (347,0x37afb23d6484001d60e006883041700b1050024010e06102c8140080020), (348,0x1bd7d91eb242000eb07003441820b8058828012008703081640a0040), (349,0xdebec8c2000eb07003441820b8058828012008703081640a0040), (350,0x1bd7d91eb244e01c108003ac1c00c10500278120087030817c0b2050), (351,0x6eac4e010007f83ac1bc0c105c02c014009f), (352,0x37afb23d6489c038210007583801820b80580280120087030817c0b2050), (353,0x6b241d60c804c01840b4059), (354,0x1bd707582d813009003e816c078035010007c010005), (355,0x6f5f757ac913807042000ff07c83ac1900c105f82801200870308164040008), (356,0xda03d01aa0bc05c02d41640a4), (357,0x1bd7dd5eb244e01c108003fc1f20f107583041700b005202801200870308164040008), (358,0x37afb23d6489c038210007583801820b8058028012008703081640a0020), (359,0x4e019807583601820a0048021c0c2021), (360,0x6f5f64610007583801a20c105c028012008703081640a0040), (361,0x1bd7d91eb242000f007583801820b8058828012008703081640a0040), (362,0xdebec8f59210007f83c41d60e006f03601a00c105c02d41500a004c824010e0800280100060020), (363,0x1bd7d91eb242000ff07883ac1c00c105c02d414009004381840be0590280100060020), (364,0x33210007c83c41d60de068021c09c048), (365,0xdebec8f59210007883ac1c00c105c02d414009004381840be0590280100060020), (366,0xdebec8f59210007f83ac1c00c105c02d41620a004c824010e06102c8140080020), (367,0x6f5f647ac908003fc1d60e006082e016a0b1050024010e06102c8140080020), (368,0x1b230fe05802000fe075838016a06102f01640a0020), (369,0x6601b00b805a8280132087), (370,0x37afb23d6484001d60e006082e016a0b1050024010e06102c8140080020), (371,0x6c8c4c816008003fc1e20eb07003401820b8058828012406102c8140080020), (372,0x1bd7d91eb242000eb07003041700b1050024010e06102c8140080020), (373,0xdebec8f59210007583801820b8058828012008703081640a0040), (374,0x6f5f64610007583801820b8058828012008703081640a0040), (375,0x37afb2308003ac1c00c105c028012008703081640a0040), (376,0x1bd708003ac1c00c105c028012008703081640a0040), (377,0x36fa11007583041720b505402400c205902800c0040005), (378,0x1ac90b003800f206102c814004001f), (379,0x6f5f647ac913803ac1c00c105c82400c205902800c0040005), (380,0x9c01d60c105c82400c2021), (381,0xcf304401500900438140060020), (382,0xdeb89c01d60e006082e412008703081640a0030), (383,0x37afb7dd6489c01d60e006082e416a09004381840b2050), (384,0xeb05a026002a005), (385,0x37af9e812783f41c00a804c01f40c20500100050022005), (386,0x1bd7d91eb244e00eb070030417209004381840b2050), (387,0xdbee6e01d60c105c82d40c2059), (388,0xdebec8c4e00eb070030417209004381840b2050), (389,0x37afb22d6381840b203b0100064018005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 325 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x25c12d892a48e24192048fe47d23e11588a442c21510a084c4222060ff87f83fb1f18f4c75a3951c88e0c70237c1af8c7863a31b1868c305ba2dc14e0a104e226c13509984ae22c0ee87543721a20a503bc1860c105702a815009304781f80f207502600dc056028 else (if page<2 then 0x53b29d54dca6d52e295147aa3751aa8c54229fe4fa27c93e29e04e4a70136e9b44d9a6a533c9634a5a50526e93648624191d08e7472a2d114e8a142f21750448183de1eecef075d3ac1d44e9a71b36899c8cd261d3051820aaa54f2a7150ca5a52b294149497e4bc else 0x73839bdcdce69734390dc7ae2d70d37d5be4daa6ca35a5a9ed406973435a18cfd67a33cd9e0cc464b3221904c6d635b1a58c6c5f62f316d880c3e61b308983cc1c5fa2fcd7e4beb5ef2f4d78cbc45e0adf165eb2c5922c8959aaba5572aa553ca935482a1d4f4a77)) else (if page<4 then 0x8de46ee3751b88dbc6da36b1b48d8c67a30b15a8ab453629312f88944422110fb876c3a61cf0ab854c24a10b082840c1da0b1057825c11e08b03b818c0ba049011806c01dff6fe47dbbebdf46f687a23ce5e6af2b785bbb9dd8ee7771ba95d40e9774aba09d00e7b else (if page<5 then 0xa98d3a69cb42da14d04e7f53f99f9cfca7dd3ed9f64faa7cd3df9eecf6e7873b29d24e8674139f9cb4e527273839c14d4e6a134b9984cbe65d32d9964c5661f30b9854c265ef2f39784bba5db2ec975cbaa5c12df96f4ada51526a90e480a3eb1e08ee470637d1bd else 0x155baabd552aa354d))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5123 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5123 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5123 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5123 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 58, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5123 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 314) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5123 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5123) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg314 : ∀ k : Fin 3, 5123 ≤ seedRef (314+k.val) ∧ seedRef (314+k.val) < 5179 ∧ seedMask (314+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (314+k.val)-5123) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 314 ≤ i) (hi : i < 317) : 5123 ≤ seedRef (i) ∧ seedRef (i) < 5179 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-5123) := by
  have h := origin1Pg314 ⟨i-314,by omega⟩
  rw [show 314+(i-314)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5123 ≤ i) (hi : i < 5179) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (i-5123) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 5123+(i-5123)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt1 (i-5123) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg317 : ∀ k : Fin 2, 5301 ≤ seedRef (317+k.val) ∧ seedRef (317+k.val) < 5357 ∧ seedMask (317+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (317+k.val)-5301) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 317 ≤ i) (hi : i < 319) : 5301 ≤ seedRef (i) ∧ seedRef (i) < 5357 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-5301) := by
  have h := origin4Pg317 ⟨i-317,by omega⟩
  rw [show 317+(i-317)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5301 ≤ i) (hi : i < 5357) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (i-5301) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 5301+(i-5301)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt4 (i-5301) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg319 : ∀ k : Fin 6, 5415 ≤ seedRef (319+k.val) ∧ seedRef (319+k.val) < 5468 ∧ seedMask (319+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (319+k.val)-5415) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 319 ≤ i) (hi : i < 325) : 5415 ≤ seedRef (i) ∧ seedRef (i) < 5468 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (i)-5415) := by
  have h := origin6Pg319 ⟨i-319,by omega⟩
  rw [show 319+(i-319)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5415 ≤ i) (hi : i < 5468) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) (i-5415) := by
  simpa only [show 5415+(i-5415)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt6 (i-5415) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5468, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State6) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs317 : i < 317
  · by_cases hs314 : i < 314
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
  · by_cases hs319 : i < 319
    · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin4Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin6Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 65 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 64, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg64 : ∀ k : Fin 1, wantedMask (64+k.val)=outMask (64+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<65) : wantedMask (i)=outMask (i) := by
  by_cases hh64 : i<64
  · have h := outPg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := outPg64 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<65) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State7]
  by_cases h : i<5468
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5468 < 65 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5468) hj
    change Sat f (wantedMask (i-5468))
    rw [q]
    exact outGood f good _ hj
