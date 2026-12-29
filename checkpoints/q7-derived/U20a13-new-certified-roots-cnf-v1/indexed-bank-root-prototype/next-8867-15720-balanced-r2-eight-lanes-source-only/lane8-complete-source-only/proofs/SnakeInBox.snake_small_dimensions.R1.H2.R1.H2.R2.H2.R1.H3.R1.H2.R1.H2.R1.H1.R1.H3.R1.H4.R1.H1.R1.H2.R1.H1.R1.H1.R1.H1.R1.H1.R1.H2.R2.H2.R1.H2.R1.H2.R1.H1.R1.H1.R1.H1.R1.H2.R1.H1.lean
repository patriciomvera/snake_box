import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0xcbb0248114004, 0x6520114004, 0xe005, 0x36460eb05400d406002900c8030010005, 0x34012005, 0x148064012005, 0x337011004c02401140500180044018005, 0x37afb22d6381840b203b0100064018005, 0x4401a005, 0x13401a005, 0x26005, 0x6402a005, 0xd402a005, 0x9402a00d003501800a4032005, 0x6f5c0b804501e0080034005, 0x1a80a404a005, 0x37ae04d02480d4052005, 0x1b23cf303ac15009803880d4060005, 0x1a6e08803ac1800900280124060005, 0x6c8c1d60cc03e81c40c205c0280134060005, 0x26812408a005, 0x6c8b58e14c06601b00b8056028013c09a005, 0x32ec0900090040014006, 0x22c05601b007802e006, 0xcdc04601300380100058028008, 0x9402a00700300148098048008, 0x42806a01d00b805800a, 0x1d600b, 0x6f5c0b803c010006802800c, 0xdeb81840b603c010007c02800c, 0x6f5c0c205b01d808002800c, 0xa603300b8050026812808800c, 0xa603300b6050027813408800c, 0xa603300d805c028013409400c, 0xc405a00d, 0x11a00d, 0x2080c405a011, 0x2080c405e011, 0x42a07202d01580a8012, 0x43007202d01580a8012, 0xcbb6524124012, 0xb6013, 0x3592013, 0xd4032015, 0x1640aa015, 0x1f80dc04e017, 0x19b806c034017c0a0048821c03c018, 0x19ba04f026003c018, 0x19e605c82d4050018, 0x359027007583701b00d0048821c098018, 0xca483ac130018, 0x66e0130018, 0x5582aa0a0030010004101e00c0040019, 0x2080e4052019, 0xa0030010004101e00d4060019, 0x2080e406a019, 0x308164092019, 0x3081640aa019, 0x3081640ae019, 0x3c81840b2019, 0x132019, 0xfc07601b, 0x1ec07601b, 0x16c09601b, 0x17c0b601b, 0x19b80cf037814009a04c823810e01e, 0x19b80cf037819e0a004d026410e01e, 0x4480de058028013e096048823811001e, 0xcf037817c0a004f825811c01e, 0xcdd65dc13c01e, 0x66e013c01e, 0x49e01e, 0x1ac90b003800f206102c814004001f, 0xd6485801c008003c814004001f, 0x2080fc06e01f, 0x4f817c07e01f, 0x30817c09e01f, 0x30817c0b601f, 0xa0030010004101e00e005e020, 0x14006001e40e204101e00d4060020, 0x14006002000f204101e00d4060020, 0xa0030010004101e00e0060020, 0x155050018004101f00e0060020, 0xa0030010004101f00f0060020, 0xa0030010004101f00f0070020, 0x5001720b10400104078020, 0x2aa127050018008003c810407c020, 0x3e01d60a8048810407c020, 0x19b808f024411e08702f016c07c020, 0xb0038010007f030813c09a020, 0xb0038010006102d814009e020, 0xb0038010006102f01700a0020, 0x1a40ce027, 0x1f20d006482e01600a9050026410e028, 0xcf466e4150028, 0x6798150028, 0x4b2028, 0x2080c405a029, 0x2080c405e029, 0x2080e4062029, 0x388104062029, 0x1a140758104062029, 0x2080e406a029, 0x3c8104072029, 0x19e707580e805c02c, 0x1a1405702b005c02c, 0x38810406202d, 0xaa807a02d, 0xfc06202f, 0x38810406202f, 0x1a1407581c4082031, 0x4081c40da031, 0x162031, 0x4ca034, 0x2080e406e035, 0x1f407a035, 0x34dc0ba05b02b8158036, 0xcf383ac16c036, 0x2080fc076037, 0x1a4106002e808003a, 0xd37690417403a, 0x3f810407e03b, 0x15509c008203d, 0x7e82040fa03d, 0x17a03d, 0x17e03f, 0x1b230758300126040, 0x34dc0c005d02b8158040, 0x19e70758300158040, 0x7583a41c00a90408184090041, 0x67982200a8048021c0a0041, 0x4081c40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x1b230fe04001d60bc05a82040c2041, 0x1f00f00758380102041, 0x18a045, 0x5380dc05e028013c094046, 0x18e047, 0xd4e69b4190048, 0x192049, 0x2d813c09a04b, 0x17c0b604b, 0xd4e83ac1920a0048821c09c04c, 0x1a9b067033009c04c, 0xdd584001d60d006682300f804c, 0x6a742000eb06802440f804c, 0xe603b01b80d0066832811804c, 0xfd075834019a0b0050024812204c, 0xd646a6c19804c, 0x6a7419804c, 0x1840ba04d, 0xd646a6c19c04e, 0x6a7419c04e, 0x3f81840be04f, 0x3591a9bcdc03601700b0050026412208804381840be04f, 0x1b22d7aeb2029810007883ac1b00c90580280122050, 0x194907581680ac054, 0xd6481680ac054, 0x358e0fc03081740ac054, 0xd7a6b1c0ac054, 0x3c81840b2055, 0x1d40b2055, 0x1aa055, 0xd6481840ba056, 0x17c0b2057, 0x3c81840b2057, 0x1ac903c81840b4059, 0x3645a6d06401840b4059, 0x4081840ba059, 0x69bc2000eb04881840ba059, 0x4081840be059, 0x4081e40c2059, 0x1b2059, 0x1840ba05b, 0x3f81840be05b, 0x375627013201840be05b, 0x1bab13809900f805b, 0x1f40c205d, 0x1ba05d, 0xd646a6f370091047821c0c205f, 0x1be05f, 0x4081f40e2061, 0xdd587f02000f907582040e2061, 0x36a1b2107303900cc064, 0x1b40d2065, 0x1d2069, 0x1d606b, 0x4081c40de06d, 0x6c8c3e01000758340160070, 0xdbf6c8c1e0070, 0x1b7d07c03c80f0072, 0x1d6073, 0x35920fc07002000f4074, 0x1b2307e83d416a078, 0xd9183e01d6078, 0x6eac4b0100075833c1920a0048822010e07c, 0x10007e83c41d60d0054824411007c, 0x364610007c83ac1d00d805e02e016a07c, 0xdd587f02000f907582f016a07c, 0x7f02000fd07c83ac16a07c, 0x37561fc08003ac19a07c, 0x375610007d03c41dc0ec07403701a007c, 0x6eac3f810007d03b01aa07c, 0x6eac3f810007d03b01b607c, 0x6eac1f807c, 0x1bab13809901fe07c, 0x55a07c, 0xdd587f82000f907582f816e07e, 0x6eac3fc100075837817c07e, 0xff03fc1f40f6077037817c07e, 0xff04001fe0fa07b03b817c07e, 0x6eac1fc07e, 0x202081, 0x1128248114086, 0x6520114086, 0x3ac1bc0d806783241700a004c8238110087, 0x1d60e806f03601a80cf0648238110087, 0x648244112087, 0x6482a4112087, 0x75834019e0c90500244118087, 0x4f824411e087, 0x67824411e087, 0x31c11e087, 0x3601a009f04d8264122087, 0x33702700cc03e41b00b80500264122087, 0x7c83c41d60c90580264122087, 0x3ac19e0c90580280122087, 0x3ac1bc0d8068033c1920b80500264124087, 0x126087, 0x4f826412e087, 0x5b826412e087, 0x5b827c12e087, 0x1d60d8068033c1920b8050027c132087, 0x6601f20d805a8280132087, 0x4b022507c83601a00c905c02c0152087, 0x67832418e087, 0x6b832418e087, 0x6401600a00488238118088, 0x6401a00a00488238118088, 0x19f06c034014009904b024411c088, 0x7883ac1920b0054824411c088, 0x3200d0058024411c088, 0x64019a0c90580280122088, 0x6601b00b50548280132088, 0x7201b00d00648318188088, 0x7201d00d80648318188088, 0x19907403901b00d4066032418c088, 0x7201d00d8068032418c088, 0x648264122089, 0xff833c1920a0049024411808a, 0x1d608b, 0x8c41a00b0050024812208c, 0x33412208d, 0x7381dc0de068033c19408e, 0x67827c12208f, 0x7341a00cd0580280124091, 0x8003c41d60cd0580280124091, 0x7882c4152091, 0x688334192091, 0x68833c192091, 0x788344192091, 0x78834419a091, 0x21d07703781a00cf06302e8158092, 0x12e093, 0x136093, 0x6c8b58e093, 0x3592093, 0x6601b00b705a8280132096, 0x12706781bc0be050027c134096, 0x7c82e4152099, 0x27012703e4172099, 0x49e09e, 0x6c01e00c005882b81580a8, 0x4b20a8, 0x7c82e416a0a9, 0x7c83a41920a9, 0x1d60ad, 0x1d60af, 0x7c01e20ee07603a01a00b0, 0x4ca0b4, 0x7e83e41ea0b5, 0x7f83e41ee0b7, 0x7e02000f907a03a01b00b8, 0x1d60bb, 0xab03f80fd07a03ac1b80bc, 0x1560aa81fa0bd, 0x4e20c0, 0x3ac1c00c1, 0x7c02000f907883ac1a00c9, 0x7c83c41d20c9, 0x1d60cb, 0x3f41ba0cd, 0x1b22d6383681ac0d4, 0x3dc1be0d7, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x6c8b2920eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x36fe0eb, 0x8083fc1f20f1, 0x8083f41f20f5, 0x8083fc1fa0f9, 0x5560fa, 0x55a0fc, 0x37ae111, 0x432117, 0x37ae119, 0x37ae11f, 0x37ae129, 0x37ae141, 0x37ae14d, 0x37ae14f, 0x37ae161, 0x440191, 0x448191, 0x452191, 0x45a191, 0x438199, 0x440199, 0x44a199, 0x462199, 0x45019f, 0x46219f, 0x4381b1, 0x4381c9, 0x44a1c9, 0x45a1cd, 0x4481cf, 0x4521cf, 0x4381f1, 0x4401f1, 0x4481f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x44a1f9, 0x4381fd, 0x4421fd, 0x4481fd, 0x4501fd, 0x4581fd, 0x4601fd, 0x43a1ff, 0x4601ff, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x33d19bb, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x36f9b51, 0x37adbab, 0xd916bd429810007883ac1b00c90548280122050, 0xdd503ac1c00a003081640a0020, 0x1b22075838014008003081640a0020]
def ts : List Step := [⟨0x1babd916bd41f00eb07003601920a004882040f807802e01580a0019,59,0x5804b01250174032c05c80bb00ba0264007001a00200018062807100c0044c04e810602dc05b004400c0025004a4096012a025603040b5016802cc04c409e013e02da000809780d6019c036c06c012e01f800e0040016702d205ac08e8117022c01c80b080d00240048409b012d⟩, ⟨0x37afb220c803ac1920a004881840b204101880a4040019,20,0x10002803c809602ca03d00330071023a05a00b301310004059c0b4816b01b6036009700fc⟩, ⟨0x3757b220ff06402000f907583241800a8050026012207e030816406a020,32,0xea0344017007e0034014c0b90019002000180300136025a04e809e013d02da0034001012e01f800e001a0163025e02000b3816902d6047408b8116⟩, ⟨0x6c881d60e0064828013009103081640a0020,47,0x47008a008202e6050c0ab815e02b605680ac011a019205c4050803a007600d00b40166026202b80b1812f01ac02b404300aa019c05bc039011902c2034004281700100059c0b4816b023a045c08b0120024204d8096808d⟩, ⟨0x6eaf6440f807583801b00c9054028013209104081f80f8020,46,0x93812601a8034806680cc02bc05640a28146021a03a003a804b005e01f80830058011004a8095816802cc04c406c012e01f8020008e8117022c058c097816702d205ac06b00d5023205840680120024204d8096803d⟩, ⟨0x2000fd07c83ac1b00b5050026410e07c,4,0x290057407580c9⟩, ⟨0x36440eb070032414009103081640a0020,31,0x3180830175011005d80ba00db015c036009700fc01ac0218067016f02320584068008502e002000b3816902d6047408b81160240048409b012d⟩, ⟨0x37afb22075826012006102c8140082020,29,0x16500d401e401300250010001c01a0116022e04740b40166026204e00048017000600700b10163025e059c0b4816b0016000809700fc⟩, ⟨0x1b2207583801920a003081640a0020,45,0xee024c03e006680ca019805640a300f502f0020806e008302ee0234094012a02d0059809880ae027005b40b780d8025c03f009780d602320584068008502e002000b3816902d6047408b81160240048409b012d⟩, ⟨0xdd5eb202000f107582440f804c,6,0x4900fe020e02580b30131⟩, ⟨0x1babd6404001e20eb050024812207c02e016c0a004901e00d4040005,16,0x2040080081804000c000740088015001405e809f016d025e059c0b4800d⟩, ⟨0xd9103ac1c00a003081640a0020,57,0x16500f201a800f8026004a0024009801702f602200bb0034007202a40460179001a04640390161019c0340055008501ac05c00b1007b02c60200097800b0006059c06c000202d204b8085816b022c045c08e80fc003804d8096816802cc04c40900121015c04e00b6816f⟩, ⟨0x7583801920a004c024410006102c8140080020,45,0x8901ec00800a600fe0210002806e810501da024004d008f016c016c02e00db013e029406c003a00760004014802b006805880b4816302ce0204040007f022c045c08e80fc02560484057013e028005b40b7817c⟩, ⟨0x1d60e006482a0140098048821c10007903081640a0020,25,0x9a00b60390054007102d201480b38068025e017c0b18034007804c009e814002da05bc03d817d026c04b40900121⟩, ⟨0x364614007c83ac1b00c9060024410e08002080a4040019,23,0x38007980f9028805340aa81530230041809180bf00ca01c40290036025404ac099007b026c04b409000db⟩, ⟨0x3e41d60e006482a014009104382000c20590280104040019,28,0x140074048004100b6017004f80a502d2059c097806002fe00e801d800c015c04f40a0016d02de05f003d8136025a04800908000⟩, ⟨0x1babd91e79c1f20eb064830012208002080c4052020,30,0xaf00d402a204cc08d811801aa01d803f0106024601e803b8055017e01a4032006500c4018c038812a025604c809e816d00f604d80968120⟩, ⟨0xeb07003241500a004c024410e08003081640a0020,31,0x17002600b300900444068016002c201c8033805400a4060402f816300680600062017e026004f40a0016d02de05f003d817d026c04b40900121⟩, ⟨0xeb0700324140098048821c10007903081640a0020,30,0x6801d00e40028020816001200170024005b014a0124054016902ce04bc0b18034014e00f00a0016d02de01ec0be8136025a04800908000⟩, ⟨0xdebe6e01d60e004c02000c205c02b01500a004f02080ec040005,29,0x50032007400c003e00ee015401c007202c004e40240028009a016c060813a027a01ec09b012d02400484001800b001800d002e0140⟩, ⟨0x6eaf37025807c83ac1c00d806482c01520a004c024410e08003081700ac0540280104076020,29,0xec0208050808a009101de037808c800a0048011c058801f009c027c04c818400b805980988120024205000b680db001800d000000e4⟩, ⟨0x1d60c9058028012409103081740ac054,9,0x104012a025805000a5013005a00b30131⟩, ⟨0xf107583a01b00c905802a4122087,10,0xa680f902a6038008c00f2020c04a809580db⟩, ⟨0x1babd91e6e01f20eb07003601920a9050026012208704001840ac0540280104062020,32,0x134016c0b3802700f2006c0b2806b00de01b805f8187030a06180720071023a02f0060801c02640500073000b00000454030817f006804f40b68121⟩, ⟨0x19b807583801920a004c024410e08003081640a0020,30,0x26005c00900444059816001a001c801a803700a8062001d003b006802b809e814002da05bc03d817d026c04b40900121030403100c1817c⟩, ⟨0x353a0eb070032414009104382000c205902800f0040019,16,0x140074048004100b6017004f80a5007400ec006014002da05bc0000169⟩, ⟨0xd91e79c2800ff07583a01c00de06c02e01600a004f824411008704001e00e804101d808003c01b,26,0x22015701d2047003b00c3026a01cc0610055007e00f803d80c402d2059c09780de00e404640b00048026c04b40900121⟩, ⟨0x1d60e0064828013009104382000c205c02c8140062020,62,0x7601040284025c077800a004800740c58114023203780b0002d014600c002400d5013e013404d80a6016c01700b20130027a000006d8169031401ec09b012d024001840c0812100b602680720167025e05000b6816f00d201ac03700bf030e01c408a80c403060608057017c026405f40b18189⟩, ⟨0xeb0700324140098048821c10006102c8140062020,16,0x128040407f0104012e026005a018c00e204a809200e602ce04bc0b18189⟩, ⟨0xdd5e79c4e00f907582f8140098048821c0c205f0278104072018,22,0xaf814a01a6011408d80e900ec01cc03900de02c000c002400d5009a026c0958136025a059009800b6⟩, ⟨0x37579e713803e41d60e806c032417c0a004c024410e06102f8104072018,15,0x53007c8108020a03b404d018e016c045808e812b01cc036c0b3812f⟩, ⟨0x7583801920a004c024410e08003081640a0020,44,0x2b8053808f011f012803f80820134019c034004b80ab0166026005a005c031e01f802a0052031a06280b3812f02c6062408a80c4030606080950124015c04f40a0016d02de05f003d817d026c04b40900121⟩, ⟨0x66e32920eb06f032417c0a0048813803c012,18,0xa800ff020004140a48099021c0430084810a0052011c0b1012b024805980988048⟩, ⟨0x3ac1c00c9050026012208003081640a0020,54,0x69811b01f6043003b009a02d201dc0b38069025e058c0c8807e004600900278055003a00dc01c002c00e4035405880410160013805b005c00b602bc015009e018800e801d803c006603600c8007b02fa03f00958136025a0480090813d028005b40b7817c⟩, ⟨0x6eaf6460f907583401600910470220102061,8,0x17c02e00aa81590288050407980d6⟩, ⟨0x36fdb23d4e85301a20c904882040b805b028013c062005,8,0x4401c0047000a017e025c0830104⟩, ⟨0xd91ea741d60d00580280124091040818401a005,8,0x17c02dc0ab009301fa002801200d6⟩, ⟨0x3757b2307c83ac1920c0050024410206102f01700b605002000c4040014,38,0xb2806a00f001b000f801e032a01b4023805901bc064c0ca009a01c801c40990136025a04ec09f016d0002036c06c002902c4058c040802b02d2059c040011d022e045803f80fc⟩, ⟨0x3757b23d4ee6e01f20eb06802c0140092048822010206102d80f0040014,13,0x47003c03780ca819302da000406c002902c400ac0b480fc⟩, ⟨0x3757b23d4ee7984e00f907583601a20c904c024411008103081780b805b028013c060005,26,0x7b811501160048045014d00e402f4044815a0164008801080b8016e023800500bf012e04180820132027c04fc0b680d6⟩, ⟨0x37afb2313803ac15006102d80f00600290100064018005,9,0x16000e40120002001e026c04b40060006⟩, ⟨0x3647a9d07c83ac1b00d00648280122087040818401a005,17,0xe001e003e40a2014d02aa054c0910123017e02dc049800a004804c806b00db⟩, ⟨0x37afb23cf309c01d60a8030816c0780300100064018005,2,0xcc8060⟩, ⟨0xdd5ec8f53b9e613803e41d60d8068032414009204882040c205b01e00c0040019,31,0x47c06380ce01a002dc05f8103022804540cd811902c0012000f019a032e04c809b012d02da0358006000101b60360014816202c600ac0b480fc⟩, ⟨0x1babd91ea773cc27007c83ac1b00d1064826012208804081840bc05c02d8140060005,3,0x2680cc0105⟩, ⟨0x6eac55427013202040b603d,4,0xf804dc0590161⟩, ⟨0x3757b2307583241800a004c024410206102c8140080020,48,0x18e045008a8012017e04880aa015b019001d008c8072033c01f40ce019d032c036c04f800c01b000e801d8001005200ac01a016202d2058c0b38081010001fc08b0117023a03f00990136025a048005700d6015802a806200ad⟩, ⟨0x1d60e0064828013009103081640a0020,25,0x15902a4021c08c8122020c047c0b080bf019c03400420085033e031005680d6032404c809b012d024004840b7817c⟩, ⟨0x6a773701600700324140099048821c10007903081640a0020,18,0x2180e101e2041405b00de01ce026802e004700b6029402480a8014e02b807d0169⟩, ⟨0x353b9b813803e41d60d806482c0140099048821c0c205f,13,0x1470088038806f00e70220011c024004d0134039007d00b6⟩, ⟨0x353b9b80b003e41d60e006c03401920a004c821c10006102f816c0a0020,9,0x11001d4011c024009a009c016c0900121⟩, ⟨0x33700de06c0340140099048822010e01e,6,0x2100f101c203780738047⟩, ⟨0x6a7737016007c83ac1c00d80680324140099049024410006102f81580a0020,30,0x89014b0246043c08400da01ca037c076809a009a0690052009f0346045808b811d025603e805b01a201b000a40b1002b02d203f00900121⟩, ⟨0x7583801920a004882000c205c02c8140080020,45,0x11902ec04d406780ce01aa005002d00bf0134025c08301050208069403881a2014c01700990120015c000406201a101b000a40b1002b02d201fc07e01630102059c040011d0242045c08b01a0028005b40b7817c⟩, ⟨0x3ac1c00c9050024410006102c8140080020,42,0xae014e023c047c04a00fe020804d006700d0012e02ac05980980168069806201a101b000a4015816202d2058c0b38081010001fc08b0117023a03f00950124026c04b4090814002da05bc0be01a0⟩, ⟨0x66e02c014007583801b00d0064828013209104382000f206102f8140082020,17,0x5601ca039004c804d009406900b3013101f401ec09b012d0240048407300b6⟩, ⟨0x679b3700eb0700280132091044021c10007903881840be059028013c082020,25,0x31013801940388050023201c80b000480150013402d8166026202b809e814002da05bc01e807b026c04b40900121⟩, ⟨0x33700eb070032414009104382000f206102e01640a0020,37,0x20001e023c02080a80014026404881a9017e04180828104035004bc0b381a10264059809880ae027a04f80be00fa034001ec0d38136025a0480090800000b805000b6816f⟩, ⟨0xeb070032414009104382000f206102e01640a0020,24,0xe201440720072013402c402d80a802d2059c09781630354017009e814002da05bc03d81a7026c04b40900121⟩, ⟨0x7583801920a0048821c10007903081640a0020,15,0x41004b0032014a026005a01ab02cc04c40900121015c00f40d000a7⟩, ⟨0x3ac1c00c9050024410007903081640a0020,41,0x10001fe01180a7802901ae0414086009a02d2059c0978163032201f802b8048009c02d802e005b015e00a804f00d80358028805380fc0256049009b012d02c804c0090813d028005b40b781a7⟩, ⟨0x1ac8cdc05001d60d8064828013209104382000c205f0270104078020,9,0x5601c8036404c80b502cc04c407d00b6⟩, ⟨0xd91e7981f20eb0680324140099048821c082031,8,0xbc043c0300065017e038c0388132⟩]
def os : List (Nat × Nat) := [(369,0x1babd916bd41f00eb07003601920a004882040f807802e01580a0019), (370,0x37afb220c803ac1920a004881840b204101880a4040019), (371,0x3757b220ff06402000f907583241800a8050026012207e030816406a020), (372,0x6c881d60e0064828013009103081640a0020), (373,0x6eaf6440f807583801b00c9054028013209104081f80f8020), (374,0x2000fd07c83ac1b00b5050026410e07c), (375,0x36440eb070032414009103081640a0020), (376,0x37afb22075826012006102c8140082020), (377,0x1b2207583801920a003081640a0020), (378,0xdd5eb202000f107582440f804c), (379,0x1babd6404001e20eb050024812207c02e016c0a004901e00d4040005), (380,0xd9103ac1c00a003081640a0020), (381,0x7583801920a004c024410006102c8140080020), (382,0x1d60e006482a0140098048821c10007903081640a0020), (383,0x364614007c83ac1b00c9060024410e08002080a4040019), (384,0x3e41d60e006482a014009104382000c20590280104040019), (385,0x1babd91e79c1f20eb064830012208002080c4052020), (386,0xeb07003241500a004c024410e08003081640a0020), (387,0xeb0700324140098048821c10007903081640a0020), (388,0xdebe6e01d60e004c02000c205c02b01500a004f02080ec040005), (389,0x6eaf37025807c83ac1c00d806482c01520a004c024410e08003081700ac0540280104076020), (390,0x1d60c9058028012409103081740ac054), (391,0xf107583a01b00c905802a4122087), (392,0x1babd91e6e01f20eb07003601920a9050026012208704001840ac0540280104062020), (393,0x19b807583801920a004c024410e08003081640a0020), (394,0x353a0eb070032414009104382000c205902800f0040019), (395,0xd91e79c2800ff07583a01c00de06c02e01600a004f824411008704001e00e804101d808003c01b), (396,0x1d60e0064828013009104382000c205c02c8140062020), (397,0xeb0700324140098048821c10006102c8140062020), (398,0xdd5e79c4e00f907582f8140098048821c0c205f0278104072018), (399,0x37579e713803e41d60e806c032417c0a004c024410e06102f8104072018), (400,0x7583801920a004c024410e08003081640a0020), (401,0x66e32920eb06f032417c0a0048813803c012), (402,0x3ac1c00c9050026012208003081640a0020), (403,0x6eaf6460f907583401600910470220102061), (404,0x36fdb23d4e85301a20c904882040b805b028013c062005), (405,0xd91ea741d60d00580280124091040818401a005), (406,0x3757b2307c83ac1920c0050024410206102f01700b605002000c4040014), (407,0x3757b23d4ee6e01f20eb06802c0140092048822010206102d80f0040014), (408,0x3757b23d4ee7984e00f907583601a20c904c024411008103081780b805b028013c060005), (409,0x37afb2313803ac15006102d80f00600290100064018005), (410,0x3647a9d07c83ac1b00d00648280122087040818401a005), (411,0x37afb23cf309c01d60a8030816c0780300100064018005), (412,0xdd5ec8f53b9e613803e41d60d8068032414009204882040c205b01e00c0040019), (413,0x1babd91ea773cc27007c83ac1b00d1064826012208804081840bc05c02d8140060005), (414,0x6eac55427013202040b603d), (415,0x3757b2307583241800a004c024410206102c8140080020), (416,0x1d60e0064828013009103081640a0020), (417,0x6a773701600700324140099048821c10007903081640a0020), (418,0x353b9b813803e41d60d806482c0140099048821c0c205f), (419,0x353b9b80b003e41d60e006c03401920a004c821c10006102f816c0a0020), (420,0x33700de06c0340140099048822010e01e), (421,0x6a7737016007c83ac1c00d80680324140099049024410006102f81580a0020), (422,0x7583801920a004882000c205c02c8140080020), (423,0x3ac1c00c9050024410006102c8140080020), (424,0x66e02c014007583801b00d0064828013209104382000f206102f8140082020), (425,0x679b3700eb0700280132091044021c10007903881840be059028013c082020), (426,0x33700eb070032414009104382000f206102e01640a0020), (427,0xeb070032414009104382000f206102e01640a0020), (428,0x7583801920a0048821c10007903081640a0020), (429,0x3ac1c00c9050024410007903081640a0020), (430,0x1ac8cdc05001d60d8064828013209104382000c205f0270104078020), (431,0xd91e7981f20eb0680324140099048821c082031)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 369 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x24112008ca46122e916c8b044d225911c872434218909c83a40b2048fd87943ba1cb8e487163891c40d6c6b22db1668af45682b114d0a5051c28013707fc3c016f0b1855028413509a04b822e10607583981aa0d3065828013809704982100f804601480a004e026 else (if page<2 then 0x469a2cd128892444a1710b28514031fd8fea7b53cb1e50ea274d3a11bb0dd66d23649ac4d506723341988cc265b32c1958ca865332898a0be65622a61514a6e53329894bca5451c28d145ca2451128793c89d84e526c931898a4b925b92d495a4a72531278910487 else 0x615309d80abfd5f02eed758b895c0acb5642b185832bdd5e0aef5762b8d5aaad25672b35594ac855caae1562ab05532a95538a94549aa454c8a5a52ca931496a1e503a8193d29e44e4a7213729b54d826a134297a4b1a53129691347f23f11f68f847b23cd1d08e7)) else (if page<4 then 0x738b93dc5ee297063795bb6dda6ebb755b9edbb6db36d1b66dad6d5b68db44d986c0b5e5adcd6b6b53581abed576aa353da9ad4a6a1b501a6cd2c693b445a1ecf967ab3a999eccb6633315982ca4651b28992cc94649b24990ac8164031f18f4c5a62cb125888c39 else (if page<5 then 0x97bcbc259f2a2947ca2250327b933498a4c325d929491e48524192048fa47b23c91dc8ea4592248ee470e33d18d8c045ba24b124888440a1f30da86ac30e16508783f419e08d0338134075f5af737b33cade4eefc77dbbc5de0ee376a3b41d9cecd7623aadd54e74 else 0x14dda6a524690947fa3bd1d68e7472a38d1be8d7465a31d186893438a17d0aa853428a13d09a84b424a0d502e815409a04501e80d3d99ec4f5278d3c49c74dee6f33759b94dc66e13689b3cd9a6cb310))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 46, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5253 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 366) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5253 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5253) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg366 : ∀ k : Fin 1, 5253 ≤ seedRef (366+k.val) ∧ seedRef (366+k.val) < 5299 ∧ seedMask (366+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (366+k.val)-5253) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 366 ≤ i) (hi : i < 367) : 5253 ≤ seedRef (i) ∧ seedRef (i) < 5299 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-5253) := by
  have h := origin1Pg366 ⟨i-366,by omega⟩
  rw [show 366+(i-366)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5253 ≤ i) (hi : i < 5299) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (i-5253) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 5253+(i-5253)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt1 (i-5253) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg367 : ∀ k : Fin 2, 5299 ≤ seedRef (367+k.val) ∧ seedRef (367+k.val) < 5342 ∧ seedMask (367+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (367+k.val)-5299) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 367 ≤ i) (hi : i < 369) : 5299 ≤ seedRef (i) ∧ seedRef (i) < 5342 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-5299) := by
  have h := origin2Pg367 ⟨i-367,by omega⟩
  rw [show 367+(i-367)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5299 ≤ i) (hi : i < 5342) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (i-5299) := by
  simpa only [show 5299+(i-5299)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt2 (i-5299) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5342, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State2) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs366 : i < 366
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs367 : i < 367
    · obtain ⟨lo,hi,eq⟩ := origin1Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin1Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 63 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 63, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<63) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<63) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State3]
  by_cases h : i<5342
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5342 < 63 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5342) hj
    change Sat f (wantedMask (i-5342))
    rw [q]
    exact outGood f good _ hj
