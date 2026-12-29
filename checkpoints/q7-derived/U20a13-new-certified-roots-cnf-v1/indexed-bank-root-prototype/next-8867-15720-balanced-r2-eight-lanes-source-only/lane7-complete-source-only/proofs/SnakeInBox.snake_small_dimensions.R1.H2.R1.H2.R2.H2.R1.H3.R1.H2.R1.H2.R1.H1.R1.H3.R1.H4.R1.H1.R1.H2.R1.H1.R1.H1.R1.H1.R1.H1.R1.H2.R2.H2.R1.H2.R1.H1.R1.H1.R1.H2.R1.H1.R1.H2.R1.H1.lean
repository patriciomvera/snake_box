import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x6520114004, 0xe005, 0x82408802400a0030010005, 0x83408802400a0030010005, 0x85408802400a0030010005, 0x8883ac100071034014009e03000a0030010005, 0x33cc11107582a006a03000c8030010005, 0xda8679841212807582a006a03000c8030010005, 0x127046005202000c8058010005, 0x2220eb05401a00cc03801800a4010005, 0x148044012005, 0x148064012005, 0x4401a005, 0x13401a005, 0x4400e20500148080022005, 0x2e20cc03601700a004d0180080022005, 0x26005, 0x6402a005, 0x9402a005, 0xd402a005, 0x5300fa071028013402a005, 0x15402a005, 0x12805401a007003001680a4032005, 0x34dc2ac09403ac1620910340100032005, 0x34dc12807803ac19e0cc064830415009104381a0032005, 0xcf309382300a804c0160040005, 0x1a80a404a005, 0x3280a404a005, 0x9402a00d003801800a404c005, 0x6c8b58e14c06601b00b8056028013c09a005, 0xa603300e206502e014009a005, 0x32ec0900090040014006, 0x21c04e017007801e006, 0x4400a00200088038018008, 0x4400c204d0178080022008, 0x8c01e40c20290100064028008, 0x9402a00d00300148098048008, 0x9402a00d003801800a4048008, 0x9402a00d003801800a404c008, 0x40a06a01d00b805800a, 0x42206a01d00b805800a, 0x1d600b, 0x8240b803c010006802800c, 0x8300b803c010006802800c, 0x10481840b603c01d808002800c, 0x27807c02200f, 0xf806c02e00f, 0x2f807c03600f, 0x11e00f, 0x1b22075834010004f0268104040010, 0x184042011, 0x1880b4052011, 0x1880bc052011, 0x3880c4052011, 0x122011, 0x1b22d63838010006102f00e004001f00d806402c014, 0xba015, 0xd9103f41f20eb06482440f8015, 0x66e0130018, 0x3645ac703081680b2019, 0x1ec07601b, 0x66e013c01e, 0x49e01e, 0x3645ac70b003800f206102c814004001f, 0x3f80fc07601f, 0x30817c09e01f, 0x3f81840be01f, 0xcf304401500900438140060020, 0x3645ac70b0038010005e02e013c09a020, 0xb0038010007f030813c09a020, 0x6ea7645ac70a683f81c0080030813c09a020, 0x3645ac70b0038010005c02b814009e020, 0xb0038010006102d814009e020, 0xb0038010006102e01600a0020, 0xb0038010006102f01700a0020, 0x1b22d6385801c008002f01700a0020, 0x1bc0ce027, 0x6798150028, 0x3c80e406a029, 0x2aa12701e4072029, 0x1b5007581c40d2029, 0x2d807c036819009802c, 0xbf05b81fc08003f81f40e005e02700f807602e, 0x36a017007582000fa071034014009e030, 0x5c00e206e03601a00a0030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x162031, 0x34dc0ba05a02b8158034, 0x4ca034, 0x1f407a035, 0x3e81e40ea035, 0x1ba90b083f81f808003e81e40e807202e0160078038, 0x19e612702a0130039, 0x172039, 0x7a03b, 0x3f81f40f603b, 0xbe03f010007d03d01d00b803c, 0x15509380fa03d, 0x24e0e004001820b50580280132040, 0xe004001f20c105a82c0140040, 0xe004001820be05e02c0140040, 0x1a6e0e004001d60be05e02e0140040, 0x4e2040, 0x6c882020eb068813c09a041, 0x67982200a8048021c0a0041, 0x4081c40c2041, 0x4081e40c2041, 0x4081f40c2041, 0x18a045, 0xd4e08a41f00f007583601a00cf054022010e048, 0x192049, 0xeb06e034019a0a0048823811004c, 0x36440eb06d034014009904b824411004c, 0xe603b01b80d0066832811804c, 0x7301d60dc066832412204c, 0x6b203981c4075836c12204c, 0x3980eb068033414204c, 0x7301d80d0066832818804c, 0xd646a6c19804c, 0x1840ba04d, 0x3e81c40da04d, 0x6c034019a09f04c824410e04d, 0x93c19a04d, 0x99019a04d, 0x9c419a04d, 0x6c881d60c9058028012204e, 0xd646a6c19c04e, 0x3591a9bcdc03601700b0050026412208804381840be04f, 0x3881bc0ce04f, 0x5801c008003081780b0050, 0x5c010007103701b00d0050, 0x1b22d6381680ac054, 0x37540f807581840b4059, 0x1b2059, 0x1840ba05b, 0x3f81f40f605b, 0x1f40c205d, 0x6b203980eb06482440c205d, 0xd646a6f370091047821c0c205f, 0x1be05f, 0xd916b1c1c0060, 0x4081e40e2061, 0x4081f40e2061, 0x4081f40f2061, 0x4081fc0fa061, 0x36a1b2107303900cc064, 0x3e81c40da065, 0x1d2069, 0x1d606b, 0xdbe6d3c1e0070, 0x1e2071, 0x3755b7b07c03c80f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x1d6073, 0x9c02000fd07c83ac1920c104c824410e07c, 0x7f01fa0f4075833417807c, 0xfe04001fa0fa076037017807c, 0x37ac1fc08003ac1b807c, 0xdeb6ea41f807c, 0x55a07c, 0xff04001fe0fa077037817c07e, 0xdeb6ea41fc07e, 0x202081, 0x6520114086, 0x648244112087, 0x648264112087, 0x7381dc0d0067832812e087, 0x3ac1b00d006783341920c1054027c132087, 0x27012706601b00c105a8280132087, 0x10007c83c41d60d00648304132087, 0x67832418e087, 0x64019a0c90580280122088, 0x6601b00a004c8258128088, 0xcc03e41920c1050026412c088, 0x8741dc0eb068033c124089, 0x1d608b, 0x8c41a00b0050024812208c, 0xe603b01b80d0066832818808c, 0x9903980eb06e034019a08c, 0x33412208d, 0x14208d, 0x6c01e00b105702b0150090, 0x7341a00cd0580280124091, 0x8003c41d60cd0580280124091, 0x1a9cca403ac19e0c906082a0132091, 0x304142091, 0x788304162091, 0x688334192091, 0x788344192091, 0x21d07703781a00cf06302e8158092, 0x6c8b58e093, 0x1ba095, 0x304142099, 0x7c8304172099, 0x49e09e, 0x30414209f, 0x7f830417e09f, 0x17a0a1, 0x1ba0a1, 0x1d60ad, 0x1d60af, 0x7c01e20ee07603a01a00b0, 0x7c02000f107703b01a00b0, 0x6082fc1720b1, 0x26407f830417e0b1, 0x8083c41820b1, 0x4ca0b4, 0x7c83041720b5, 0x1d60bb, 0x3f41820bd, 0x15509c01820bd, 0x8083e41e20c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x8083fc1fa0c1, 0x7483641920c5, 0x68833c19a0c9, 0x78834419a0c9, 0x7c02000f907883ac1a00c9, 0x1d60cb, 0x3f41ba0cd, 0x7c02000f107703b01d00d0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x6c8b2920eb, 0x69bb3ce0eb, 0x34d80eb, 0x369c0eb, 0x8083f41f20f5, 0x5560fa, 0x55a0fc, 0x40a10f, 0x410111, 0x418111, 0x422111, 0x42a111, 0x432111, 0x410119, 0x41a119, 0x41a129, 0x428129, 0x42214d, 0x42a14d, 0x408161, 0x410161, 0x418161, 0x420161, 0x430161, 0x41216d, 0x40a16f, 0x418171, 0x422171, 0x428171, 0x41217d, 0x40a17f, 0x448191, 0x44a199, 0x4521b1, 0x4621c1, 0x4601c5, 0x4381cd, 0x4421cd, 0x4521cd, 0x45a1cd, 0x43a1cf, 0x4381f1, 0x4401f1, 0x4521f1, 0x4601f1, 0x4381fd, 0x4481fd, 0x4501fd, 0x4581fd, 0x43a1ff, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3755b23, 0x36f5b4f, 0x36f9b51, 0x37adbab, 0xdeb83ac1c00c1, 0x36440eb07001f40e205b0280050022008, 0x6c8839c160075838019a0c904001600a0020, 0x36440eb06f036019e0cd06482e0140099, 0x5802000eb070032418208002e0140040019, 0x55416103c81840a001900a0044018008, 0xdeb05802000eb070032410007c03c81740a0020, 0x6f582c010007c03ac1c00c905c028013208804001f00a0020, 0x7381d60cf066832411c087, 0x1baa0b003e01d60e004001fc0a0020, 0x37ac10007c83ac1820b005002040e2061, 0x375416007c03ac1c008003e814009e020, 0x37540f8075838019807d038814009e020, 0x7583801820a9, 0x5841f80fa04001f40e206802e014009e04d01e008002800c, 0x75834019e0c90500244118087, 0x1d60e0066832418209103e81c40a0020, 0x33702aa068030412208c044021c0c2021, 0xeb07003341920c105802440e2050, 0x1bd60b083ac19a0c9060824410007c03881a00a0030]
def ts : List Step := [⟨0x5801d60e0066832418209104001f00a004c,41,0xd8010a027c04101180116043c038007301c0028004c809b024a03ac07300480272029808e80e9023e048407680e700fe04dc05e80b50176029407400b10246023409201270250048008f00ea⟩, ⟨0xeb07003341920c104882000e2050,46,0x1d007a007a00ec04300410092011003c013c009004ec03f813701760140093009a01cc026c0268135027004e405e80b5014c0474074811f0242048c05280e80162023409201270250048008f00ea01da039c02b813a⟩, ⟨0x75838019a0c906082440e2050,62,0x7c0004001a01b400d0017001601c805980590074043808d80390138045c0338098013e01a804700a4027a04e807000a0014204e002800e401be026409280eb024c0268073009b0000013409a8139017a02d4053011d01d2047c0908123014a03a0058808d0248049c0940120023c03a807680e7⟩, ⟨0x4600f20610148080032005,3,0x8c0058011⟩, ⟨0xd91073038819807583a419a0c9050026412204c,15,0x2b803880db018201d003b007301c8037c09180a6014a03a005880bd⟩, ⟨0x3ac1c00cd0648304122050,72,0x10c0170055005b009e0188068005900f601f403e0140007404fc07b00fd0266032c08400a0013002280858114020e035c06b00d5014802e005900ad017202f004b013e027201fc09b80bd016a029805d80e401ca03b40738099024a03ac04d00e6013603000468120023c03a800000a501d002c408e804d026a03a408f8121024604900938128⟩, ⟨0x75838019a0c906081f40e2050,73,0x3b007404a4095805e002401d401300240218013005f809201b802b003c809300fe0230043005500a601580258049011e022406480d201c4038c0728122018002940050050024c0268073009b006a03dc078810401e603fc07a000e009a04d4019008d02400478075001f02820004014811c023a03a408f81210246004000000e80248049c09400b1⟩, ⟨0x1b2208883ac1c008003881a00a004f0180080018008,15,0x210023801500700120002808d02400478075000001d002c407f80f4⟩, ⟨0x5801f00f007583801b80d0067832418208804001f00a0020,30,0x43006e0092045c097009f01b4028c0988098011a048008f00ea0242048c05280e80248049c058813500de028009400990136049407580e6⟩, ⟨0x3ac1c00d006683241820a004402000e2050,67,0xec043803a009402bc046012a0150042005f8110022c045404f80d80288032406900e501be030004b80ff01e8038005001420132049407580ac00fe050c01a800e00a0049804d00e601360028026813500640234090000c003e0504000802902380474074811f02420040000011e01d4048c05280e80248049c09400b1⟩, ⟨0x1d60e006803341920c105002000e2050,57,0xec0130027c04e813f022a00e805800a7028a01fc0a180e501800294006000a00a0049804d003501ec03c4007004d026a00c80468120023c03a800f8141000200a408e011d01d2047c0908123002000000740124024e02c406980e00140050809400990136049407580e6⟩, ⟨0xdeb03ac1820b005002040e2061,9,0x980264023805200e6013604940758127⟩, ⟨0xeb07003341920c105002000e2050,37,0xdc00fe05180a1800c00140140093009a01cc026c0070032011a048008f00ea006a007c0a080010052047008e8010000003a0058804d026a03a408f8121024604900938128⟩, ⟨0x75838019a0c906082800e2050,27,0x42408b80b7013e051c0520148019203280468124024e048008f00ea026a050404b80e00140050809400990136049407580e6⟩, ⟨0x3ac1c00cd06483040e2050,57,0x5400a201f0026001b00b200700048025002c001c02e803a0188030806281490284041007b810001e603c40780035001c0140093009a01cc026c0060032011a048008f00ea0014007c0a080010052047008e8010009a04d4074811f0242048c00000e80248049c09400b1⟩, ⟨0xdd505f02020f1075830410007d03d0170078035,9,0x5b00c2026006b00d501cc026c09280eb⟩, ⟨0x6ea82c20f107583401820b0054028012008003e81840a004f,56,0x10a0064032006302140450066014b007800b0015001301a0016402f811a007c00a0033802d006600d00348021008603d808280f201fa03f007f00e401ca025407680e7014a0030019000a003e0004014811c023a004002680e9023e0484091800001d004900588089⟩, ⟨0x3ac1c00cd06483041600a004001f40a004f,40,0x7402ac06a803b02660120024814c014a04d4019001f02820004014811c023a03a408f81210246004000000e80162037404b014a0134039804d80eb0112023409201270250048008f00ea⟩, ⟨0x2020eb070030412008003e81c00a004e,53,0x52008001080140020006600d0010804301e403bc080810601fc03ec09880a301ae035404a8099024a02940060032011a048008f00ea0014007c000802902380474008004d026a03a408f81210246000007401240162025804d01270250039804d80eb⟩, ⟨0x1d60e006683241820b005002000fa050,55,0x3c807f0021009400c00460130017e044008880cc029c02b003f814d0192034807200e50180029400600320014007c0a080010052047008e8010009a04d4074811f0242048c00000e80162037404b014a0134039804d80eb0112023409201270250048008f00ea⟩, ⟨0xeb07003341920c105002000fa050,50,0x54803d00fe00fc0998098015600e8043012c009203fc07a0043019e015c0a78125014a04d4019001f02820004014811c023a03a408f81210246004000000e80162037404b014a0134039804d80eb0112023409201270250048008f00ea⟩, ⟨0x2aa0e004001fe0f906082c0140040,8,0x234031006800c600c8019406a0067⟩, ⟨0x75838019a0c906082800fa050,64,0xcc0344067005800b20018021805702a2042801d011401a802ac06f00a300ce0260048806c012002900a800c90194034807680e701320494052800c00640234090011e01d4002800f8141000200a408e011d0020013409a80e9023e0484091800001d0049005880dd012c052804d01270250039804d80eb⟩, ⟨0x7f82c010007c03ac1c00c906082c414009904001f00a0020,26,0x5100cd014602300978131009604b807280e70132048008f00ea0130039804d812501d6029c05280e80248049c09400b1⟩, ⟨0x3ac1c00cd0648304140050,71,0x94027001a00b2046c033806b02a600e809f80ff01ee03d807a00f10086025002b809801c2033006f01130232045c08a809f01c0035805000a102a4039007280ed01ce026409280a500640234090011e01d4002800f8141000200a408e011d0020013409a80e9023e0484091800001d0049005880dd012c052804d01270250039804d80eb⟩, ⟨0x2020eb070030412008003e81c00a0019,39,0x4b40998098029c035407680e7024a0030019008d02400478075000a003e0004014811c023a0040026813501d2047c0908123012c0268073009b01d6004400000e80248049c09400b1⟩, ⟨0x75838019a0c906082000fa050,49,0x37005c00bc010802a01e403f007f012c02aa0030019000a003e0504000802902380040026814a007a017409a80110074030808e80e9023e0484091800001d002c4044808d0248049c0940120023c03a803100c4018a055007680e7⟩, ⟨0x3ac1c00cd06483040fa050,71,0xb80040021005603d40780003000401b4059801a021a0164089011a01bc019c04c006c012002900ab00620112039006f80ed01ce04940060032011a048008f00ea0014007c0a0800100520470008004d026a037404b014a0134039804d80eb016c0320062003d018a004401d00c202a80474074811f0242048c00000e80248049c09400b1⟩, ⟨0x1d60e00668324182050,58,0x3004300ae016406600b40226043808b809e01ac02800ab803a0184032006380b602a8037404b014a001400c8006001f0282039007280e70052026409280eb0134039804d808d0240047807500a50002004000000e80162047008e804d026a03a408f8121024604900938128⟩, ⟨0x10107583801a00cc06082000fa071028013c040010,43,0x16809b00590028011408d8046014603b803380d901b000c409a00ed01ce026409280eb001a000007400b100f001dc0468120023c03a802801260134039804d804d026a03a408f8121024604900938128⟩, ⟨0x36440eb06603241820a8050024410007103601a00a004e,21,0xf70204006002a803a00ae02e803f007f023c03a800000a501d002c408e80e9023e04840918097⟩, ⟨0x8083ac1c00c9060828012208003e81c40a0020,48,0xb404d802c8014008a046c0338046014603b803400d901b0056409a015a00f2014007680e70132049407581260134039804d804d026a03a408f8121001a000007400b100f001dc0ac0123011a04900938128024004780750036⟩, ⟨0x4041d60e0064830414009104001f40a0020,50,0x42805c0110013802d814b00b4016408d810500ce03f001880a301dc04cc04c007e01ae035806a80bc017c02580ad803601da039c04c812501d60268073009b009a04d4074811f024201e003b81580246023409201270250048008f00ea⟩, ⟨0x1b50075833010007d03881700a004d0148080022005,5,0xf00aa01e401a8050⟩, ⟨0x2020eb07003241820a004001f40a0020,65,0x14b00b2018002f811b004e00cc0338022008601a008280f2029803f007f00fb014603b809980cf01ae035806a814e012c0574005001f02b8025401480ed01ce026409280eb024c0268073009b014a0004008000001d002c408e011d009a04d4074811f024201e003b81580246023409201270250048008f00ea⟩, ⟨0x10107583801920c104001f40a0020,35,0x5540ae803a003e030805d815e0052049804d00e601360004008000001d002c408e011d009a04d4074811f024201e003b81580246023409201270250048008f00ea⟩, ⟨0x6ea84220eb06602000e206c03401700a004f,22,0x490081003c020c07c810301c4038c0910120024c0268073009b000003a005880770246049008f00ea⟩, ⟨0x3ac1c00c9060828012208003e81c40a0020,46,0x2a80570208020007d00c3003a021801d00470096012409600fe02c004d00ad007900a0049804d00e60136000008e804d026a03a408f812100f001dc0ac0123011a048008f00ea02be029805280e80248049c09400b1⟩]
def os : List (Nat × Nat) := [(316,0x5801d60e0066832418209104001f00a004c), (317,0xeb07003341920c104882000e2050), (318,0x75838019a0c906082440e2050), (319,0x4600f20610148080032005), (320,0xd91073038819807583a419a0c9050026412204c), (321,0x3ac1c00cd0648304122050), (322,0x75838019a0c906081f40e2050), (323,0x1b2208883ac1c008003881a00a004f0180080018008), (324,0x5801f00f007583801b80d0067832418208804001f00a0020), (325,0x3ac1c00d006683241820a004402000e2050), (326,0x1d60e006803341920c105002000e2050), (327,0xdeb03ac1820b005002040e2061), (328,0xeb07003341920c105002000e2050), (329,0x75838019a0c906082800e2050), (330,0x3ac1c00cd06483040e2050), (331,0xdd505f02020f1075830410007d03d0170078035), (332,0x6ea82c20f107583401820b0054028012008003e81840a004f), (333,0x3ac1c00cd06483041600a004001f40a004f), (334,0x2020eb070030412008003e81c00a004e), (335,0x1d60e006683241820b005002000fa050), (336,0xeb07003341920c105002000fa050), (337,0x2aa0e004001fe0f906082c0140040), (338,0x75838019a0c906082800fa050), (339,0x7f82c010007c03ac1c00c906082c414009904001f00a0020), (340,0x3ac1c00cd0648304140050), (341,0x2020eb070030412008003e81c00a0019), (342,0x75838019a0c906082000fa050), (343,0x3ac1c00cd06483040fa050), (344,0x1d60e00668324182050), (345,0x10107583801a00cc06082000fa071028013c040010), (346,0x36440eb06603241820a8050024410007103601a00a004e), (347,0x8083ac1c00c9060828012208003e81c40a0020), (348,0x4041d60e0064830414009104001f40a0020), (349,0x1b50075833010007d03881700a004d0148080022005), (350,0x2020eb07003241820a004001f40a0020), (351,0x10107583801920c104001f40a0020), (352,0x6ea84220eb06602000e206c03401700a004f), (353,0x3ac1c00c9060828012208003e81c40a0020)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 316 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x25c12b895847822b10ac7883c31c70db06a234e1a68d2865031e1830bf05ee2961440a1c4fc26b13408184021fd0f387583741660af854029e10a082040c1f80e6072037c1aa0d406903441a00c805d82e413e09b04101f00de061023811807603301880c0052028 else 0x51f28f5466a31517a871432a134fe27c53d69e74f2276d3a29cf4caa5b12828f147823b91d88e9473a36d1ac8d0465221d0e8859427a10d0848163de1e9cf0a77a3a21c64e307173861b40d6267d3329958c7e5e02aa9550a9a54029e94e8a7253828c13a89c24d1) else (if page<3 then 0x76c3b15d84ec07593a95d3ae9c745390dc80e34719b881c34ddc6dd36c9b5ad946bdb5cdaded6969034759e0ce1662b2fd936c9864732118fec7161cb0c185ec2d61530817e4bd55daae85706b805bb2dd56deb2158aabf95f4ae8570ab61580a8652aa94d49ea4d else (if page<4 then 0x981cc066012ff97f4b8a5c329494949e24ef26e936c9b24d726a931c96a4ad25191cc8da469232918c8c245f22e91048623531928c0c58a2bf15d89a4492247122890c48223f0fb87d43b61510a5843c21210107d83d41ca0b6fd07e33ebdf48fa17b13d51e36ef0 else 0xb10587ec3d61db0e5866c2b608b01d74eb955c3ae0d702b6359bac9562eb0f557a3c51ce8e5470a35d1a68cf466a32d18e8af455a1ed0b283d41ca0dd06a8313ff9fecfee7f53ca9e44f1e78b3c49d8ceae70b3669ad4cfe67331b98d4c6662330c))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5241 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5241 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5241 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5241 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 40, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5241 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 296) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5241 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5241) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg296 : ∀ k : Fin 1, 5455 ≤ seedRef (296+k.val) ∧ seedRef (296+k.val) < 5499 ∧ seedMask (296+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (296+k.val)-5455) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 296 ≤ i) (hi : i < 297) : 5455 ≤ seedRef (i) ∧ seedRef (i) < 5499 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-5455) := by
  have h := origin6Pg296 ⟨i-296,by omega⟩
  rw [show 296+(i-296)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5455 ≤ i) (hi : i < 5499) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) (i-5455) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 5455+(i-5455)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt6 (i-5455) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg297 : ∀ k : Fin 4, 5499 ≤ seedRef (297+k.val) ∧ seedRef (297+k.val) < 5545 ∧ seedMask (297+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (297+k.val)-5499) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 297 ≤ i) (hi : i < 301) : 5499 ≤ seedRef (i) ∧ seedRef (i) < 5545 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-5499) := by
  have h := origin7Pg297 ⟨i-297,by omega⟩
  rw [show 297+(i-297)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5499 ≤ i) (hi : i < 5545) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (i-5499) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 5499+(i-5499)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt7 (i-5499) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg301 : ∀ k : Fin 5, 5545 ≤ seedRef (301+k.val) ∧ seedRef (301+k.val) < 5584 ∧ seedMask (301+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (301+k.val)-5545) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 301 ≤ i) (hi : i < 306) : 5545 ≤ seedRef (i) ∧ seedRef (i) < 5584 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-5545) := by
  have h := origin8Pg301 ⟨i-301,by omega⟩
  rw [show 301+(i-301)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5545 ≤ i) (hi : i < 5584) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (i-5545) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 5545+(i-5545)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt8 (i-5545) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg306 : ∀ k : Fin 1, 5584 ≤ seedRef (306+k.val) ∧ seedRef (306+k.val) < 5629 ∧ seedMask (306+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (306+k.val)-5584) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 306 ≤ i) (hi : i < 307) : 5584 ≤ seedRef (i) ∧ seedRef (i) < 5629 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (i)-5584) := by
  have h := origin9Pg306 ⟨i-306,by omega⟩
  rw [show 306+(i-306)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5584 ≤ i) (hi : i < 5629) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh9) (i-5584) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 5584+(i-5584)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt9 (i-5584) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg307 : ∀ k : Fin 9, 5629 ≤ seedRef (307+k.val) ∧ seedRef (307+k.val) < 5665 ∧ seedMask (307+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (307+k.val)-5629) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 307 ≤ i) (hi : i < 316) : 5629 ≤ seedRef (i) ∧ seedRef (i) < 5665 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (i)-5629) := by
  have h := origin10Pg307 ⟨i-307,by omega⟩
  rw [show 307+(i-307)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5629 ≤ i) (hi : i < 5665) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10) (i-5629) := by
  simpa only [show 5629+(i-5629)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt10 (i-5629) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5665, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State10) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs301 : i < 301
  · by_cases hs296 : i < 296
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs297 : i < 297
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs306 : i < 306
    · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin8Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs307 : i < 307
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin10Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 38 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh11) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 38, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<38) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<38) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State11]
  by_cases h : i<5665
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5665 < 38 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5665) hj
    change Sat f (wantedMask (i-5665))
    rw [q]
    exact outGood f good _ hj
