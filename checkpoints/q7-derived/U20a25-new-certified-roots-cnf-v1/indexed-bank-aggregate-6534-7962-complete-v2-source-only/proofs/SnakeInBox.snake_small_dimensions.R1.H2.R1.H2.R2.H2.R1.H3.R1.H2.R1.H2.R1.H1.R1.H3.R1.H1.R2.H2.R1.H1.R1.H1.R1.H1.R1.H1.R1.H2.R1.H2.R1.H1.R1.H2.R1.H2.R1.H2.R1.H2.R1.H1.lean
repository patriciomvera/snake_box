import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0x34012005, 0xc8044012005, 0x248064012005, 0x94012005, 0xe804401a005, 0x26804401a005, 0x16807401a005, 0x23004100c8058022005, 0x6bd023811806b035008203700e8064022005, 0x6bc828204100e8064022005, 0x69b02380c002e0078022005, 0x19a208c0260070037010007c022005, 0x37ae09802e016008202000e8064028005, 0x6402a005, 0x35e99a208c03cc0920410100074032005, 0x4600f204901c0080032005, 0xcd104601300580248104040005, 0xb404a005, 0x65d8280110087030012004101e00e006002000f0030010006, 0x24c06601700a004e006, 0x4400600200088038018008, 0x4400a0030010004401c008, 0x46007002000c8058028008, 0x19a208c0260070037010007c028008, 0xcd1046013005801c0080028008, 0x2c806402e009, 0x112009, 0x4700b803c010007402800c, 0x37561fc06e03541800bc03e0104070030016809004000c, 0x6f5c0d803c01800b404800c, 0x2e807403600d, 0xd36652004a00d, 0x11a00d, 0x4780bc03e010007c02c00e, 0x17807c02200f, 0xbc04e00f, 0x65d8120010, 0x34d8140060020008203c01d0080032011, 0x1a6c02080e8062011, 0x8140f207202d0164032012, 0x7803901800b405902b0150090012, 0x41a07202d01580a8012, 0x32ec013, 0x4600b0038010006402c014, 0x8c01e40ae03801b8080032014, 0x8240e803c01c00c8048014, 0x8340e803c01c00c8048014, 0x9b02d807c03801b80c804c016, 0x9b02d80ec03e01c00dc04c016, 0x1b807c032017, 0x2b80dc032017, 0x3b80dc066017, 0x3b80fc06e017, 0x12e017, 0x6688130018, 0xd360300042019, 0x3a81c00d80438180082019, 0x2c8154092019, 0x2c815c092019, 0x308164092019, 0x3c8164092019, 0x3081640aa019, 0x3c81640aa019, 0x3081640ae019, 0x3c81640ae019, 0x3c81840b2019, 0x1af407981e40b2019, 0xd7901e40b2019, 0x49601a, 0xce8092c03c01c, 0x668813801c, 0x92c03e01d, 0x10407a01d, 0x3e81740aa01d, 0x13a01d, 0x674013c01e, 0x2080fc06e01f, 0x3f817c09e01f, 0xa0030010004101e00e005e020, 0x14003f81c408203c01c00dc060020, 0xa0030008203e01e00e0060020, 0xa0030010004101e00e0060020, 0x37560fb06001ec0e204101f00e0060020, 0xa0030010007d02080e0060020, 0x50018008002080f8060020, 0xa0030010007f02080f006e020, 0xa0030010004101f00f0070020, 0x1a6c0a003000f207102080f8074020, 0x37afac8d4d86401600a0048823811007101e00c005a024, 0x9b02d80ec03e01c00dc064026, 0xc405e027, 0x1dc0ce027, 0x14e027, 0x1a3e053821c05c028, 0xd3602c4122028, 0x152029, 0xd3600e805c02c, 0x68f805c02c, 0x67f015802c, 0x1b406202d, 0x10407a02d, 0x3e81c40da02d, 0x15a02d, 0xd36010407a02e, 0x68f815c02e, 0x2080fc06e02f, 0x1a6c0388104074031, 0x162031, 0x7a033, 0xe6033, 0x68f816c036, 0x3f810407e037, 0x5e010007903b01600aa038, 0x5e010007903b01d00d0038, 0x172039, 0x1a6c06002e808003a, 0x2f407e03e01ec0b403a, 0x2f40fa03f01ec0b403a, 0xd3668fc17403a, 0x674049603b, 0x5f010007d03d01d00d803c, 0x1f408203d, 0x17e03f, 0x4081c40c2041, 0x4081e40c2041, 0x4081e40e2041, 0x4081fc0e2041, 0x4081f40f2041, 0x4081fc0f2041, 0x5400e00600288138098048, 0x6a68190048, 0x192049, 0x1b22d6381680ac054, 0x35edac706b03500ac054, 0xd7a03cc0ac054, 0x6bc80ac054, 0xd7a6b1c1a8054, 0x1740b2055, 0x1e40ea055, 0x2ec07e03c01dc0cc056, 0x1dc0b2057, 0x4081840ba059, 0x4081e40ee059, 0x1b2059, 0xd906bcc1b405a, 0xd916bd41b405a, 0xd926bdc1b405a, 0x674049605b, 0x1ba05d, 0x1be05f, 0xf004001c20dc06c0340140060, 0xf004001c20de06e0360140060, 0xd9103cc1c0060, 0x92c1c2061, 0xda86c8c0cc064, 0xe6065, 0xe6067, 0x1d2069, 0xd9083e01e00ea03c01c80e006a, 0x36460f007501c80e006a, 0xdbf6c841d40e906482a40e006a, 0x36fdb4f07803a80e006a, 0x1b5107803a80e006a, 0xdbf6d441d406a, 0x34d806b, 0xdbe6c841e0070, 0xdbf6c8c1e0070, 0x1b7d07c03c80f0072, 0x1b50d9183e00f0072, 0xdd56df41e4072, 0x6ea3642072, 0xea073, 0xee073, 0xf6073, 0x1e6073, 0x1f40f2075, 0x6b241f0078, 0xdd56c841f0078, 0x6dfc1f0078, 0x27e133092c19807a, 0xdd587f02000f307082f013a07c, 0xdd587f02000f307882f015a07c, 0x6eac3f8100079837017807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x202081, 0x69b0124086, 0x1e20e806c03241600a90500244110087, 0xf106c03241600a90500244110087, 0x7903a81d00da06c03401920b00548298110087, 0x22507403601a00c905802a4110087, 0xe4039c1b00d006482a4110087, 0x548244112087, 0x6482a4112087, 0x4f824411e087, 0x57824411e087, 0x57827c11e087, 0x29c11e087, 0x31c14e087, 0x6401a00b00488238118088, 0x6401a00b00500244118088, 0x6401a00b0050024411c088, 0x3500e805802a414c088, 0x7201d00d8068032418c088, 0x8741e20ea05d02c415208a, 0x34d808b, 0x6701b80bc050027412808c, 0x56827412208d, 0x50827413608d, 0x8901dc0be05802bc14c08e, 0x8c41dc0be05802bc14c08e, 0x688334192091, 0x68833c192091, 0x708344192091, 0x788344192091, 0x7883841a2091, 0x65db292092, 0x136093, 0x172095, 0x7601f00d906b0350190098, 0x7601f00e006c83581a8098, 0x2e4152099, 0x49609a, 0x92c13e09d, 0x7e83841ba09d, 0x7f83841be09f, 0x7882c415e0a9, 0x2e416e0a9, 0x3041720a9, 0x3e41720a9, 0x7483941920a9, 0x68f815c0ac, 0x7f83c41de0af, 0x4ce0b6, 0x17a0b9, 0x1ea0b9, 0x67404960bb, 0x7f01fa0fa07a03b01b80bc, 0x3fc10007f83cc1bc0be, 0x4940c0, 0x27e133092c1f40cc, 0x4fe0ce, 0x8083841b20d1, 0x1e60d5, 0x1e60d7, 0x67404960db, 0x8083f41e20e1, 0x8083fc1fa0e1, 0x21d07903a81cc0e4, 0x23007903a81cc0e4, 0xda86b1c1e60e4, 0x1e60e5, 0x6eab6460ea, 0x34d80eb, 0x8083f41e20ed, 0x8083fc1fa0f1, 0x1f60f3, 0x6c8b58e0f3, 0x35e40f3, 0x6d3b6420f3, 0x41010f, 0x41810f, 0x422111, 0x37ae111, 0x408119, 0x420119, 0x42a119, 0x37ae119, 0x37ae11d, 0x40a11f, 0x37ae11f, 0x40a127, 0x40a137, 0x37ae137, 0x408141, 0x410141, 0x418141, 0x420141, 0x428141, 0x37ae141, 0x422151, 0x40a177, 0x41a179, 0x428179, 0x430179, 0x41817b, 0x37ae17d, 0x438191, 0x440191, 0x448191, 0x44219d, 0x44a1a9, 0x4601c9, 0x4401d9, 0x4601d9, 0x4401e1, 0x45a1e1, 0x4381fd, 0x4421fd, 0x4581fd, 0x4601fd, 0x43a1ff, 0x4601ff, 0x3345977, 0x33a19a3, 0x34d99d1, 0x347d9fd, 0x358da9b, 0x3641ac7, 0x3755b7f, 0x37adbab, 0x3640073, 0x36460f807501e00e406a, 0x6f5c0c20550208074032005, 0x119035012008203c01d00c005c02d00e8044010005, 0x8e816409003c01800b40400140088030010005, 0x364bb23, 0x19d0cd10384142091, 0x1a6c08c03001740980480160074005, 0xdd587f82000f3070830013e04101e00e0060020, 0x11883fc1e20be05802bc14c08e, 0xa0030010004101b80c003e011, 0x347c23106d03401600a004d8244110087, 0x36a1b21d7a05e01e608003c81a00b0041, 0xdd503e01e60ea06d01680b2019, 0xa003000fe06102080f006e020, 0x21906002000e805802080f00700370120080032014, 0x37ae07301e00e0048014, 0x43008003c81d00b405802a00e006e012, 0x1a6c08003c81e20e105c82a40f4031, 0xd1f674049611c02e010407e03c01b8080028005, 0x369c073, 0x68f841207402080fc07803801b805c028005, 0xd1f03fc1bc0b0050027c138096048823811002d, 0x1a3e0c885001e40f107503401800ba05802a411008702080f0070020, 0x1a6c07902e4152058, 0x13605b01d808203801b80c803e019, 0x34d811907902e4152079, 0xd36050018007903880f0070020, 0x34d80f205c82a40f203f, 0xdbfe8fb3a00f206002d808203e01c0080032005, 0xdebe9b01e40b905481e407802e]
def ts : List Step := [⟨0x6f5f4d80f205c82a40f203c,70,0x9200c1019803600510084026c0218054014c00ec0480062802b009a01bc019805b006401700ac00c3028000980410090010202f0014006d00b0014802c811a02280298016013200e00108020003e0074010c0800091012401140a9009501f0055c0ab0000017a0370070807800ea01e407780f2007200e0070013301ce039803a0134⟩, ⟨0x69b01e40b905481e40e403c,44,0xec053004100810178029c02c005200b2048008a80ab005600a4016013200e800e402100400074010c0800091017a0370070807500f203bc0490045007003800998152012a03e007900e70268055809c8159⟩, ⟨0x36fdb4fd90e9b01c20d80648300152031,21,0xbe0280009805180a2005001b00368100014c04c8099807500f203bc09a00c4017a037007080f2⟩, ⟨0x69b01e40b905482440f203c,63,0x1cc03f809f0146030005f80d8028001800530061018802b408e811700bc016c089811500a4056c0a70084026c021807f813902b20108020003e02ae00000490045012a03e001d0043020002f406e00e10122054801c803801c004cc03a806f015c05680ab007400e001e0077807901e4039c09a00e6⟩, ⟨0x34d80f205c82a40f203c,66,0xb0026004a00540ae00050042016c084802f0226044808c0116022a01480ad814e00de02b8056809e02b4021009b008601fe04e40ac806101b604c80380001001e0108020003e0074010c0800091012401140a9009501f0055c0ab0000017a0370070807800ea01e407780f2007200e0070013301ce039803a0134⟩, ⟨0x68f81e40ea07083681b00c905802a414009b0488230110087,10,0x7480c101f603080920122024e032c0a280d8⟩, ⟨0x1a6c07902e4152079,63,0x15802e00900062054c08d0114027203fc043013601080578069014000c0009800e000d003200cc023804800c80128033006900dc05740ab0154007400f8020004200860400099006100e800e404a80f800ea04d4038007801de01e4073000f000002f406e00e101e4039c01c00e0026604d00488152⟩, ⟨0x37560e106c03001780b6050027412808c02080f4070037017808003e016,22,0x950099024a025c05e00d100460158071802500b802e4018807b00dc026c07901110228046809c804e⟩, ⟨0x6c874d80f207082e415a0a904e8244048016,48,0x196054406d00a700d802a4029014a02c001880690068020001d007680dd0072003c000003801c002440a9006000c2050009980c3017a0370070811a027202cc074015f009c011c026007000f0039803a807901de03c809a00e7⟩, ⟨0x3643a6c07903841720a904e8244048016,46,0x66015101b4029c03600a900a4052803300c600c803a80b0804e008e01300800074007201d409a807000f003bc03c80e6001e000001c00e000c001840a001330268030c05e80dc01c203c8073811a027202cc074015f⟩, ⟨0x347c14007903c41d40e106002e81600a9050024411c08702080f0070020,4,0x198054406d00c3⟩, ⟨0x1babd646a6c1b80d506002f01600a0048823811007102080f0070030016809004000c,7,0x7809680670246007c02d0139⟩, ⟨0xd3603c81c20c805c82a4122009,63,0x188035816400a401b005001630114024c09d80c5011602580a5004d003a0128024804802c404680878139016604dc09b00840036001400100040200029803a00ed0072025407c007500e001e0077807901cc003c000003801c00548059015f01d001800308140026604d006180bd01b8038407900e7⟩, ⟨0x3757a6c070830016009f04b024411007101e00e006e020,23,0x54003180e400d602ec029005100d801d403c00ef00f205000998134023404e407100c5017a037007080f2⟩, ⟨0x1b21d3603c81c20b90548244078008,42,0xa700a0014605980b180c5009a00dc00c80180234043809c80b30200029803a003900ea01c003c00ef00f2039800780000070038005a015f01d001800308140026604d006180bd01b8038407900e7⟩, ⟨0x36400da06401680b2019,7,0x22401d803c010804d80490137⟩, ⟨0x69b01e40e106402e4152091,33,0x19008e01280b3816500e800e403a807000f003bc03c80e6001e000005e80dc01c2043809c80b302d0054807c009501e4039c01c00e0026604d0074015f⟩, ⟨0x34d80f207083201720a9,54,0x56814f0056041c084005200280128010008b008e00d00060003001a0024014002602d20468087810e021404e40598168005804c803a00e80072011804a80f800ea01c003c00ef00f20398000800f000002f406e00e101e4039c01c00e0026604d00a9015f⟩, ⟨0xdebe9b018009803c01800b204801e00e006e011,32,0x294004c0150063011601ac006003400a40034004811a021e043801601320072025403c000f000002f406e00e1007004cc014007500f203bc0790134⟩, ⟨0x35e5a6c06001e00e406002c812007803801b8078032011,32,0x54022c01a000c001204f809e806300d601480058006008e02980160132026600e404a8078001e00a003a807901de04d00018000017a037007080f2⟩, ⟨0xd3603e018009803c01800b204801e00e006e011,28,0x23204340290019009c05b0049013a016604e40b58039012a03e0007802800ea01e40778003000002f406e00e101e400e00998134⟩, ⟨0x69b01f00c005b02600f006002c8120070011,48,0x106013c040008d000e01740470144002e0058011803102a6046408d810902380440089810d0218042c01200190066011c035804a00d201b80b68003005000e403a807000f003bc03c800f000002f406e00e101e400e00998134⟩, ⟨0x1a6c07903841720a9,38,0x6480ce018003a407e00c2024e051406c014000c000980b700c4010a05a804d8100026404cc030807401c003a007300f800f003bc03c8134017a037007080f201ce02440a9015f⟩, ⟨0x1a3e07903a81b40d806803241600a9050026c122087,9,0xc9019c030007480fc0184049c0a280c3⟩, ⟨0x69b01e40c905c82a4140091,57,0x7600e2015402a007d00d80480050002b015e03cc05a80f401ae03580b800bf014c00b0099007401d800e4038007801cc046809c80b301240224020803f007405bc080009100ea01e4077815200700380099809501f004d0074015f00c0018406180bd01b8038407900e7⟩, ⟨0x34d826607c03441920c004881e00c205602a00e006e020,33,0x7600e2015402a007d00d80480050002b015e03cc05a80f401ae035806c8100014c00b0099013300ea01e4077811a027202cc0490089012a03e00790134⟩, ⟨0xd3605002380c0030816407e03801b80c0040014,15,0x23c0a6805300d201ac03a807801de01e409a0000017a037007080f2⟩, ⟨0x69b01e40c905c82a4122030,56,0xbc00c406000330144011c03e804a00dc01580290173014c003c00000b4021e045008d013901660248044809501f0018003080c302e4010401f803a02de04000488152017a0370070807502be01c003c00ef00f203c801c803801c004cc09a00ec01cc039c0740074⟩, ⟨0x34d80f206482e4152091,60,0x11e014000e804a0090034c01100ca0248017c06400c101800288036017402e405c4053007401d800e4038007801cc003c00000b4021e046809c80b301240224020803f007405bc080009100ea01e4077815200700380099809501f004d0074015f00c0018406180bd01b8038407900e7⟩, ⟨0xda86c8c1f0078,4,0x138027804e80aa⟩, ⟨0xd3603c81720a9,54,0x250052008e05cc0068028004c05d40420136010c05d808d010f021c04e405980920112010401f803d007405bc05280b402be02440a90100014c04c803a00e80072025407c007500e001e0077807901cc003c00000bd01b8038407900e7007003800998134⟩, ⟨0x1af407981840b2019,3,0x220020803f⟩, ⟨0xdebebd33a024b079818408203801b8080032005,9,0x13c0110011c01a0033005a05e0007810e⟩, ⟨0x34d80d805c82a40f001d,61,0x142017804c40298145028001800ad80d801880098042004d0014004002500490264018407b00f7020c02d009b0104021c043c08d003a02f204e40598092020a024c09d80a601d002c004a80f802ee0000038007801cc00e403a0100017a0370070803801c004cc03a807901de03c809a00e7⟩, ⟨0x1a6c06c02e4152078,64,0x16c02f003d812f00ac01480a2815b01b005000300084004c001000e000d00320138023804802f400e8099006101da003c08300b4026c0410087011a02f204e40598092020a024c09d80a601d002c0080009501f005dc00000bd01b80384038007801cc01d403c80ef007203c8073803801c004cc03a0134⟩, ⟨0xd3602e4152078,68,0x1f202e005180b9012c0598097804b001c01280a28088008e013406c0034006600dc061814000c0021001681410024024404d017b02f2043809b013901260410059813b01680400053006100e803b4074003900ea01c003c00ef00f203980078000017a0370070803801c004cc05801060124041404a80f801e4039c09a0177⟩, ⟨0x3000fa07902e81680b004101c00dc04802000e8064028012,6,0xa4814b009602c4040804a⟩, ⟨0x3757a3ece803cc1c20dc06483001780b0048822010e07c02080f006e020,16,0x176015c07d00bc017004bc0a280d8028004cc07080f801e4046809c80b9⟩, ⟨0x1babd36092c1f00f407983801b80d905e02600f807002080e006e020,27,0x5e404d00930142040407800b8025a04a006f8100014c00e0099809501f004d000000bd01b8038407b00b001ee040c09c80b9⟩, ⟨0x3757a6c06c82e415201d,55,0x2e007a812d028a04a009480de02fc05000bf817d012c00140618060001c00680a08091005804c803080ed01dc03a004a80f800e001e0073000f000002f406e00e101ec03dc0bb810e02aa046809c804a00ea01e407780f202f800e401c00e0026604d00738074⟩, ⟨0x1babd3667f03f8100079836817809803e01e40e005a020808003a005,20,0x14202dc049806400880020007001d012c02e008000a6001e00e00998134016001280878139⟩, ⟨0xdd5e9b043a10005c82a40b201d,59,0x2fc0420140018604d801300870050033c04a0142014204fc01d00930080010c022010001a00298099009501f003d805800f702ee01340248011005c0438038007801cc003c00000bd01b803840aa811a0272012803a807901de03c80be003900700380099813401ce01d00c00130⟩, ⟨0x19d012587802000f107083701b0091,5,0x9801b4050004d8133⟩, ⟨0x1babd3608c43c010007883701b00c004882380f203c01c00dc050019,25,0x14300be01a803e00bb00a001600a4007e0074060c080003900ea01e00778079026802f406e00e101e4046809c8060⟩, ⟨0x6eaf4d810005c82a40f801d,61,0x17e007402100bc8136012603f405080a40308025806280c300c000380a08182025604b8096012f03020400053006101da025407c013500e001e0073000f016003f80bb804d009200440870000017a03700708155023404e4025007500f203bc079017c007200e007001330268039c03a0180⟩, ⟨0x347d9d00be05002380fa06001f40f207202b01040700370100074028005,21,0x77024001e801580650096018c0a6805700a0015402c00b1010200b0099013300f20254079004a⟩, ⟨0x1babd3602e415201d,48,0x2f2024c01d00a101f4040805d80570178061405c81860300055401701210234043c08701390200029803a0039012a03e0038007801cc003c00000bd01b8038401c00e0026602c0081817702f8012803a807901de03c809a00e7⟩, ⟨0x6bd3344118079830013008003c816008203c01c00dc040005,16,0x22e00c002c0035006c01c808f814901180014044002d003400b80078038⟩, ⟨0x1a6c05c82a410001d,67,0x49806a00cd018a030c075809f0174017c035002600da01f0051814600ae0140013805300b0055408f0119021a04380c4013200c201d001c807000f0039800000bd01b8038408300ac01240414058017c009401d403c80ef009a01240a381770070038009980e8014a04e0053009301fe061c080009501f003c80738134⟩, ⟨0xd1f04001fe0f3078837815209f043810407e037,11,0x35407580e5018e04c402f806a01e201ac03e0061⟩]
def os : List (Nat × Nat) := [(345,0x6f5f4d80f205c82a40f203c), (346,0x69b01e40b905481e40e403c), (347,0x36fdb4fd90e9b01c20d80648300152031), (348,0x69b01e40b905482440f203c), (349,0x34d80f205c82a40f203c), (350,0x68f81e40ea07083681b00c905802a414009b0488230110087), (351,0x1a6c07902e4152079), (352,0x37560e106c03001780b6050027412808c02080f4070037017808003e016), (353,0x6c874d80f207082e415a0a904e8244048016), (354,0x3643a6c07903841720a904e8244048016), (355,0x347c14007903c41d40e106002e81600a9050024411c08702080f0070020), (356,0x1babd646a6c1b80d506002f01600a0048823811007102080f0070030016809004000c), (357,0xd3603c81c20c805c82a4122009), (358,0x3757a6c070830016009f04b024411007101e00e006e020), (359,0x1b21d3603c81c20b90548244078008), (360,0x36400da06401680b2019), (361,0x69b01e40e106402e4152091), (362,0x34d80f207083201720a9), (363,0xdebe9b018009803c01800b204801e00e006e011), (364,0x35e5a6c06001e00e406002c812007803801b8078032011), (365,0xd3603e018009803c01800b204801e00e006e011), (366,0x69b01f00c005b02600f006002c8120070011), (367,0x1a6c07903841720a9), (368,0x1a3e07903a81b40d806803241600a9050026c122087), (369,0x69b01e40c905c82a4140091), (370,0x34d826607c03441920c004881e00c205602a00e006e020), (371,0xd3605002380c0030816407e03801b80c0040014), (372,0x69b01e40c905c82a4122030), (373,0x34d80f206482e4152091), (374,0xda86c8c1f0078), (375,0xd3603c81720a9), (376,0x1af407981840b2019), (377,0xdebebd33a024b079818408203801b8080032005), (378,0x34d80d805c82a40f001d), (379,0x1a6c06c02e4152078), (380,0xd3602e4152078), (381,0x3000fa07902e81680b004101c00dc04802000e8064028012), (382,0x3757a3ece803cc1c20dc06483001780b0048822010e07c02080f006e020), (383,0x1babd36092c1f00f407983801b80d905e02600f807002080e006e020), (384,0x3757a6c06c82e415201d), (385,0x1babd3667f03f8100079836817809803e01e40e005a020808003a005), (386,0xdd5e9b043a10005c82a40b201d), (387,0x19d012587802000f107083701b0091), (388,0x1babd3608c43c010007883701b00c004882380f203c01c00dc050019), (389,0x6eaf4d810005c82a40f801d), (390,0x347d9d00be05002380fa06001f40f207202b01040700370100074028005), (391,0x1babd3602e415201d), (392,0x6bd3344118079830013008003c816008203c01c00dc040005), (393,0x1a6c05c82a410001d), (394,0xd1f04001fe0f3078837815209f043810407e037)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 345 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1948c946483211900c7c6283051750b805bc2d01668b005782901478a1450427f13909b84d225811b88d04041f00ee075c3961c50d4868833c17d0b284d026612508f044419c0bd052028411808703f81e40d606a030017c0ba056029014008a04401f80f804001e else (if page<2 then 0x31a18b8c5a6052f49798bc05c92e31710b805bd2d916a4b0857c2b39598a9e53b28f1468a1e50628213d49dc4e526c93409964a024191b88d445a22410a87f23f81fa8fd07e63f21f80fbc7d43e81ed0f3c78a3af1d40e847383981be8d1c6663311980cb465832a else 0x47923c51b08c346022fd1788b945b22d514489b44ca26111a88043ea1f10f687943aa1c50e08654322165092844421a10107e83e41ea0b10268013f91f54fa47ce3dd1ec0f407933c91e44f127883be9db4ebe75b3a89d30e8474039d9ce0d5868f34198e0c6e636)) else (if page<4 then 0x6b3b549a94d476a13505a7ad27688b4159d2cd8663318d8a0c42620b0d5860c185f7aeed750ba65d2ae8d734b3958dac355d8ad15642b1552ca69531a9654a6a52528a941412a064f4a78539e9c84d826092f09674b1a5892a491e48e246523090f483a4091fe8fc else (if page<5 then 0x835c1aa0d103a7f6bf25f08f837b7bdadec4f607ad3d61e9cf497a43d1de88f4378bbc51e0cf027743aedd44e8c745ba29cd4e6072e396dcb2e5170f37cdbe2df06f7b7b9bdade66f03735b8cdc06dfb6c9b60daf6d63695b44d9b6cd361db0cd846c0b5f9ae6d70 else 0x147fa3f51f68ef476a3a51ce8d9456a2ad102875438a18d09a82b3fd9f04f7a7bb39a9c84daa6cf2fd))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 3973 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 3973 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 3973 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 3973 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 58, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 3973 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 314) : 0 ≤ seedRef (i) ∧ seedRef (i) < 3973 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 3973) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg314 : ∀ k : Fin 2, 3973 ≤ seedRef (314+k.val) ∧ seedRef (314+k.val) < 4104 ∧ seedMask (314+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (314+k.val)-3973) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 314 ≤ i) (hi : i < 316) : 3973 ≤ seedRef (i) ∧ seedRef (i) < 4104 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-3973) := by
  have h := origin1Pg314 ⟨i-314,by omega⟩
  rw [show 314+(i-314)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 3973 ≤ i) (hi : i < 4104) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (i-3973) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 3973+(i-3973)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt1 (i-3973) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg316 : ∀ k : Fin 4, 4104 ≤ seedRef (316+k.val) ∧ seedRef (316+k.val) < 4257 ∧ seedMask (316+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (316+k.val)-4104) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 316 ≤ i) (hi : i < 320) : 4104 ≤ seedRef (i) ∧ seedRef (i) < 4257 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-4104) := by
  have h := origin2Pg316 ⟨i-316,by omega⟩
  rw [show 316+(i-316)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4104 ≤ i) (hi : i < 4257) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (i-4104) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4104+(i-4104)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt2 (i-4104) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg320 : ∀ k : Fin 1, 4806 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4868 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh11) (seedRef (320+k.val)-4806) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 320 ≤ i) (hi : i < 321) : 4806 ≤ seedRef (i) ∧ seedRef (i) < 4868 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh11) (seedRef (i)-4806) := by
  have h := origin11Pg320 ⟨i-320,by omega⟩
  rw [show 320+(i-320)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 4806 ≤ i) (hi : i < 4868) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh11) (i-4806) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  simpa only [show 4806+(i-4806)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt11 (i-4806) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg321 : ∀ k : Fin 4, 4918 ≤ seedRef (321+k.val) ∧ seedRef (321+k.val) < 5055 ∧ seedMask (321+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh13) (seedRef (321+k.val)-4918) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 321 ≤ i) (hi : i < 325) : 4918 ≤ seedRef (i) ∧ seedRef (i) < 5055 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh13) (seedRef (i)-4918) := by
  have h := origin13Pg321 ⟨i-321,by omega⟩
  rw [show 321+(i-321)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 4918 ≤ i) (hi : i < 5055) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh13) (i-4918) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  simpa only [show 4918+(i-4918)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt13 (i-4918) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg325 : ∀ k : Fin 5, 5055 ≤ seedRef (325+k.val) ∧ seedRef (325+k.val) < 5142 ∧ seedMask (325+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh14) (seedRef (325+k.val)-5055) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 325 ≤ i) (hi : i < 330) : 5055 ≤ seedRef (i) ∧ seedRef (i) < 5142 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh14) (seedRef (i)-5055) := by
  have h := origin14Pg325 ⟨i-325,by omega⟩
  rw [show 325+(i-325)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 5055 ≤ i) (hi : i < 5142) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh14) (i-5055) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  simpa only [show 5055+(i-5055)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt14 (i-5055) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg330 : ∀ k : Fin 5, 5142 ≤ seedRef (330+k.val) ∧ seedRef (330+k.val) < 5199 ∧ seedMask (330+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh15) (seedRef (330+k.val)-5142) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 330 ≤ i) (hi : i < 335) : 5142 ≤ seedRef (i) ∧ seedRef (i) < 5199 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh15) (seedRef (i)-5142) := by
  have h := origin15Pg330 ⟨i-330,by omega⟩
  rw [show 330+(i-330)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 5142 ≤ i) (hi : i < 5199) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh15) (i-5142) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  simpa only [show 5142+(i-5142)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt15 (i-5142) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Pg335 : ∀ k : Fin 10, 5199 ≤ seedRef (335+k.val) ∧ seedRef (335+k.val) < 5248 ∧ seedMask (335+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh16) (seedRef (335+k.val)-5199) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Eq (i : Nat) (hl : 335 ≤ i) (hi : i < 345) : 5199 ≤ seedRef (i) ∧ seedRef (i) < 5248 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh16) (seedRef (i)-5199) := by
  have h := origin16Pg335 ⟨i-335,by omega⟩
  rw [show 335+(i-335)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Lift (i : Nat) (hl : 5199 ≤ i) (hi : i < 5248) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh16) (i-5199) := by
  simpa only [show 5199+(i-5199)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt16 (i-5199) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5248, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State16) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs321 : i < 321
  · by_cases hs316 : i < 316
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
    · by_cases hs320 : i < 320
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin11Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin11Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs330 : i < 330
    · by_cases hs325 : i < 325
      · obtain ⟨lo,hi,eq⟩ := origin13Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin13Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin14Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin14Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs335 : i < 335
      · obtain ⟨lo,hi,eq⟩ := origin15Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin15Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin16Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin16Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 50 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh17) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 50, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh17]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<50) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<50) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State17]
  by_cases h : i<5248
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5248 < 50 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5248) hj
    change Sat f (wantedMask (i-5248))
    rw [q]
    exact outGood f good _ hj
