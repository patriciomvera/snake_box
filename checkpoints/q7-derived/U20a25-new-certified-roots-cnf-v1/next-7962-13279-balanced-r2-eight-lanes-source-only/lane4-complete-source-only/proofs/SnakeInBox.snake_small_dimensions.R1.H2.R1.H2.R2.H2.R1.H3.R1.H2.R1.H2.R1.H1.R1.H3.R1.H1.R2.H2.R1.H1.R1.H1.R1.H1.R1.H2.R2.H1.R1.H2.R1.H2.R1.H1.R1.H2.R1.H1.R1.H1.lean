import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x8a009002800c004, 0x41206401600a004a004, 0xcd1026007c03b01c00dc04001f00e8058028005, 0x4a00d003801800a404c005, 0x1b4ed9084a009203801b80a404c005, 0x5c012007, 0x1b807c02e007, 0x3380dc04e007, 0x19a2125046013006001c007c028008, 0x4a00d003801800a404c008, 0x9403a812606801b80c0052008, 0x9302480a4014009, 0xcd106601700a004980a4014009, 0x112009, 0xcd1046013009302c012403e00a, 0x334411804c024c0b004901c00dc04000a, 0x2500ea04981c40d004901b80c005200a, 0x43206a01d00b805800a, 0x69bb3a200b, 0x34d800b, 0x8140dc03e01800bc04c00e, 0x2f813c08e00f, 0xcbb6524120010, 0x65d8120010, 0xd36047823809302e00f806e031010007c03a011, 0x20808403a011, 0x2080c4052011, 0x388104062011, 0x126013, 0x4700b80410100074034014, 0x10481f40f2038019009003a014, 0x74032015, 0xdd589282fc11e08083f40f205b01f008003e016, 0x9b01d807c03801b80c804c016, 0x4d80ec03b01c00dc04c016, 0x1b807c032017, 0xcd265dc130018, 0x6688130018, 0x20808403a019, 0x3c8164092019, 0x5e010007903b019c092019, 0x2d807c03a01b, 0x668813801c, 0x20808403e01d, 0x1bd704001f40b805b01f00f007601d, 0x10407a01d, 0x3e817409a01d, 0x3e81740b601d, 0x5780c005f02d015809c01e, 0x19d00cf03781820b7050026812c01e, 0xcdd668c13c01e, 0x674013c01e, 0xa0020008203e01e00e0060020, 0x34d814003c81c408203e01e00e8070020, 0x608104062021, 0x608204082021, 0x4a00d003801800a404c024, 0x4a00d006701b80c0052024, 0xb4052025, 0x66025, 0x14a025, 0x8140ec06e034019c08c026, 0x3380dc052027, 0x3380dc05e027, 0x99c0ee027, 0x69b0150028, 0x2080c405a029, 0x2080c405e029, 0x83410007903380dc060029, 0x6f5c10007903380dc060029, 0x1a6c02080e8062029, 0x388104062029, 0x34819c092029, 0x3881a40ce029, 0x3c81a40ce029, 0x152029, 0xd3600e805c02c, 0x1a42ce882ec05c02c, 0x1a6c06082f415c02c, 0x38810406202d, 0x3e81c40da02d, 0x15e02f, 0x5c010007103701b00d0030, 0x1a4005401c4082031, 0x608204082031, 0x162031, 0xec06e033, 0x4ce036, 0x104072037, 0xbf02000fe071033817807c037, 0xbf02000fe07a038819c07c037, 0x3c81dc0ce037, 0x3f81e40ee037, 0x5f82dc14e037, 0x3753b4ed9085041f807903b01c4082038, 0x5e010007903b01d00b0038, 0x5e010007903b01d00d0038, 0x3f81f40f603b, 0x5f010007d03a01b00b803c, 0x17a03d, 0x7282dc12603f, 0x494040, 0x37560fc04001e40d6041, 0x4081e40e2041, 0x4081f40f2041, 0x4081fc0f2041, 0x6f5b753b2107e03e0102041, 0x6082f4162041, 0x6082fc162041, 0x808304162041, 0x6082fc17a041, 0x80830417a041, 0x80830417e041, 0x17c0ae047, 0xd4e69b4190048, 0x6a68190048, 0x3c81a40b2049, 0x6b1819804c, 0x2f008003c81d80d0058, 0x1b2059, 0xdeb83a412605a, 0x3f81f40f605b, 0x1ba05d, 0x1be05f, 0xd91038010c060, 0x1b24d638380126060, 0xf004001c20dc06c0340140060, 0x998494060, 0x6d4b6460ea03901a80cc064, 0xda76c840cc064, 0x1ca065, 0x3757ac7072824c0d4066, 0xda76c841cc066, 0x3c81c40d2067, 0x1dc0d2067, 0x3f81c40de067, 0xe6067, 0x1d2069, 0xd9183c81d40e903c01c80e006a, 0x36460f007501c80e006a, 0x36fdb4f07803a80e006a, 0xdbe6d3c1d406a, 0x6deb64206a, 0x1baacbb02180e406b, 0x69bb3a206b, 0xdbe6c841e0070, 0xdd56df41e4072, 0x6dfc1e4072, 0xee073, 0x6c88126073, 0x1f40f2075, 0xdeb6ea42000e505e02dc1600a4050024c0f2075, 0x3755b7b07c03c80fa075, 0x1ee077, 0x19d107c03a8126078, 0x1f2079, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x202081, 0x6520114086, 0x21d05f02b814009f04d0258120086, 0x126087, 0x3300b80500264126088, 0x1c80e303a01cc0d80648310126088, 0x6a01700b00548298148088, 0x68824411a089, 0x7482a414e089, 0x7482c4152089, 0x8741d40c105d02c412208a, 0x8901d40c105d02c415208a, 0x8901d40c105f82dc15808a, 0x12608b, 0x8a41d80bc05802b414808c, 0x56827412208d, 0x6682b412208d, 0x8801900a80500264126090, 0x7c03dc1d008003f81d80e8073034419c0cc06402c015c090, 0xce803941700a90500264126091, 0x788304162091, 0x708344192091, 0x7883841a2091, 0x12a093, 0x12e093, 0xe806482e01600a90520280132093, 0x6601c20c905c0280132093, 0x3300d805c0280132093, 0xec06601f00e005c0280132093, 0x136093, 0x87417c0b1054828013e093, 0x33c0ff07082f813e093, 0x8003d01e20e807283401780b70580290140093, 0x10007a02f81780b80580290140093, 0xfc84001ca0b70580294140093, 0x10007e83d01e20ec07402f01740b705802bc140093, 0x4380fd07282e0148093, 0x4420fd07282e0148093, 0x11003d81cc0be05b82b8150093, 0x166093, 0x4420e907282f0170093, 0x7e83c41d00e50708334182093, 0x1aa093, 0x1ae093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0x6c8b58e093, 0x6eab58e093, 0x3640093, 0x6eab750093, 0x8701e80bc05c02c8148094, 0x8941e80bc05c02c8148094, 0x8a01e80bc05c02c8148094, 0x8b01e80bc05c02c8148094, 0x8c41e80bc05c02c8148094, 0xdb03d817c0b805b82c814c096, 0x7601f00d906b0350190098, 0x49609a, 0x7701f80dd06d035019809c, 0x30417a09d, 0x7e83841ba09d, 0x6082fc16e09f, 0x6a01d00b805802a414c0a4, 0x3941520a5, 0x39415a0a5, 0x3a41ca0a5, 0x5b82bc1520a7, 0x7482c41520a7, 0x2c415e0a7, 0x7483941920a9, 0x7883a41ca0a9, 0x1a6ece882e815c0ac, 0x30417a0ad, 0x4941fa07f03ec1b40ad, 0x7883041620af, 0x3041720b7, 0x7f830417e0b7, 0x7e02000fd07c83d81d00b7, 0x7e02000f907283841920b8, 0x30417a0bb, 0x7f83f41f60bb, 0x7f02000fd07a03b01b80bc, 0x7f02000fd07d03b01ca0bc, 0x3f41820bd, 0x4940c0, 0x7d82020f707303841ac0c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x7283341920c5, 0x7883841a20c9, 0x7883a41ca0c9, 0x7c83a41ca0c9, 0x7883841a20cf, 0x3ec0fe07c03dc1cc0d6, 0x70837c1ba0d9, 0x1ce0e5, 0x3b41d20e5, 0x3d41d20e5, 0x1d60e5, 0x7e83c41da0e5, 0x3f41ea0e5, 0x6eab6460ea, 0xdebeeaf6a60ea, 0x42a119, 0x37ae119, 0x37ae11d, 0x37ae11f, 0x422129, 0x428129, 0x37ae129, 0x40a137, 0x410137, 0x37ae137, 0x418141, 0x37ae141, 0x40a15f, 0x422171, 0x408179, 0x41a179, 0x420179, 0x428179, 0x430179, 0x37ae179, 0x37ae17d, 0x40a17f, 0x37ae17f, 0x440199, 0x43a19f, 0x44019f, 0x4381a9, 0x4401a9, 0x4581a9, 0x43a1b7, 0x4401b7, 0x43a1c7, 0x45a1c9, 0x4401d1, 0x4401d9, 0x4421dd, 0x45a1dd, 0x4401e1, 0x45a1e1, 0x43a1ef, 0x4401f1, 0x43a1f7, 0x4401f7, 0x4381f9, 0x4401f9, 0x4601f9, 0x4481fb, 0x4481fd, 0x3345977, 0x33a19a3, 0x33759a5, 0x34dd9bb, 0x34d99d1, 0x34d9a41, 0x34dda43, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x364bb23, 0x37adbab, 0x33a010107e83941c00b7052028012601e, 0x7282dc126061, 0xce803941700a9050024c04201f, 0x7c83a01ca0e105c0280132093, 0x37ae0ea049819c06e030014807c02200a, 0x19a208c0260070037010007c03a008, 0xd3602e815c0ac, 0xdeb899c126030014808003200a, 0x37ae09303b019c07c03701800a403200a, 0x4001fe0fc078838417c0ba057828013e093, 0x20c03f81f407c03c01d80dc03e01d, 0x33a00e505b8280126078, 0x67401ca0e005b82a0140093, 0x67401d00e507002dc140093, 0x6eac1f808003c81d80d0038, 0x197608083941c20a804981e407c037, 0x37559d007502f41700a004982000f206701f00dc060029, 0x6f5f645a6c04982000f206701f00f007603701700a404001d, 0x41817e0af02000fe07d03b018007c03c01d80dc03a017, 0x1f80f0075024c102079, 0x67401d00e505b82a0140093, 0x67401e20e807282dc140093, 0x1e00e807282f016e0a9050024c102079, 0x6ea44940fc03c81d80d003d, 0xce804001d00e505e02dc140093, 0xdd5eb1c1e00e504981e40d4069, 0x1babcd103f81f80f007403941780b805802a414009304001e407c037, 0x1ba9d4d67402800fe07e03a01ca0bc05c02c01520a004982000f207103380f806e020, 0x37afba9da76c8b5359a207f03f01d00e505e02e01600a9050024c10007903880f806e021]
def ts : List Step := [⟨0x67401d00e505e02dc140093,72,0x6001c400a803d002800fc008805000c201e4029005900b4045408a011d0234046008b0060010e026004f009c02c2051c01b016000bc021402d80810122023404700130124023c09f80950282041806900d002be03dc07c006d02ba056c05180ce01a203b007a81030104019002c005700fe051803280da017a04e009c809b02a005480ac815a⟩, ⟨0xdd5e7401d00e505b8280126076,86,0xb80b5003001f801700db00ea03e4052800d001000cc05f80fe01b004a0097012b0262049c09281200248048c091003401be007c01300e3004a052c05c813f00e6050403a007702bc017c0a980ca0198032c05c00c701d80400032005800ae01fc0a3013801360548070015900c603a4078006f00dc01ac01500dc027201980ac015a02060194084810a0216044c08d8144012c027407a016201ea036805e8150⟩, ⟨0x6eaf3a00e807282dc140093,35,0x49409100d801be038c0a5813f0282020c02d809902c6019805c00c701d8015c03f814601c0056407480f000dc01ac032815801e8058807a80da017a05680a80103⟩, ⟨0x33a00e807282dc140093,86,0x801e013804400888022000e00000010023003e0094059801700ac013c00d80350068051c01980bf01fc0360098812502400178091005b01be02040718091011a052c0098092011e04fc04a8141020c0348068016400540560035806e01e0037007480f400c605880ad00e0009605640a900a30196007005680b8018e033806880ec01ea040c041010000c8016002b807f028c019406d00bd027004e404d8150⟩, ⟨0x1babce803941780b70540280126081,53,0xb10174009400f801d005202a801500330182037403d00f1017e03b407900f300f0042804f809d028802b4081810102a8054409c013900ae01fc0a3006400d001a40a8003700ca034c090811f019004dc06a00b70204031c071016501d803d406d00bd⟩, ⟨0xce803941780b70540280126081,68,0x1620528055002a0066030406e80f1017e03b407900f302100278035010d021c002807d800c012201040098092027e02540a0810601a403400b30137023e048406980d4019002b405b80c7019c0344076010300b0026c044810201c404040b2815402a204e009c805700fe0518032006900ce054001b805401ea019406d00bd⟩, ⟨0x67401ca0b70540280126081,31,0x28005804100260438039813f00d4050406900d001f602740ac00f402ce015003400d100ca03d4081805700fe051806d00bd013605400448165⟩, ⟨0x4480fb07502fc16e093,9,0xea015803b406600ad01ea036805e8136⟩, ⟨0x19d00a003f41ca0bc05b82a0140093,44,0x17603fc0128031004c00ac01a0055018205a4016802a01ba03c807980b802060160032810102a805440a801380272015c03f814600c805a0090811f019004dc06a00b70204031c071016501d803d406d00bd⟩, ⟨0xdd5e7401ca0bc05b82a0140093,37,0xe501b0031806080ed013e017004c815302d4044c0a200b8018e040002c006501120408071015402a2054009c013900ae01fc0a3006402d00498064016501d803d406d00bd⟩, ⟨0xce803f41ca0bc05b82a0140093,45,0x5500880304089016902d403cc080815402a2054002b807f028c01900b4013701a802dc08100c701c4059407600f501b402f4020813f02820340040808d012403380478095020c040c051816b027004e40688082⟩, ⟨0x19d007282f016e0b00540280126030,48,0xc0046004b810c008a002402c0065011203880aa015100c805a0069000c0026047c064016501d803d402d8150007c02040468092019c023c04a81060206028c09c013901a2020802b807f028c036805e8041027e0504068016b⟩, ⟨0xce803941780b705802a0140093,67,0x45c0a78060013c025c04e0156005402bc00b80430034011801b016d015c00cc05600ed01bc0304056805800ca04040aa015100c805a006a00d501c4040807600f5018e02dc020813f028203400ae016c0112059402d8081011a0248067008f012a041808180a3027004e4068808200ae01fc0a300d202d6054006d00bd⟩, ⟨0x67401ca0bc05b82a0140093,50,0x300098023002700860045001201540b7016c007c016c040800c011a023802080130124023c09f80950282041806900d002d6047c06400a3019c034407600f50206020802c005700fe051803280da017a04e009c809b02a002240b28168⟩, ⟨0x375626707e03a41ca0ba05602a012608003c80f807801d,26,0x1d004c00700144023014b008204fc0a0802c010600bc02d804000f004380a98066013a051002c005700ca036805e8089⟩, ⟨0x33a00e505b82a0140093,80,0x660538003009e0000055c002002102180450087811d022e046008b006000e6026007d809c0122055802b0053008c00d80aa803e00b60204028808d011c052c0208013027a0248047813f012a050408300d201a005c0015006e01e0037007480f400c605bc0b4015402a2028c00e00ad019c034407600f502060208032005800ae01fc0a3006501b402f409c0139013605400448165⟩, ⟨0x67401ca0bc05b8280126081,34,0x7f00f101b002ac07200c102d203cc0ac00a0019602b405c01030200026c0a8010101ce05c40930132019004dc06a00b70204031c071016501d803d406d00bd⟩, ⟨0xce804001fa0e505e02dc140093,31,0x3f807880d801560390060816901e6032c05680b80206040004d8150020205c40930132019004dc06a00b70204031c071016501d803d406d00bd⟩, ⟨0x67401fa0e505e02dc140093,33,0x2000f004780858023028800940830147017801f00a280f702e6028c081806400ae01fc0a30139013605400710171023e04a8064016501d803d406d00bd⟩, ⟨0xdd583f81f808003c81a0070037,3,0x17004f8153⟩, ⟨0xce804001ca0bc05b82c0140093,75,0x36c03f00d9016002bc05380b3002e006c01a005e02b8016c0408091011a0248047807c012a04180690175028e02b805300330158017407680de0182032805180cc019602b406700d102060208032005800ae01fc0a30065027004e404d81500112040407380e602e2035006a8123025404b4064012c01ac0408071016501d803d406d00bd016e031c0b90174⟩, ⟨0x67401ca0bc05b82c4140093,49,0x11700ec0448013803400e605700a080d201a0054c0a38025013200cc05200d8017c02a4072006c00aa02e0032005800ae01fc0a300650272054004480e602e2034c08100b7018e0388093011f0190059407600f501b402f40b90174⟩, ⟨0x375610107e03a812608003c81a00c8060,18,0x3e008001f0016c04a017502a601980838144014603d402c005700fe019406d00bd⟩, ⟨0x33a00e505e02dc140093,70,0x18807b001c0164084011d013c046408b011b0050009c01280a400b602a004080d80122023400980f601f002480478073027e01f004a8141020c0348068017800e005d80bb817402e404c808f81260242032005180cb0170031c06700d100ca03b007a810301040400032005700fe051806d00bd027004e40a8008901ce03980b88165⟩, ⟨0x37560f0074839417a09303c80f806e01d,35,0x144026004e027e01400a0808c00c400b00418084012600bc02d8094012c01e008e015300cc02740a200ce01a2040002c00650112018c0ac00f401ea036805e8103⟩, ⟨0x14004001c408203e01e00e003a011,3,0xd000c801b⟩, ⟨0x19d007282dc140093,54,0x84000f023200980140027004a02cc00b817b00bc016c0408091011a004c049008f00e604fc04a8141020c0348068017a0054056006e00f400c605e407300e702e205940a801380272028c06700d101d803d4081808200c8016002b807f028c019406d00bd⟩, ⟨0x3f41f20e807282f016e0b0050024c0d2029,30,0x6000c201f403bc0458072009201200760088010602400a00142019a040c068010501ee03d406d00bd00fa050c0678141027e04f00be0146⟩, ⟨0x4d825009303b01a00ce03e01b80c005200a,14,0x28021000000ec004800300720070056805800ca036805e803e⟩, ⟨0x19a3cbb03f41f20e807282f016e0a004981a4060029,45,0x320292028800b013301d602d0077806c011601c80be8049009002e005080ad01460194076013b00ae01fc00901440110020c04801400284033408180d001ee03d406d00bd00fa050c0678141027e04f00be0146⟩, ⟨0x1fa0f907403941780b7050024c102029,44,0x26803b80628099007805f801c817f004800940a400ec027404ec032005701060240087011101ee01f40a180cf02980150009014002840334081814401a0050409f813c02f800dc07a806500fe051806d00bd⟩, ⟨0xfd07282f016e0a004982040f0029,32,0x2001c804500fc0112060004d00ce00ae01fc0a30012019e02200418090028005080668103021c05100680141027e04f00be005401ea019406d00bd⟩, ⟨0x7e83941780b7050024c102029,28,0x2fc012802d818100a8019407a806400ae01fc0a300da017a00480418090028005080668103021c04440a200d0028204fc09e017c⟩, ⟨0x3f41f20e807282f016e0a004981d80d2029,33,0x17f004800940a6805502fa04e809d806400ae01fc0090083012005000a100cd02060510068014800fa050c0678141027e04f00be014601d803d406d00bd⟩, ⟨0xfd07403941780b7050024c062029,48,0x16403f405b00fa01da04c0094812f0180030406280c401c203a006181040192022c02680470084010c02a806501d8040009f0088010602400a00142019a040c068010501ee03d406d00bd00fa050c0678141027e04f00be0146⟩, ⟨0x1fa0f907403941780b7050024c0ec029,24,0x2fc060c032005700fe051806d00bd0024020c048014002840334081810e022205100680141027e04f00be0184⟩, ⟨0xfd07c83a01ca0bc05b8280126029,36,0x1ae00f009a803901dc021804c8185030802dc06380ec00ae01fc0418090028005080668103021c0510068010501ee03d406d00bd00fa050c0678141027e04f00be0146⟩]
def os : List (Nat × Nat) := [(354,0x67401d00e505e02dc140093), (355,0xdd5e7401d00e505b8280126076), (356,0x6eaf3a00e807282dc140093), (357,0x33a00e807282dc140093), (358,0x1babce803941780b70540280126081), (359,0xce803941780b70540280126081), (360,0x67401ca0b70540280126081), (361,0x4480fb07502fc16e093), (362,0x19d00a003f41ca0bc05b82a0140093), (363,0xdd5e7401ca0bc05b82a0140093), (364,0xce803f41ca0bc05b82a0140093), (365,0x19d007282f016e0b00540280126030), (366,0xce803941780b705802a0140093), (367,0x67401ca0bc05b82a0140093), (368,0x375626707e03a41ca0ba05602a012608003c80f807801d), (369,0x33a00e505b82a0140093), (370,0x67401ca0bc05b8280126081), (371,0xce804001fa0e505e02dc140093), (372,0x67401fa0e505e02dc140093), (373,0xdd583f81f808003c81a0070037), (374,0xce804001ca0bc05b82c0140093), (375,0x67401ca0bc05b82c4140093), (376,0x375610107e03a812608003c81a00c8060), (377,0x33a00e505e02dc140093), (378,0x37560f0074839417a09303c80f806e01d), (379,0x14004001c408203e01e00e003a011), (380,0x19d007282dc140093), (381,0x3f41f20e807282f016e0b0050024c0d2029), (382,0x4d825009303b01a00ce03e01b80c005200a), (383,0x19a3cbb03f41f20e807282f016e0a004981a4060029), (384,0x1fa0f907403941780b7050024c102029), (385,0xfd07282f016e0a004982040f0029), (386,0x7e83941780b7050024c102029), (387,0x3f41f20e807282f016e0a004981d80d2029), (388,0xfd07403941780b7050024c062029), (389,0x1fa0f907403941780b7050024c0ec029), (390,0xfd07c83a01ca0bc05b8280126029)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 354 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2c6961caf45752b6959caaa5542a094d4a2e50426213089804b0252127c934498244121887a4092030f787b43d81cf8e387143871b58d2c69033e1890c085d82eb16f8b7855428211508a442a20d10488204041d70ea87083801a20b505742820f307782a4036003 else (if page<2 then 0x4e426e13609a94cf26512f69704b32549132863424a11d0647fc3fd9fe8fee7f63fa9fb4fd47e93f31f90f9e7a53c01dccec073939a1c94e2a70a3839bc0ddc6eb3741ac4d446943499a10cda64531818a0c2c611306181cc0c5fd2f917c0bd45e92f19784bc059f else 0x68033ed9eccf167833bd9dccec67533659a4ccc6543285928c4e625b0f1842c1a608b0197f2bf85f0af1176cbb45b2abcd5d8ae156f2b755b4ad955e2ac555eaa95532a95528a91545aa294f0a6652d295d4a8a4b523a911484a30515a8a5450a1e50c284d3f29e9)) else (if page<4 then 0x80ec03dfbcfb17d83e95ee0f5e7aebd69eb0f3a79bbcd5e5ef26789bc41e12f02760bac5d52e96744b9f9ca4e4f725b8f1c66e2f70db7b5bb8dd26e4b6a5afed5a698b4c1a5ed2e69634a1a4ed256923489a42d2068fb479a38d1a68c343da16d0a6843411a06d02 else (if page<5 then 0x93a49ce4e526d935c9a24cf265929493249324592248fe47d239919489244321890ac83e4131f48f5474e3a51ca8e3c71a36b1b48d1c5fa2f11778b545a62d11678b345922b5139880c3f61e90ef877439e1cb0e486a43361810be83a41ce0bd05a82cc1620ad055 else 0x27a53d19e7cf3a7953c89de4eee7393999cbce5a72b38d9c64d6a6a53509a74c96627311981cc025d92d29644ae6547290942c9e64f1276))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4753 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4753 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4753 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4753 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4753 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 5, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4753 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 325) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4753 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4753) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg325 : ∀ k : Fin 2, 4753 ≤ seedRef (325+k.val) ∧ seedRef (325+k.val) < 4798 ∧ seedMask (325+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (325+k.val)-4753) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 325 ≤ i) (hi : i < 327) : 4753 ≤ seedRef (i) ∧ seedRef (i) < 4798 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-4753) := by
  have h := origin1Pg325 ⟨i-325,by omega⟩
  rw [show 325+(i-325)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4753 ≤ i) (hi : i < 4798) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (i-4753) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 4753+(i-4753)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt1 (i-4753) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg327 : ∀ k : Fin 3, 4798 ≤ seedRef (327+k.val) ∧ seedRef (327+k.val) < 4855 ∧ seedMask (327+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (327+k.val)-4798) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 327 ≤ i) (hi : i < 330) : 4798 ≤ seedRef (i) ∧ seedRef (i) < 4855 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-4798) := by
  have h := origin2Pg327 ⟨i-327,by omega⟩
  rw [show 327+(i-327)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4798 ≤ i) (hi : i < 4855) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2) (i-4798) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4798+(i-4798)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt2 (i-4798) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg330 : ∀ k : Fin 5, 4855 ≤ seedRef (330+k.val) ∧ seedRef (330+k.val) < 4908 ∧ seedMask (330+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (330+k.val)-4855) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 330 ≤ i) (hi : i < 335) : 4855 ≤ seedRef (i) ∧ seedRef (i) < 4908 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-4855) := by
  have h := origin3Pg330 ⟨i-330,by omega⟩
  rw [show 330+(i-330)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4855 ≤ i) (hi : i < 4908) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (i-4855) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 4855+(i-4855)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt3 (i-4855) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg335 : ∀ k : Fin 4, 4908 ≤ seedRef (335+k.val) ∧ seedRef (335+k.val) < 4957 ∧ seedMask (335+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (335+k.val)-4908) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 335 ≤ i) (hi : i < 339) : 4908 ≤ seedRef (i) ∧ seedRef (i) < 4957 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-4908) := by
  have h := origin4Pg335 ⟨i-335,by omega⟩
  rw [show 335+(i-335)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4908 ≤ i) (hi : i < 4957) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (i-4908) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 4908+(i-4908)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt4 (i-4908) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg339 : ∀ k : Fin 2, 4957 ≤ seedRef (339+k.val) ∧ seedRef (339+k.val) < 5012 ∧ seedMask (339+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (339+k.val)-4957) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 339 ≤ i) (hi : i < 341) : 4957 ≤ seedRef (i) ∧ seedRef (i) < 5012 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-4957) := by
  have h := origin5Pg339 ⟨i-339,by omega⟩
  rw [show 339+(i-339)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4957 ≤ i) (hi : i < 5012) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5) (i-4957) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 4957+(i-4957)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt5 (i-4957) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg341 : ∀ k : Fin 13, 5012 ≤ seedRef (341+k.val) ∧ seedRef (341+k.val) < 5075 ∧ seedMask (341+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (341+k.val)-5012) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 341 ≤ i) (hi : i < 354) : 5012 ≤ seedRef (i) ∧ seedRef (i) < 5075 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (i)-5012) := by
  have h := origin6Pg341 ⟨i-341,by omega⟩
  rw [show 341+(i-341)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5012 ≤ i) (hi : i < 5075) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh6) (i-5012) := by
  simpa only [show 5012+(i-5012)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt6 (i-5012) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5075, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State6) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs330 : i < 330
  · by_cases hs325 : i < 325
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs327 : i < 327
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
  · by_cases hs339 : i < 339
    · by_cases hs335 : i < 335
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
    · by_cases hs341 : i < 341
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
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
theorem osLen : os.length = 37 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh7) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 37, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<37) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<37) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State7]
  by_cases h : i<5075
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5075 < 37 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5075) hj
    change Sat f (wantedMask (i-5075))
    rw [q]
    exact outGood f good _ hj
