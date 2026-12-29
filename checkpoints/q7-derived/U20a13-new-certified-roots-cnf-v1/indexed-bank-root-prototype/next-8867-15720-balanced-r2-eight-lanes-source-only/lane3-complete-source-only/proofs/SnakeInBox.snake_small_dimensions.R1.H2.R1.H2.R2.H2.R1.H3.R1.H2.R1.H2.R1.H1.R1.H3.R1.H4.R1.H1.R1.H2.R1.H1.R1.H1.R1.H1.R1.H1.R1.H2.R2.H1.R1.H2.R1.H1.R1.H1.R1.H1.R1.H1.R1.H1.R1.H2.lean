import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0x8883ac100071034014009e03000a0030010005, 0x108819409203500a0030010005, 0x36460eb05400e006a0300148030010005, 0x44009e0300100044010005, 0x34012005, 0xc8044012005, 0x148044012005, 0xcdd02601240900148048012005, 0x54012005, 0x94012005, 0x4401a005, 0x9401a005, 0x4400e2061018004401c005, 0x6c8c1d608003e81e40e204f0180080022005, 0x3646100075838418209f04001e40e204f0180080022005, 0x19e808802a013004f0180080022005, 0x1ac907c03ac1c20df06c032418209903e81c40d00610180080022005, 0x19b808c02600f205701a8080022005, 0x26005, 0x3647a9d075830013209404802040f204101e0080028005, 0x26409a01d007803801a80a4028005, 0x6402a005, 0xd402a005, 0x1a80a404a005, 0x1a80b404a005, 0x3280d404a005, 0x10a05f02980eb04001f40e205002680f0060005, 0x10e831814c096047022010e006, 0x4400600200088038018008, 0x30010005002080f00700300100044018008, 0x44009e0300100044018008, 0x4400a00300100044018008, 0xd656a7419c0300100044018008, 0x4600f202000c8058028008, 0xcdc04601300380100058028008, 0x36fa0f807901c80b00350100064028008, 0x8c01e40b00350100064028008, 0x9402a00d003801800a4048008, 0x490090044014009, 0x32ec0920480124024009, 0x32ec0920480228092009, 0x1d60c8054024010e009, 0x112009, 0x1d600b, 0x4400a0030010004401c00c, 0x8400b803c010006802800c, 0x8540b803c010006802800c, 0x6f5c0b803c010006802800c, 0xdeb81f40b6035010007c02800c, 0x37adba9138099042005b01a808002800c, 0x6f5c0f605b01e008002800c, 0x4200d, 0x27807c02200f, 0x93c02e00f, 0xfc05e00f, 0x11e00f, 0x19760490240024010, 0xcbb0240114010, 0x1ac813204001d60e106c03401700a8050026410e04f01a80c0040011, 0x28813c092011, 0x388144092011, 0x359010007583841b00d006482e0140099043814409e011, 0x1d60ce06401c40a2011, 0x66e813c0920480104042012, 0x9a02d00e803c01c00d4048014, 0x9a02d00e803c01c00d4064014, 0x42015, 0x6c8c2000eb0708340182098048021c0f207102780c0040018, 0xcf3066016a0a004b021c050018, 0x19e605c82d4050018, 0xcdd65dc130018, 0x66e0130018, 0x1330990042019, 0x1ac9d3787802000f807583841b80d90680280100071028813c060019, 0x3c80e406a019, 0x3c81640aa019, 0x3c81640ae019, 0x3645ac703c81680b2019, 0x3c81840b2019, 0x132019, 0xec06601b, 0x13601b, 0xcf02f814009f04d025811c01e, 0xcdd65dc13c01e, 0x66e013c01e, 0x49e01e, 0x10404201f, 0x1a6e0a003ac18008001c00d4060020, 0x14006002000f204101e00d4060020, 0xa0020008203e01e00e0060020, 0x155050018008002080f8060020, 0x19b80880278120087038813c060020, 0x35900eb0670300168098048021c060020, 0x5001720b10400104078020, 0xaa8280101058810407c020, 0x184082021, 0xeb04c0240082021, 0x19b804f0240114021, 0x1b2307c03ac13c021, 0x142021, 0xcf466e4150028, 0x6798150028, 0x3c80e406a029, 0x1b2209a03ac16807d03c80f0070029, 0x1b5007581e40d2029, 0x960152029, 0x35959e707580e805c02c, 0x1a1405702b005c02c, 0xb802000e2068030813c06002f, 0x3f810407e02f, 0x36460eb04001e40ea071034013c092030, 0xb802000f2071033814009e030, 0x1b2307582000fa079038814009e030, 0x5c010007103601a00a0030, 0x35900f0075833813009004382000d0030, 0xd64e7982000f807583841b00d006082e0132094048021c0e2030, 0x162031, 0xfc076033, 0xcf383ac168034, 0xd3703ac168034, 0x4ca034, 0x2080e406e035, 0x3c80e406e035, 0x3c8104072035, 0x1f00eb0540104072035, 0x10407a035, 0x1f407a035, 0x3c81d40ca035, 0x1babd656a741c20dd04001d00e2035, 0x3e81e40ea035, 0xdd587f01d60e105e01e40ea035, 0x6eac3f80eb07081e40ea035, 0xdb03d817c0b805b829812c036, 0x1a6e0db03d81d60be05c029812c036, 0xcf383ac16c036, 0xd3703ac16c036, 0x5e010007903b01d00d0038, 0x1f00eb05a02a0082039, 0x172039, 0xd37690417403a, 0xdd585f01f808003d01d00b803c, 0x1f408203d, 0x15509c008203d, 0x15509380fa03d, 0x17e03f, 0x35959e70758300158040, 0xd3703ac180040, 0x4e2040, 0xfe03e01d60e106082040c2041, 0x4081e40e2041, 0xd9187f01f00eb0708304102041, 0x37540f807803ac102041, 0x6082e4162041, 0x6082f4162041, 0x6082fc162041, 0x3539a6d0e403a01b00d0067822010e048, 0xd4e69b4190048, 0xd6569bc190048, 0x38814409e049, 0x3c81a40ce049, 0x1b2307581e40d2049, 0xd6407301d60dc06a834019204c, 0x1840ba04d, 0x4480c5056024011a04d, 0xd646a6c19c04e, 0xd656a7419c04e, 0x3881840a204f, 0xd6481680ac054, 0xd6481f40ba056, 0x1b2059, 0x1bab08003ac1c20d806802800f8060, 0x6eac1fa0eb07083701a00be050027c0fc060, 0x10007903841a00c905c028013e099049022010e060, 0x1d60e106f03701b00d0067828010e060, 0x33210007903841b00d0050027c124060, 0x45a10007903841b00d0050027c124060, 0xf004001c20dc06c0340140060, 0xd6487802000dc06c0340140060, 0xf004001c20de06e0340140060, 0xa401c2061, 0x36a1b2107303900cc064, 0x36a5b2307303900cc064, 0x1d40da065, 0x3f81e40ee067, 0x36a5b2307581e40e2069, 0x1baa07c03c01d6069, 0x1b7cda683c00e006a, 0x1d606b, 0xd9183c01d6070, 0xdbe6d3c1e0070, 0x4081f40f2071, 0x4081fc0f2071, 0x375610007583841b00d005002040f2071, 0x3755b7b07c03c80f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x1d6073, 0x6b241f0078, 0x6eac3f8100075838418207c, 0x6f583f8100075838418207c, 0xdeb6ea41f807c, 0x6eac1f807c, 0x1bab13809901fe07c, 0x55a07c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x35939e607c03ac1c209e04c824010e080, 0x202081, 0xcc03601700a004f8264110087, 0x8743901c407583841ba0d80680324110087, 0x548264112087, 0x648264112087, 0x3ac1b00d006783241700a004c825011c087, 0x3e20eb06002d41620a004c8258120087, 0x4001f20eb07083401800b50588264120087, 0x2020f907583841800b50588264120087, 0x7583841a00ce05a82c4120087, 0x126087, 0x6601b00b80500264128087, 0x66016a0a9050026412c087, 0x4f826412e087, 0x5b826412e087, 0x6b826412e087, 0x270132026412e087, 0x7381dc0d0067832812e087, 0x6642000f207083601a80d005f027c132087, 0x6601b00b70548280132087, 0x6601f20d805a8280132087, 0x359222508003ac1c20d00648304132087, 0x7381d60e1068033c13e087, 0x5b82a414e087, 0x67832418e087, 0x6b833c18e087, 0x39c0eb06f034019e087, 0x6601700a004c8258128088, 0x6601b00a004c8258128088, 0x3300c105a826412c088, 0x6601b00b50548280132088, 0x7201b00d00648318188088, 0x8741dc0eb068033c124089, 0x1d608b, 0x4420df06e02f01740a004f025012408c, 0x6c01800b105702b0150090, 0x6c01e00c005882b8158090, 0x11484001e20eb0680324180090, 0x11083ac1bc0dc06b0350134092, 0x21d07703781a00cf06302e8158092, 0x8841e40e106f835019e092, 0x4420f206d03581a8092, 0x2d4132095, 0x1ba095, 0x384142099, 0x5c82d4152099, 0x6082e4152099, 0x708364192099, 0xf004001c20de06e03601a0099, 0x7083641aa099, 0x7083641ae099, 0x7c83841b2099, 0x36c13e09b, 0x49e09e, 0x70837c19e09f, 0x3841820a1, 0x6082e41620a9, 0x7883041620a9, 0x7883a41620a9, 0x1d60ad, 0x1d60af, 0x8083c41d20b1, 0x4ca0b4, 0x1d60bb, 0x4e20c0, 0x1d60cb, 0x7c02000f107703b01d00d0, 0x3841ba0d5, 0x3ec0fe07c03dc1cc0d6, 0x3dc1be0d7, 0x3841ba0db, 0x3f41c20dd, 0x8083fc1c20df, 0x8083fc1ee0df, 0xd4e89641d60e1, 0x8083f41e20e1, 0x8083fc1e20e1, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x6df36460eb, 0x364a0eb, 0x369c0eb, 0x36fe0eb, 0x5560fa, 0x55a0fc, 0x410111, 0x418111, 0x422111, 0x42a111, 0x37ae111, 0x41a119, 0x37ae119, 0x41a129, 0x37ae129, 0x412135, 0x37ae135, 0x418141, 0x420141, 0x37ae141, 0x42214d, 0x428171, 0x37ae171, 0x41a179, 0x42817d, 0x37ae17d, 0x438199, 0x440199, 0x44a199, 0x450199, 0x462199, 0x43a19f, 0x4381b1, 0x4401b1, 0x4481b1, 0x4521b1, 0x4621b1, 0x43a1b7, 0x4421c5, 0x4521c9, 0x4421cd, 0x43a1cf, 0x4401cf, 0x4481cf, 0x4521cf, 0x4601cf, 0x4481e1, 0x4501e1, 0x45a1e1, 0x4381f1, 0x43a1f7, 0x4421fd, 0x4481fd, 0x4581fd, 0x15509c04c824e, 0x15509c04ce264, 0xa444e0264, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x33d19bb, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3649acb, 0x3699b21, 0x3755b23, 0x36f5b4f, 0x36f9b51, 0x36fdb53, 0x37adbab, 0x35921e008003ac1c20d8068033814007d038818009c035, 0x1550990042011, 0xda8679841212807582a006a03000c8030010005, 0x7c83ac1c20d006702c4120087, 0x679c1f00eb06002d0060020, 0xfd07583841a00c906002c413e09904b024010e060, 0x13809901f00eb027812406a0300100044010005, 0x1d60e106803381800b104c824010e020, 0x55426408083841820b1, 0x1ac813204001e00eb0708340170099043818009e0350180080022009]
def ts : List Step := [⟨0x8883e01e00eb05a014009e04101a80c0048014,29,0xb601700108038807300fa02fc0b780bb0132030c062813c026c05c4098012d0262047808f8122018c05b8094816902ce0594093007f⟩, ⟨0x35900f807583841a00c105a02c41320870278080022009,65,0xbf0038031409f813b019205c4018002f0062014c0520054012c028c08a0146029e056807181410284034806f0056006c00e4017017c00fe027004a815f016a05ec01f810a01fe019c0b1010000f2049004f016602d0048809480c6024c01d807e817a021e04ac091802c000c00280058028005a00500040000⟩, ⟨0x6c8c3f80f807583841820b405881e409e0410100044012005,22,0x42804200f0022c033810a017c003c04c008f00ec00280058008026e05c4064016d02f4043c0958123⟩, ⟨0x1f00eb07083401920c105a02c41320870278080022009,21,0xb2023002d4096015f02c002540bf015502b60398080000001fa05e8087812b024605a8063817d⟩, ⟨0x7583841a00ce05882641200870278080022009,35,0x33c06600950182030004b801000ba058805f01240214027c015817f026205c40b680c702d405f4014002d02d604a000a000000ec05d40bd0179021e03680958123⟩, ⟨0xcdc84001d60e106803241820b404c821c0f2009,38,0x5800b5020c03900af815d01100254033007c00fa01a00210080010a03200ad80e602000488092812b0246036c08780fd0014002c0000078026e05c40b6816a02d005980920162⟩, ⟨0xd9183ac168079038813c09204101a80c0048014,9,0x4200e001f403f8097026e05c40b680a2⟩, ⟨0x3ac1c20d006702c4132090043813c040009,36,0xe403000668160012a060805000be0214027c0158181018e05a80b4016600f004900b1016100760600079016b025001d80ba817a02f2043c06d012b024600280058000⟩, ⟨0x1d60e10680338162099048021c040009,48,0x20203f0009007502e402e806400be02aa056c08500ff01cc0400033809e001000a401d016102c401e4092016d02cc031c0b500a7014c060c0b5812802ca04980b8012a01b60050000007602ea03f40bd0179021e03680958123⟩, ⟨0x13203e01d60e106803241820b104c821c09e04101a8080022008,26,0x100bf01760264085003f0078026809480fd02f404ac091800c0030031409100c602d405b40b88131000a01d80000100⟩, ⟨0xcf303e01d60e106803241820b4058826410e04f01a8080022008,34,0x338069021202300570080016a0334083015f02c0057404a818501aa036c07e817a021e04ac0918136025a05b406181710262001403b0000024403180b70129⟩, ⟨0x8883e01e00eb028013c08203000a0030010005,10,0x100bf0176026409480c502e204c409100c6⟩, ⟨0x1f00eb070834019c0c105a02c41320870278080022008,36,0x4e006403500670214061c03e809502f000f404f018602de030c0628018026805c403c8124025c04c40b300050044003009100c6024c05b8094816b0250000003b010f⟩, ⟨0xcdc87f03c00f807583841b00d006082d01620a00278104040005,42,0x59806e010402e805f006c021401dc033001a00b600580218042013001f4092816b025005c00950076003004dc09d013d02e202140638080019005b40b5016802cc04900bd010f0256048c03c0162⟩, ⟨0x19b907c03ac1c20d006483041680b104c821c09e020,22,0x590118016a04b00af8160012a06240aa815b01cc040000000fd02f4043c095812302d005980920162⟩, ⟨0x6c8c1d60b403c81c409e04902080d4060005,14,0x5b801b00e2025c0c100a0023c047c0b8012a003004f40b8816d⟩, ⟨0x66e41d60c105a02c40f204f0248104010005,19,0x9c00c8066021402f80c5807d024a01d803c013502e205b4051016a02d005980920162⟩, ⟨0xd9183ac0fa079038813c092030,3,0x1c806000a0⟩, ⟨0x1d60e10680338162099048021c09e020,41,0x68002c019808500be031a020c04000cd02c002540c6009f031404dc0b8816d018e05a80b4001802cc01e0092016202c200ec0c400f2024a04ac091816b0250000003b010f01b405d40bc8184⟩, ⟨0x6c8f4dc1fc07c03ac1c20c105a01e408203c018008001e005,21,0x164011a01b401c00770034016c0218042013001f4086010d0220006009b813a02e2021403c816d⟩, ⟨0x6b274dc10007c03ac1c20d0064830416809904380c004000f,23,0x2c808c00b50258057c0b00095031e0200064015502b60398080012b0246000008780fd018e05b40b50079⟩, ⟨0xeb070834019c0b104c824010e020,40,0xd00010033810a017c01000c8001e0042003001d0161026205880b88079024805b40b300c702d4029c053018e030805e80bc812b024605ac0940165024c036c00a000000ec043c06d0175⟩, ⟨0x1f00eb0670300168098048021c060020,26,0x1b8023003c001c00601330262005c01d0171009205840b68162018e05a80ae817600bc0444095812301b60050000010f⟩, ⟨0xd6403e01d60ce05a02c4130090043813c040011,42,0x3a00bb01320254085003302e8013c0b78026018603140b68134026405c4097812e025a04c40028007009200600b10079024805980b400c402dc04a4063012202ce0594093010f032401d80060000⟩, ⟨0x1d60e10680338162090043813c040011,24,0x17c0114085000700220080098817102da031c0b5019300180494000017a032406440ba8076021e03680958123⟩, ⟨0xd64e9bc3c010007c03ac1c20dc0680280100071028813c060019,3,0x2a0059804b⟩, ⟨0x69bc1f00eb07083401820b405881c409e04101a8090032014,33,0x19500e204600ab80b70196057004080830108010804b807f0136047808f8170025401d8084017a021e04ac091804c018e04dc09e817102da05a80b40166⟩, ⟨0x1d60e10680338162090043813c040009,42,0x210083010003340b00095032c02f808500660012002c095812301b60050087819200ec005c000004c018e05d4024019102c6049403c00da026e05c40b6816a02d00598092016202c200ec0ca00f2⟩, ⟨0xeb070834019c0b1048021c09e020,72,0x15a01bc04e008e00b6025404100c200d8057405f005200aa015c0850031006400d0033001a001a005802180420106020005500a9015801380268050015600940cb8140027404dc0b8804c024e05b4063816a02d0059803c0124002e05880240161007606500790122018c05ac0940163024a0000084017a032406440ba8076021e03680958123⟩, ⟨0x7583841a00ce058824010e020,58,0x58815c00ac063c04a80320122057405480ac006e013402800ab003c0090012801300180130003803a009205840998131003005880b880790248049c0b68166018e05a805380a6033005e8084019203220488063012b024605ac0940165024c036c00a000000ec043c06d0175⟩, ⟨0x19e713203ac180021,10,0x2b805802ba024c088810c0256048c0b58128⟩, ⟨0xeb070834019c0b104c824010e009,36,0x2c0033404a818d030402f8085009f00560604005800000ec011003c00a702d604a00b500c702d00598092017502f406680b10161007605cc0790199021e03680958123⟩, ⟨0x33720eb07083401680b104f826410e0790278104042008,19,0x2b806a809f0318018404d012202d604a006d800000ca04900bd019a02c4043c0958123⟩, ⟨0xd3784001d60e106803041620a9050027c13208703e81e40c004f,15,0x63404f80be015c042807f80d4024405ac09400db00ec05a80b40166⟩, ⟨0x7583841a00ce0588264120087,39,0x1a00020066033a02d4066815f02c002540ce019b024a000003b0065006a01e0053816b0250031c032016a02d00598092017502f406680b10161007605cc0790199021e03680958123⟩, ⟨0x3ac1c20d006702c4120087,16,0x2bc012804a804800c4067801d81730332043c06d00f20256048c0b18125⟩, ⟨0x1f20eb07083401800b50588264120087,2,0x6c00d9⟩, ⟨0x4041d60e1068030016a0b104c824010e07802080d4040009,51,0x45408b0119010c03e00ac814c028203a406e809e01d0037c014808902c2024803f007b02c4017c02e0059024804e80b3017102d0030c063810c0220047c0910121018c04980b7012901b600500000076033e03f40d00090022204ac09180d1⟩, ⟨0x2020eb07083401800b5058826412008702080d4040009,39,0x43804e80f5029c05280a200ef0200019c04f0008005200e80b08162024805980b4016a02da05c409d005a03420344086010d024c036c00a000000ec067c07e8090022204ac091802c⟩, ⟨0xd4e04001d60e1068030016a0b104c824010e009,23,0x3d407b014a028803bc0800067013c0020014803a02c2058809201660218043409300db0028000007e802c⟩, ⟨0xeb07083401800b5058826412008702080d4040009,19,0x4e80b8805a002a05b4063816a02d0068c0d1007601f6068004801110256048c0050000⟩, ⟨0x7583841a00c005a82c41320900438104040009,20,0x1ba050c015815202ee039c05a812c020c03840af816002ba01e80d2012b0246067c07e8111⟩, ⟨0x10107c03ac1a00cf06002c414009904a024010e07802080d4040008,50,0x8a811a01d403ac043801d02b205400a60141007203b000f000c01d0037c01d00d401120584049007e00f6058802f806000b2049009d013102cc05c40b400c3018e047c09100c602dc04a406d80010028000003b0090022204ac09180d1⟩, ⟨0x1d60e1068033c1920b804c825011c087,3,0x35808000fd⟩, ⟨0x37ac2110bc04041d60e103c814409203801a8044010005,31,0x22805c8083019c0328050811d023802d805e0003007c047808f80bd018805b8094816c02d2059c0b28126003003440b780c502e20488063000c⟩, ⟨0x10107583841a00c005a82c4132090043810406a020,50,0x13801900d4011c07f01a7013c06a001c801e003e003001d016102c404900b3016802de05a8062816d025e04d009f0171027204e009d007d00b406980688122018c049806d8014000001d80cf805101fa03ec0d00090022204ac09181a5⟩, ⟨0x7c41d60d0067830016a0b10500264120087,6,0x71015001ae05600908112⟩, ⟨0x8083ac1c20d006002d4162099048021c082020,17,0x14b01ea055008e00e7025804180b0015d00f406a4086010d0256048c0cf8111⟩, ⟨0x7c02000f107583401620a9,4,0x226042c0900121⟩, ⟨0x8003ac1a00cf06002d41620a90500264120087,13,0xdd01c4050c0a80149028e03d40d6010c021a048408901aa⟩, ⟨0xd883ac1c20d00678264128087,16,0x20403e407680eb01c4050c07881500292051c0a401220242044806d80fd⟩, ⟨0x1d60e1068030016a0b104c824010e020,26,0xa28154008c0378073806b01a0046c0b40166012602500d580d1035a03d00d701a001f60430086816b0250067c02880fd⟩, ⟨0x13809901d60e1068033c132087,21,0x10501ee03e8081810202a202bc08c010701ce02d4096010602be05800ae81220256048c06d80fd⟩, ⟨0xeb070834019e0b5054827c132087,6,0xa180dd02a4037807380fd⟩, ⟨0x7583841a00c00588264120087,23,0x5880498063008206c407a01ae035e03ec08781b00222043008680f202d604a00b1812501b60050000019f⟩, ⟨0x2000f907583841a00cf05a826410e060,14,0x8a00f9016403ac0aa8150028605040a100e50208048806d80fd⟩, ⟨0x4001d60e1068032417009904a022010e060,12,0x164034c0aa814e029a050c0a201410284037008000fd⟩, ⟨0x35380eb0640248120009,8,0x2c205880150124013c05980790126⟩, ⟨0xcc04001d60e1068033c1820b5054826410e060,18,0x5a011702ac03e807c815302a2040807100e001de03b809101210224036c07e80d4⟩, ⟨0x4001d60e1068033c1820b5054826410e060,14,0x590102022803e4075815502a0050c0a08142036c048806d80fd⟩, ⟨0x35900eb070834019e0bc05c0278132094048022010e009,25,0xa5014603cc07800f901a6053807c014f029a050c0a20141028403700748100036a05a008601100244048406d80fd⟩, ⟨0x6a702200eb070834019e0b804c82501200870388184060009,12,0x7400380b0803902c4069c09201b502cc036c00a0000⟩]
def os : List (Nat × Nat) := [(380,0x8883e01e00eb05a014009e04101a80c0048014), (381,0x35900f807583841a00c105a02c41320870278080022009), (382,0x6c8c3f80f807583841820b405881e409e0410100044012005), (383,0x1f00eb07083401920c105a02c41320870278080022009), (384,0x7583841a00ce05882641200870278080022009), (385,0xcdc84001d60e106803241820b404c821c0f2009), (386,0xd9183ac168079038813c09204101a80c0048014), (387,0x3ac1c20d006702c4132090043813c040009), (388,0x1d60e10680338162099048021c040009), (389,0x13203e01d60e106803241820b104c821c09e04101a8080022008), (390,0xcf303e01d60e106803241820b4058826410e04f01a8080022008), (391,0x8883e01e00eb028013c08203000a0030010005), (392,0x1f00eb070834019c0c105a02c41320870278080022008), (393,0xcdc87f03c00f807583841b00d006082d01620a00278104040005), (394,0x19b907c03ac1c20d006483041680b104c821c09e020), (395,0x6c8c1d60b403c81c409e04902080d4060005), (396,0x66e41d60c105a02c40f204f0248104010005), (397,0xd9183ac0fa079038813c092030), (398,0x1d60e10680338162099048021c09e020), (399,0x6c8f4dc1fc07c03ac1c20c105a01e408203c018008001e005), (400,0x6b274dc10007c03ac1c20d0064830416809904380c004000f), (401,0xeb070834019c0b104c824010e020), (402,0x1f00eb0670300168098048021c060020), (403,0xd6403e01d60ce05a02c4130090043813c040011), (404,0x1d60e10680338162090043813c040011), (405,0xd64e9bc3c010007c03ac1c20dc0680280100071028813c060019), (406,0x69bc1f00eb07083401820b405881c409e04101a8090032014), (407,0x1d60e10680338162090043813c040009), (408,0xeb070834019c0b1048021c09e020), (409,0x7583841a00ce058824010e020), (410,0x19e713203ac180021), (411,0xeb070834019c0b104c824010e009), (412,0x33720eb07083401680b104f826410e0790278104042008), (413,0xd3784001d60e106803041620a9050027c13208703e81e40c004f), (414,0x7583841a00ce0588264120087), (415,0x3ac1c20d006702c4120087), (416,0x1f20eb07083401800b50588264120087), (417,0x4041d60e1068030016a0b104c824010e07802080d4040009), (418,0x2020eb07083401800b5058826412008702080d4040009), (419,0xd4e04001d60e1068030016a0b104c824010e009), (420,0xeb07083401800b5058826412008702080d4040009), (421,0x7583841a00c005a82c41320900438104040009), (422,0x10107c03ac1a00cf06002c414009904a024010e07802080d4040008), (423,0x1d60e1068033c1920b804c825011c087), (424,0x37ac2110bc04041d60e103c814409203801a8044010005), (425,0x10107583841a00c005a82c4132090043810406a020), (426,0x7c41d60d0067830016a0b10500264120087), (427,0x8083ac1c20d006002d4162099048021c082020), (428,0x7c02000f107583401620a9), (429,0x8003ac1a00cf06002d41620a90500264120087), (430,0xd883ac1c20d00678264128087), (431,0x1d60e1068030016a0b104c824010e020), (432,0x13809901d60e1068033c132087), (433,0xeb070834019e0b5054827c132087), (434,0x7583841a00c00588264120087), (435,0x2000f907583841a00cf05a826410e060), (436,0x4001d60e1068032417009904a022010e060), (437,0x35380eb0640248120009), (438,0xcc04001d60e1068033c1820b5054826410e060), (439,0x4001d60e1068033c1820b5054826410e060), (440,0x35900eb070834019e0bc05c0278132094048022010e009), (441,0x6a702200eb070834019e0b804c82501200870388184060009)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 380 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x17f0bd85e82de16a8b005782b01500a5c4ce24312088e847223711b08c045820710308143b61cb0db068c3441970ca86283101870c285f427a10507603a41ce0c306082f41760b505702b01560aa054824c11808b03c81d40e807003781b80ae04e01f80f4056028 else (if page<2 then 0x37b1ba0dce6dc36d9b60da26d03569a7ccf667a33919b0cd46663241900c065fa2fa1788b845be2d39694a1850b28113b09d44ad253927893a49c24a124c92444a21e90ec87242e20a10187de3eb1f50fa07cc3da1eb8f3c77c3bc1d28e7472e34919b8cd8608300 else 0x5922c895f2ae556e2b5559aabb5542a9d53ca72536a9b14b6a59526290947ca3c4f4a6fd3409644b0257d282938490a32918c8af454229d14885942c215d0a284d41f20ed0608294131ffcfba7d33e81f24f427973c41de8e7673a39a1cc8e2070f3871c34e126f8)) else (if page<4 then 0x71838b9c5adf56f2b6e1b6cdb36d6b5ddae4d6e684b3fd982cac653b289930c97641b1fd8f8c7063731a98cec65631b1818b2c5862bb1598a2c50625b0e186ec3661a309d834c19609b0357cabe25e52f25740b9f5cf2e75720b8f5abacf966ab345992cad650b27 else (if page<5 then 0x904c7e63d51e88d7464231b18c8bb45c62c715f8a4c51627913a89cc4e226f127891c42220d105882440a20310087ec3f21f70fa876439219f0ce86643221870bb858427212b08c839c135fccfbd7bb3d85e8af2e77c3bdddeae9e745b9e1cc6e4e724b91dc8ce43 else 0x9bdcdea6f33789bb4dd66e135e9accd5a68d3429a0cd0267f33d99d4ce666f33599a4cce66332d9934c9264530a984cc225f32e9973cb9a5a72c7959caca56329c94d4a665312979494a224f526192a494a4a3250927c8de46d234919c8ca46320b))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4935 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4935 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4935 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4935 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4935 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 50, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4935 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 370) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4935 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4935) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg370 : ∀ k : Fin 10, 4935 ≤ seedRef (370+k.val) ∧ seedRef (370+k.val) < 4988 ∧ seedMask (370+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (370+k.val)-4935) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 370 ≤ i) (hi : i < 380) : 4935 ≤ seedRef (i) ∧ seedRef (i) < 4988 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-4935) := by
  have h := origin1Pg370 ⟨i-370,by omega⟩
  rw [show 370+(i-370)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4935 ≤ i) (hi : i < 4988) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (i-4935) := by
  simpa only [show 4935+(i-4935)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt1 (i-4935) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4988, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State1) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs370 : i < 370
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
theorem osLen : os.length = 62 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 62, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<62) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<62) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State2]
  by_cases h : i<4988
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4988 < 62 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4988) hj
    change Sat f (wantedMask (i-4988))
    rw [q]
    exact outGood f good _ hj
