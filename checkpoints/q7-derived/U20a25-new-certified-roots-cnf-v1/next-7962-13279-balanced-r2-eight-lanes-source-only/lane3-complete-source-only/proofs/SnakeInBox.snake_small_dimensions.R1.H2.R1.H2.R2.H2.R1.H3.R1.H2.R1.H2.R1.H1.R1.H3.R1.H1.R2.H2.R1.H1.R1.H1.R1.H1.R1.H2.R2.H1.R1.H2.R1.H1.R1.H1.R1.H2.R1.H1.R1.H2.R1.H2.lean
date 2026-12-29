import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x8a009002800c004, 0x28806402a013008a004, 0x3401840b004101800a4032005, 0x12504600b005502480e0032007, 0x33812408e007, 0x4600c20490208064028008, 0x5200d00580248118088008, 0x5200d0058028012408c008, 0x930148064014009, 0x112009, 0x334411804c024c0b004901c008002800a, 0x3344118064824c12208902c00dc04000a, 0x69bb3a200b, 0x34d800b, 0xcbb6524120010, 0x65d8120010, 0x308104042011, 0x2080c4052011, 0x1a6c02080e8062011, 0x388104062011, 0x1a400540104062011, 0x8140f207202d0164032012, 0x126013, 0x4600b0038010006402c014, 0x74032015, 0x66015, 0x7a015, 0x9b01d807c03801b80c804c016, 0x1b807c032017, 0x19a404e0260038018, 0x6688130018, 0x308104042019, 0x104072019, 0x308164092019, 0x3c81840b2019, 0x132019, 0x2d80ec03a01b, 0xce804001820bc05b82c0140096048021803c01c, 0x668813801c, 0xa002000c204101f00e006001d, 0x19d00cf03781820b7050026812c01e, 0xcdd668c13c01e, 0x674013c01e, 0xa001f40c204101b80c004001f, 0x30810404201f, 0xbf02000fe07d03b016c07c01f, 0xdd585f81fc079035818407c01f, 0x3f81840be01f, 0x12505001c008001d80e0060020, 0xa0020008203e01e00e0060020, 0xa001f40c204101f00e0060020, 0x6bdb58f9a204e026012607d03080f0070020, 0x608104062021, 0x408184082021, 0x6f5f75624a07e82f81780bb059028013e09a04b02000ec06e01f00c005e026, 0x3380dc05e027, 0x1bc0ce027, 0x34dc0a801d00b8058028, 0xd3702a00d6028, 0x34dc0ba05702b0150028, 0xd376744150028, 0x69b0150028, 0x2080c405a029, 0x34dd9d102080e8062029, 0x1a6c02080e8062029, 0x388104062029, 0x104072029, 0x34819c092029, 0x3c81a40ce029, 0x1a6ece880e805c02c, 0x1a6c06082f415c02c, 0x10407a02d, 0x3f81bc0ce02f, 0x3f81c40de02f, 0x15e02f, 0x608104072031, 0x60810407a031, 0x1a4005401c4082031, 0x162031, 0x10e839817c0b7054027c126036, 0xdb02f81700b7059029812c036, 0xdb03d817c0b805b82c812c036, 0x4ce036, 0x104072037, 0xbf02000fe071033817807c037, 0x5e0100079034019c0b0037, 0x3c81dc0ce037, 0x3f81e40ee037, 0x7c83a01ca0d805e02e016e0b205802a4128037, 0x99816e037, 0x6eaf6460fc07502000f20720320160082038, 0x1b50d9185e00f207603a01c4082038, 0x5e010007903b01d00b0038, 0x5e010007903b01d00d0038, 0x3f81ec0b603b, 0x3f81f40f603b, 0x17603b, 0x1f408203d, 0x60820408203d, 0x5f810007f03b01b80bc03e, 0x2fc08003f81cc0bc03e, 0x5f810007f03d01d80bc03e, 0x5f810007f03d01d80dc03e, 0x494040, 0x2f007903b01840aa041, 0x4081f40c2041, 0x4081fc0c2041, 0x37560fc04001e40d6041, 0xda76c842f007903b01d00e2041, 0x6082f4142041, 0x808304142041, 0x6082f4162041, 0x808304162041, 0x80830417a041, 0x288134092045, 0xd4e69b4190048, 0x6a68190048, 0x3c81840b2049, 0x5e010007903b019c0c2049, 0x1b2204981680ac054, 0x3e01d409303901a80cc06403081680b2056, 0xdd503e01d409303081680b2056, 0x3c81840b2057, 0x5e0100079034019c0c2057, 0x2f008003c81d80d0058, 0x35edac704981e40c2059, 0x1b2059, 0xdeb83a412605a, 0xd926bdc1b405a, 0xe605b, 0x6eaf3440c105e82000d6061, 0x6d4b64610007c83d01d40e106e82f81780b8050027c126061, 0x708374142061, 0x7083641a2061, 0x7083741b2061, 0x70837c1b2061, 0x99c1c2061, 0x6d4b6460ea03901a80cc064, 0x37afb2507503980cc064, 0xda76c840cc064, 0x1ca065, 0xda76c841cc066, 0x1bc0d2067, 0x3c81c40d2067, 0xd6067, 0xe6067, 0x6eaf64a067, 0xd9183c81d40e903c01c80e006a, 0x36460f007501c80e006a, 0x36fdb4f07803a80e006a, 0xdbe6d3c1d406a, 0xdbf6d441d406a, 0x6d4c1d406a, 0x6deb64206a, 0xde06b, 0xf606b, 0x69bb3a206b, 0x34d806b, 0x1de06f, 0xdbe6c841e0070, 0xdbf6c8c1e0070, 0xdd56df41e4072, 0x6dfc1e4072, 0xee073, 0xd926b1c126073, 0x6c88126073, 0x1f40f2075, 0x3755b7b07c03c80fa075, 0x1ee077, 0xdd56c841f0078, 0x1f2079, 0x1ba907f03f00fc07c, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x202081, 0x3100c80540260112086, 0x6520114086, 0x126087, 0x6401a00b0050024411c088, 0x3300b80500264126088, 0x6a01d00b805802a4148088, 0x58824411a089, 0x58824411e089, 0x6482a4122089, 0x6482a4132089, 0x10e83a81820be058828013e09d04b024411c08a, 0x4520ea05d02b815808a, 0x12608b, 0x6701780a004e826812808c, 0x67817c0a004f826812c08e, 0x57827c12208f, 0x67827c12208f, 0x4001e20ec07403841820be05e02e0140091, 0x708304142091, 0x7883841a2091, 0x12a093, 0x12e093, 0xec06601f00e005c0280132093, 0x3300f90708280132093, 0x136093, 0x2000ff07c83d01d00e607002f81780b7054028013e093, 0x10007a02f81780b80580290140093, 0x4380fd07282e0148093, 0x166093, 0x4420e907282f0170093, 0x1aa093, 0x1ae093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0x6c8b58e093, 0x6eab58e093, 0x3640093, 0x6eab750093, 0x6701b80bc0500274134094, 0x8841e80bc05c02c8148094, 0x8941e80bc05c02c8148094, 0x8b01e80bc05c02c8148094, 0x6781bc0be050027c134096, 0x7601c00d906b0350190098, 0x7c83841b2099, 0x10006f030417c0b8058027c13a09a, 0x49609a, 0x70830414209d, 0x30417a09d, 0x7e83841ba09d, 0x70830414209f, 0x6082fc16e09f, 0xe004001820be05e02e01600a0, 0x13309281b20a1, 0x3941520a5, 0x39415a0a5, 0x3a41ca0a5, 0x3b41ca0a5, 0x5b82bc1520a7, 0x7483941920a9, 0x7c83a41ca0a9, 0x1a6ece882e815c0ac, 0x30417a0ad, 0x1a6ece8830417a0ae, 0x6082fc16e0af, 0x7c02000f107703a01a00b0, 0x3041720b7, 0x7f830417e0b7, 0x7f83e41ee0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01d00b8, 0x30417a0bb, 0x7f02000fd07a03b01b80bc, 0x3f41820bd, 0x4940c0, 0x8083e41c20c1, 0x8083e41e20c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x8083fc1fa0c1, 0x7c83841b20c9, 0x7781fc0e006f83681ac0ce, 0x9984940e0, 0x1ce0e5, 0x1d60e5, 0x7e83c41da0e5, 0x3e41ea0e5, 0x6dfb64a0e5, 0x6eab6460ea, 0xdebeeaf6a60ea, 0x41a119, 0x42a119, 0x37ae119, 0x410129, 0x428129, 0x40a137, 0x408141, 0x37ae141, 0x412145, 0x42a149, 0x408179, 0x41a179, 0x428179, 0x37ae179, 0x40a17f, 0x41817f, 0x37ae17f, 0x438189, 0x438191, 0x438199, 0x440199, 0x43819d, 0x44819d, 0x45a19d, 0x43a19f, 0x44019f, 0x44819f, 0x45019f, 0x4401a9, 0x43a1b7, 0x4401b7, 0x44a1b7, 0x4381c1, 0x4401d9, 0x43a1df, 0x4381f1, 0x4381f9, 0x4381fd, 0x4581fd, 0x3345977, 0x33a19a3, 0x33759a5, 0x34dd9bb, 0x34d99d1, 0x34d9a41, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x369db23, 0x37adbab, 0x1fe0f907a03a81d00be05e82dc13e093, 0xe805f02dc1600a90530290126036, 0x7282dc12603f, 0xce803941700a90500264126091, 0x7e02000f907283841920b8, 0x4420fd07282e0148093, 0x7e02000f907403941b00b8, 0x12804981a00ce0300148064014008, 0x8003d01e20e807283401780b70580290140093, 0x4001f20e506c02dc152093, 0x1f9080039416e0a80528280126036, 0x1bd7070818408202000e8068032008, 0x6eaf34414007283841700a4050024c10006101f00e0060020, 0x6c8f4d810007c83941c20b7050024c0c2018, 0x6c8f34410007c83941c20b8052028012607203080f8052018, 0x36479d108003e41ca0dc06c02f016e09303080f0040011, 0x6eaf5399a206402f41500930308160040019, 0x2f008003c81cc0b0038, 0x1ca0b7049818406c01f, 0x375610007c83941780b7054028012607e01e00dc060020, 0x6f5f4d80b7040010407c03701800a4040008, 0x6f5c10007903380dc060029, 0x83410007903380dc060029, 0x37afa6c07282e015209304001e40ce06101f00dc06001f, 0x10007e83d01e20ec07402f01740b705802bc140093, 0x2fc08003f81f40ce06101f00ec06e01f, 0x5e023008003c81d80c203801b808003e019, 0xd4d05e02300e805c02c01520a4050024c100079033818406e01f, 0x19a208c026012606102480dc04000a, 0x1d00e506c03241780b805802a4126088, 0x100079033810407c03c01b80c0052020, 0xdd4edf353414107e03941700b0054829014009303c818406e01f, 0x2000e505b824c0c201f, 0x6eac1f20e505b824c0c201f, 0x3e01ca0e006482f01700b00548260126088, 0xdd584041f00e507002e012607803080f806e01f, 0x1babda784041d40e0054024c0f206101f00dc06001f, 0x3757a6c080839415009303c81a80cc06101f00dc06201f]
def ts : List Step := [⟨0x1bab080839415009303c81a80cc06101f00dc06201f,12,0x112029006a013d02760598086808a0210041c0460140⟩, ⟨0xdd58928202079035818407c01f,8,0x20601ac017006701f802c008f0140⟩, ⟨0xdd584041ca0e0054024c0f206603080f806e01f,9,0x16502ce023406b0108020e05a007000c9⟩, ⟨0x1bab08083a81c00a804981e40ce06101f00dc06001f,9,0x13d01a804ec09f803d02ca05580580140⟩, ⟨0x1babd36040415009303c81d80ce06101f00e006201f,29,0x5e00ee019401780a0015e03fc08180ad014c017403d80400088013401e813a01f802c008f00a20122034c034011b0280019c07000c9⟩, ⟨0x1babdbf6d3c2020fd07503040d406703080f806e01f,9,0x54005e025405780ff020602c008f0140⟩, ⟨0x6eac2020e507002a012607903080f806e01f,37,0xaf020000b404a008000b601f4053005a015a05b009f80d4027a04ec0b5816a012e028802b0092012205a406880d301f80420046005300ce02c008d811e028005a007000c9⟩, ⟨0x1babda784041f00e507002e012606101f00dc06001f,45,0x49008a025409b00a2003c056c0318064018e015c017812f024402bc0a300ff020602b40238030005600c4069813c027c0348084002c00a602c003700fc00ce044008a811b023c05000b400e0019203a00b68164⟩, ⟨0x1bab08083f41f00e507002e012606603080f806e01f,36,0x27604f409c80d4026c022400f015b00c8031c02b802f025e04880578146020602300160053016001b807e0067021a0420088011b023c05000b400e0019203a00b68164⟩, ⟨0x17e0bc03e01d409304001fc0fa07903901a80cc06403080f806e01f,10,0x3d007800b800b402b805300ce038006480a6⟩, ⟨0x3757a6c08083e01ca0e005c024c0e406603080f806e01f,50,0x5816300e800880ae801e028800380098095020002bc0b8013d01a8022405100d3016402f4059808c005802c0037007100e0019c07e010d0210044008d811e028005a007000c902da05900b7008d01ac041c056816f001a04d409b0139⟩, ⟨0x1babd3604041f00e507002e012606603080f806e01f,34,0xaf00ba00e8007803a807e027a056c03f81520148028c0408171026c04e40160053016001c4038006701f803800648110023605b40b2008a0210041c0460140⟩, ⟨0xdd584041f00e507002e012606603080f806e01f,16,0x112029006a013d027605c8045008c020e04340a0010802d0059007000c9⟩, ⟨0x6a682f011807282e01600a9050024c100079033818406e01f,6,0x76807402b803a003b0056⟩, ⟨0x37560e505b824c0c201f,47,0x2bc080002d0128020002d807d014c0168056816c027e035009e8174012e028802b0092012205cc0b6816802c8058808f011b0220050006880d301e80420046014300a6022002c8153016001b8038016100ce03f007000c9⟩, ⟨0x6ea41fc0fc04001f00e206703080f806e01f,5,0x54005e047805580ac⟩, ⟨0x375214107f02000e206703080f806e01f,6,0x2a002f023802b808a0115⟩, ⟨0x1f20e505b824c0c201f,64,0x17202d806e812f0254051002c00d9001c03b80740013009a00c40bb806102ec027c07f01010204042806780d0018a033405900bd016603d00a1802c00a6022002c8153016001b8038807002c2019c07e00e00192035c09d008b012c0284052810c01a6042004e80d6011804d409b0139027604f406a8175⟩, ⟨0x3753b7cd2004041fa0a804981e40ce06101f00dc05201f,16,0xa800bc08e80ae02ae0558026809f01fe040c06b006701f8038006480b0⟩, ⟨0x6ea41f808003c819c08203e01b80c0052020,4,0xc202b00af8156⟩, ⟨0x6ea81fc0fc07c03a812608003e01a00ce06101f00ec06e01f,14,0x2f007900ca01ec02a802f023c046c05580ac01ae015805480d6⟩, ⟨0x6ea82020f807502a012606703080f806e01f,37,0x15a023802b808c011b00ba029c0bd8100013e0100020817a02f2011001e80fc0058014c03380e0019202c006b80a1014a0430069813a0132027409d813d01aa015805480d6⟩, ⟨0x1ba9dbe66882020fd07c03941c00b8052024c0f206703080f806e01f,25,0x54005e04700570118023601f0011001e018e023c0978122013e051807f810301ac02c003700fc00ce03800648056⟩, ⟨0xdd4e9b02800fc07282e015209304001e40ce06101f00dc06001f,7,0x2b001581580058019c07000c9⟩, ⟨0x37afa9a07282e01600a9050024c100079033818406e01f,3,0x5d008d8110⟩, ⟨0x69b02fc0e505c02a414009304001fc0fa07903a01c80ce06101f00dc06201f,33,0x19002e006c00e010f002a044c00f011a0230051002e800e007002380090063005a056800b00b2017a02cc016005300ce03800648135026c04e402b002f⟩, ⟨0x353420d07282e01600a9050024c100079033818406e01f,3,0x5d008c810e⟩, ⟨0xe505b824c0c201f,65,0x163017201d00ae810f02880468007006c0026027c08000ae030004740c080a7015805fc0bf016002fa03a00be0056015205e009a808b013204d804b000d013a04e4050813b014a04f408600d701aa05d4038007100dc02c00b0808800b2054c01600d301ac02c805e80b300ce03d007e00e0019204200460143⟩, ⟨0xdd583e41ca0b704982040c2036,24,0x1f004c8067012b0258014407d80f601ea02b4057806900d40318066806701e8042807e810600a403f007000c9⟩, ⟨0x69b02800fd07282dc150093040018406c030,24,0x1b0038c0918026009e009c07200e5008400a809b003d02720314033810702860608083005201f603f007000c9⟩, ⟨0x3757ac7072824c0d4066,9,0x8901480350086808a02800420083808c⟩, ⟨0x1babd4d03e41ca0b7054024c0c2036,44,0x9c00c4073001a02a200140108008003e01d000f0145019004c8090812e009e03900728042005404d801e800d027204ec03380f4020e04f806901080286060807e810600a403f007000c9022004540a00183⟩, ⟨0x1bab07c839416e0a804981980c2036,42,0x13804e004c039806c012e0246013c04180e401ca0208021002a026c00e804e018501a804f40c300c500ce03d0083813c027c03480a18182021403f4083005201f80380064810d021004540a00183⟩, ⟨0x1a9a08c03d01bc0c805b829014009804981840b001e,23,0x9800c00e20014036400f8020024e00780140136001a04e403a013b018a0318066806701e803f007000c9⟩, ⟨0xdd583e41ca0b704981980c2036,36,0x1b404a00410028026c02700c2813d0310041004380de01ce01f80a500e8030e060c0880140018a031806680f4027804f806901080304042807e810600a403f007000c9⟩, ⟨0x3e41ca0b704981980c2036,14,0x4b009d014204ec052813d021803540c4808d01a603580840107⟩, ⟨0x6eaf4d80e505b82a012608003080d8060020,11,0x2b40c20032028604540a00042007a019c07000c9⟩, ⟨0x1babd3603e41ca0b7054024c0c2036,43,0x1f807b815101260398020804e0316051400f8132025c053802780e401ca00a809b003d0272034c03380f4020e04f80690108030402a808500fd020c014807e00e001920244048018a0306035009e8186⟩, ⟨0x6c8c1fa0f907282dc1500a004f824c0c2036,21,0xeb01f40330099804f0106039407a0107021403f40830052013002400c5010801f603f007000c9⟩, ⟨0x6eac1fa0f907282dc1500a0049818406c030,40,0x1d603e806d0134024a049006c00e3004c009c021003c005200a80c680fb018a033403380f4027004f009f00d20210050c0c1010a01fa041802900fc01c003240c181150280035009e8186⟩, ⟨0x5000fa06102080f8060019,3,0xc800f8020⟩, ⟨0x33a00f907302dc1500a004980d803c018,12,0x242013c06400e5003c00a809b00fc020c014807000c9⟩, ⟨0x6c8f3440f907282dc1500a0049818406c018,24,0x28e052c07500de029e007807a014301fa041802900fc01c00324048818a007806400c10107027804f80690108⟩, ⟨0x37560f907282dc1500a0049818406c030,46,0x4180d801c4007406401230242013c07280290322009c021003c0320063c056818e018a019c07a0107026e04e009e013e01a4050c0c1010a01fa041802900fc01c0032404c0090031404200c181150280035009e8186⟩, ⟨0x1bab07c839416e0a8049818406c030,25,0x270084009801e002900540384072019200ce03f009c013c027c034808401430304041802900e00192060c08a8140⟩, ⟨0x6c8c1fa0f907282dc1500a0049818406c031,41,0xe901de05240ac80c40212003c049809500c00044020803f026a00f0014802a031a03ec0338138027804f80690108030402a808500fd020c014807e00e00192024005100910314034c09f804e⟩, ⟨0x6eaf3440f907282dc1500a004f824c0c2036,29,0x2100e605440a280e6026404b802780e501e8041c09f00d2021003f408300520318013801a019301f8019c07000c90322035009e8186⟩, ⟨0x33a210007a03c41d00e507082f01740b70580280126091,15,0x3c807780c201d203ac0a480f401f80380064813c027c034808400c4⟩, ⟨0x37579a207c839416e0a8050024c0c2036,55,0x900a60080004c00cc0710196001e024c04a806000220104004003f0078003001501950046064409a80d1027804f80690108030402a808500fd020c0148048010b014402440c500d3028004fc027004b0068013003380fc01c0032405681940326035009e8186⟩, ⟨0x1bab07c839416e0a8050024c0c2036,58,0x33009e00be03cc05780a8010a050407c014701cc04c8098812e012602540278041007e039401e0029026c065c056819400ce03d00838138027804f8069010802860608055010a01fa041802900fc01c0032404800a2012206280698183023c050009f80d4027a06180270193⟩, ⟨0xdd583e41ca0b7054024c0c2036,33,0xe026a0540014802a0108030c07380e400da066002600340326035009e8186016402f40598067027004f009f00d20210060807e810600a403f007000c9⟩, ⟨0x1babcd103941c20b80520280130093040018407c030,9,0x14d003e008000f006701c0032408a8140⟩, ⟨0x69bb3460f406f02dc1520a4050024c06c01e,19,0x3b002800f1025a0364094012701b803940148136018a031806680f401f803800648138⟩, ⟨0x33a010007a03a81d00de05b82c01520a4050024c06c01e,16,0x17803e407800ec0196050809480e5005000a805e80c601e803f007000c9⟩, ⟨0x6eac1f20e505b824c0c2036,47,0x49406d80d801c4009800c000a00e6003009c819c009c007c010019a003c066c0820086010e0378073807e029403b807401990220060c0a000c5019a019c07a013c027c034808401430304042807e810600a403f007000c9⟩, ⟨0x9303381900c204901800a403200a,23,0x1c80008007000c00100018117021e04580000112022200080a40016017a010803380e0019200200108043⟩, ⟨0x3e41ca0b7054024c0c2036,54,0x5a00c001880118007009f01cc00f800a004d009c067803a00b1028a008c099012e023e04800c8004f007a035805900bd0166019c07a008c020e03f405080d30122062809d000d026a04d807280e4005404e409d813d01aa06740c1010600a403f007000c9⟩, ⟨0x1f20e505b824c0c2036,31,0x3640378127033800a0043814a01dc03a00cf80e4005404e409d813d01aa067407e810600a4031406300cd00ce03d007e00e0019204200c1010a⟩, ⟨0xdd584001f20e505e02dc1500a004982040c2030,9,0x15400c400d4035006701f8038006481a0⟩, ⟨0x19d008003e41ca0e005e02dc1600a8050024c03c01c,26,0x608105017e0328098012601d404b806f80250196039805980d101a0031807a01070214039401500fc01c003240130136⟩, ⟨0x19a20cc03a817c0bc05c02c414009f04e824c0c2021,20,0x24602ec05f00b8016e02d400f000e003e004006280c6016402f4059806701f803800648135⟩, ⟨0x1bd7d3666883300b7054028012608001f00dc060020,12,0x3c02d4004000902aa00f4006806701e803f007000c9⟩, ⟨0x2fc08003f81d80d603e,3,0x19804d809a⟩, ⟨0xdd5e9b81fa0be05e02b01500a004f824c10007f03b019c07c03a01b80c0058028,11,0xd801d8048006e012801c80c6019a03800648140⟩]
def os : List (Nat × Nat) := [(359,0x1bab080839415009303c81a80cc06101f00dc06201f), (360,0xdd58928202079035818407c01f), (361,0xdd584041ca0e0054024c0f206603080f806e01f), (362,0x1bab08083a81c00a804981e40ce06101f00dc06001f), (363,0x1babd36040415009303c81d80ce06101f00e006201f), (364,0x1babdbf6d3c2020fd07503040d406703080f806e01f), (365,0x6eac2020e507002a012607903080f806e01f), (366,0x1babda784041f00e507002e012606101f00dc06001f), (367,0x1bab08083f41f00e507002e012606603080f806e01f), (368,0x17e0bc03e01d409304001fc0fa07903901a80cc06403080f806e01f), (369,0x3757a6c08083e01ca0e005c024c0e406603080f806e01f), (370,0x1babd3604041f00e507002e012606603080f806e01f), (371,0xdd584041f00e507002e012606603080f806e01f), (372,0x6a682f011807282e01600a9050024c100079033818406e01f), (373,0x37560e505b824c0c201f), (374,0x6ea41fc0fc04001f00e206703080f806e01f), (375,0x375214107f02000e206703080f806e01f), (376,0x1f20e505b824c0c201f), (377,0x3753b7cd2004041fa0a804981e40ce06101f00dc05201f), (378,0x6ea41f808003c819c08203e01b80c0052020), (379,0x6ea81fc0fc07c03a812608003e01a00ce06101f00ec06e01f), (380,0x6ea82020f807502a012606703080f806e01f), (381,0x1ba9dbe66882020fd07c03941c00b8052024c0f206703080f806e01f), (382,0xdd4e9b02800fc07282e015209304001e40ce06101f00dc06001f), (383,0x37afa9a07282e01600a9050024c100079033818406e01f), (384,0x69b02fc0e505c02a414009304001fc0fa07903a01c80ce06101f00dc06201f), (385,0x353420d07282e01600a9050024c100079033818406e01f), (386,0xe505b824c0c201f), (387,0xdd583e41ca0b704982040c2036), (388,0x69b02800fd07282dc150093040018406c030), (389,0x3757ac7072824c0d4066), (390,0x1babd4d03e41ca0b7054024c0c2036), (391,0x1bab07c839416e0a804981980c2036), (392,0x1a9a08c03d01bc0c805b829014009804981840b001e), (393,0xdd583e41ca0b704981980c2036), (394,0x3e41ca0b704981980c2036), (395,0x6eaf4d80e505b82a012608003080d8060020), (396,0x1babd3603e41ca0b7054024c0c2036), (397,0x6c8c1fa0f907282dc1500a004f824c0c2036), (398,0x6eac1fa0f907282dc1500a0049818406c030), (399,0x5000fa06102080f8060019), (400,0x33a00f907302dc1500a004980d803c018), (401,0x6c8f3440f907282dc1500a0049818406c018), (402,0x37560f907282dc1500a0049818406c030), (403,0x1bab07c839416e0a8049818406c030), (404,0x6c8c1fa0f907282dc1500a0049818406c031), (405,0x6eaf3440f907282dc1500a004f824c0c2036), (406,0x33a210007a03c41d00e507082f01740b70580280126091), (407,0x37579a207c839416e0a8050024c0c2036), (408,0x1bab07c839416e0a8050024c0c2036), (409,0xdd583e41ca0b7054024c0c2036), (410,0x1babcd103941c20b80520280130093040018407c030), (411,0x69bb3460f406f02dc1520a4050024c06c01e), (412,0x33a010007a03a81d00de05b82c01520a4050024c06c01e), (413,0x6eac1f20e505b824c0c2036), (414,0x9303381900c204901800a403200a), (415,0x3e41ca0b7054024c0c2036), (416,0x1f20e505b824c0c2036), (417,0xdd584001f20e505e02dc1500a004982040c2030), (418,0x19d008003e41ca0e005e02dc1600a8050024c03c01c), (419,0x19a20cc03a817c0bc05c02c414009f04e824c0c2021), (420,0x1bd7d3666883300b7054028012608001f00dc060020), (421,0x2fc08003f81d80d603e), (422,0xdd5e9b81fa0be05e02b01500a004f824c10007f03b019c07c03a01b80c0058028)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 359 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2df96ccb645b02d51670aea56d2af9524a2050827713789b44d926492f09764b225792b49564a924091d48a843020690147e83e91ee8f2c7683901bd8d9c6ca35c1990cb862e3031810c005e42e81690b4443c21d10007ec3f41cb0e4071033a1710b28354040003 else (if page<2 then 0x49e24c925291f488a42d1fe8fe469a0c50588154099f54f8e7c33e09efcf7a7b13d81eb0f5679f3cd1d4cea27503a71d0ce847333949c98e086fe3771bacdcc6d836a1b44d9c6b935b1accd4c6a234c99b4cc065b32a18f0c7663930317dcbc05d72e69728b845c0 else 0x6162fcd7c6bd95e2aed175aba55d12e216eeb72594aac1552aa55512a8553ca9d548aa014f4a75537a9b14b6a5a52c29494a2a4051fa8ed45ea2d511a88143ca1d50e286d424a0e505a7f13ee9f24f827bd3cc9dc4e126fd3649b04d526a534a9a34d0265928c93f)) else (if page<4 then 0x78abc51e20f0c7773ba5db4ed07663b19d7ceb774939e5ce0e5d72538f9c64e006f937c5bd0de46e636d9b44d9d6c8b61db08d5e6a7b539a66d0a672b38d9c4ce066eb3719b4cd966bb3599aacd4669b335996cc3660b2ed96ecb365932b9958c9b63fb1f187cc3d else (if page<5 then 0x91d48b645922a914489a44321f90e486e43320890247e23d91ce8e1c64a3111878c345ee2d716a8b4c5a22cd1648b1455e2ad14b89cc4ca25d12c88f4472235118862c2de16b0af851426612d07483941c2051027809c04601d00d804bfd9f1af6178cbc61e2ef16 else 0x4f627ad3d59ea4f3a7973c99e34ee67573a49c4ce1a7033759b5cdaa63f30e986cc165ef2eb9614b0255f2a5951ca6a53129293ec98e4bf25a92bc93e49b244))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4677 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4677 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4677 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4677 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4677 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 1, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4677 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 321) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4677 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4677) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg321 : ∀ k : Fin 6, 4677 ≤ seedRef (321+k.val) ∧ seedRef (321+k.val) < 4730 ∧ seedMask (321+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (321+k.val)-4677) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 321 ≤ i) (hi : i < 327) : 4677 ≤ seedRef (i) ∧ seedRef (i) < 4730 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-4677) := by
  have h := origin1Pg321 ⟨i-321,by omega⟩
  rw [show 321+(i-321)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4677 ≤ i) (hi : i < 4730) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (i-4677) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 4677+(i-4677)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt1 (i-4677) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg327 : ∀ k : Fin 6, 4730 ≤ seedRef (327+k.val) ∧ seedRef (327+k.val) < 4781 ∧ seedMask (327+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (327+k.val)-4730) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 327 ≤ i) (hi : i < 333) : 4730 ≤ seedRef (i) ∧ seedRef (i) < 4781 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-4730) := by
  have h := origin2Pg327 ⟨i-327,by omega⟩
  rw [show 327+(i-327)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4730 ≤ i) (hi : i < 4781) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (i-4730) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4730+(i-4730)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt2 (i-4730) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg333 : ∀ k : Fin 3, 4781 ≤ seedRef (333+k.val) ∧ seedRef (333+k.val) < 4824 ∧ seedMask (333+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (333+k.val)-4781) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 333 ≤ i) (hi : i < 336) : 4781 ≤ seedRef (i) ∧ seedRef (i) < 4824 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-4781) := by
  have h := origin3Pg333 ⟨i-333,by omega⟩
  rw [show 333+(i-333)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4781 ≤ i) (hi : i < 4824) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (i-4781) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 4781+(i-4781)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt3 (i-4781) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg336 : ∀ k : Fin 3, 4824 ≤ seedRef (336+k.val) ∧ seedRef (336+k.val) < 4875 ∧ seedMask (336+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (336+k.val)-4824) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 336 ≤ i) (hi : i < 339) : 4824 ≤ seedRef (i) ∧ seedRef (i) < 4875 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-4824) := by
  have h := origin4Pg336 ⟨i-336,by omega⟩
  rw [show 336+(i-336)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4824 ≤ i) (hi : i < 4875) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (i-4824) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 4824+(i-4824)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt4 (i-4824) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg339 : ∀ k : Fin 3, 4875 ≤ seedRef (339+k.val) ∧ seedRef (339+k.val) < 4926 ∧ seedMask (339+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (339+k.val)-4875) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 339 ≤ i) (hi : i < 342) : 4875 ≤ seedRef (i) ∧ seedRef (i) < 4926 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (i)-4875) := by
  have h := origin5Pg339 ⟨i-339,by omega⟩
  rw [show 339+(i-339)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4875 ≤ i) (hi : i < 4926) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) (i-4875) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 4875+(i-4875)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt5 (i-4875) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg342 : ∀ k : Fin 2, 4926 ≤ seedRef (342+k.val) ∧ seedRef (342+k.val) < 4976 ∧ seedMask (342+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (342+k.val)-4926) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 342 ≤ i) (hi : i < 344) : 4926 ≤ seedRef (i) ∧ seedRef (i) < 4976 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-4926) := by
  have h := origin6Pg342 ⟨i-342,by omega⟩
  rw [show 342+(i-342)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 4926 ≤ i) (hi : i < 4976) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (i-4926) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 4926+(i-4926)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt6 (i-4926) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg344 : ∀ k : Fin 4, 4976 ≤ seedRef (344+k.val) ∧ seedRef (344+k.val) < 5024 ∧ seedMask (344+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (344+k.val)-4976) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 344 ≤ i) (hi : i < 348) : 4976 ≤ seedRef (i) ∧ seedRef (i) < 5024 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-4976) := by
  have h := origin7Pg344 ⟨i-344,by omega⟩
  rw [show 344+(i-344)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 4976 ≤ i) (hi : i < 5024) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (i-4976) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 4976+(i-4976)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt7 (i-4976) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg348 : ∀ k : Fin 11, 5024 ≤ seedRef (348+k.val) ∧ seedRef (348+k.val) < 5081 ∧ seedMask (348+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (348+k.val)-5024) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 348 ≤ i) (hi : i < 359) : 5024 ≤ seedRef (i) ∧ seedRef (i) < 5081 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-5024) := by
  have h := origin8Pg348 ⟨i-348,by omega⟩
  rw [show 348+(i-348)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5024 ≤ i) (hi : i < 5081) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (i-5024) := by
  simpa only [show 5024+(i-5024)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt8 (i-5024) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5081, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State8) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs336 : i < 336
  · by_cases hs327 : i < 327
    · by_cases hs321 : i < 321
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
    · by_cases hs333 : i < 333
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs342 : i < 342
    · by_cases hs339 : i < 339
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs344 : i < 344
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs348 : i < 348
        · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin7Lift (seedRef i) lo hi, ← eq] at v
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
theorem osLen : os.length = 64 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 64, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<64) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<64) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9]
  by_cases h : i<5081
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5081 < 64 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5081) hj
    change Sat f (wantedMask (i-5081))
    rw [q]
    exact outGood f good _ hj
