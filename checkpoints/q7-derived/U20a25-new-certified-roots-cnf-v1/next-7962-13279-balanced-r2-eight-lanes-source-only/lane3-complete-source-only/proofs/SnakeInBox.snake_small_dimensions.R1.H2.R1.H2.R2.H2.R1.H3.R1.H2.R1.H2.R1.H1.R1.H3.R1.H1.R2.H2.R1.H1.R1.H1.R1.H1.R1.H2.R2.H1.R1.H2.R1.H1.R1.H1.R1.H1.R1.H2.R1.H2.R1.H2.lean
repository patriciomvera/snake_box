import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x8a009002800c004, 0x19a208c0260070037010007c022005, 0x4a00ce03701800a4022005, 0xa404a005, 0x148044012007, 0xf804401e007, 0x8c00e006e02000c8050022007, 0x1b807c02e007, 0x880140082029010004401c008, 0x8c010407001d00c8058028008, 0x9403a812606801b80c0052008, 0x5200d0058028012408c008, 0x930148064014009, 0x112009, 0x2500ea04981c40d004901b80c005200a, 0xd600b, 0x34d800b, 0xdd5e6881820bd030808002800c, 0xc405a00d, 0xce8047813c05e01f008002c00e, 0x19a20608284038010, 0x67402800c105082000c204101c00dc060010, 0xcbb6524120010, 0x65d8120010, 0x2080c4052011, 0x1a6c02080e8062011, 0x388104062011, 0x1a400540104062011, 0x308144092011, 0x126013, 0x4700b803c0100074034014, 0x8340e805c02c0154088014, 0x74032015, 0x15403a015, 0x7a015, 0xea015, 0x9b01d807c03801b80c804c016, 0x1b807c032017, 0x2b80dc03e017, 0x19a404e0260038018, 0x6688130018, 0x3c81840b2019, 0x35edac704981840b2019, 0x8240f403e01e00ec06401a, 0x6f5c0f403e01e00ec06401a, 0x1d807c03a01b, 0x334410005f02e01600a004d025011801c, 0xcd106701780a004d025011801c, 0x668813801c, 0x6f5f645a6c04c024c0c205801c00dc04001d, 0xa002000c204101f00e006001d, 0x30817409a01d, 0x3e81840ba01d, 0x13a01d, 0x30810404201f, 0xdeb83800f405b02080f807601f, 0xbf02000fe07d03b016c07c01f, 0xdd585f81fc079035818407c01f, 0x37560fe035818408201f, 0x30817c09e01f, 0x30817c0ae01f, 0x30817c0b601f, 0x3f81840be01f, 0x13e01f, 0x12505001c008001d80e0060020, 0xa0020008203e01e00e0060020, 0xa001f40c204101f00e0060020, 0x6bdb58f9a204e026012607d03080f0070020, 0xb0038010006102e01600a0020, 0xb0038010006102f01600a0020, 0xb0038010006102f01700a0020, 0xb0038010006102f01700b0020, 0x6eaf3a02670db06782c00f9053028012608003081700b0020, 0x4a00d006701b80c0052024, 0x66025, 0x7a025, 0x14a025, 0x3380dc052027, 0x34dc0a801d00b8058028, 0x19fe05602a0058028, 0xd3702a00d6028, 0x34dc0ba05702b0150028, 0xd376744150028, 0x69b0150028, 0x2080c405a029, 0xbc04a010007903380dc060029, 0x6dfb6462670bc05c028012807803a80f20660308104060029, 0x34dd9d102080e8062029, 0x1a6c02080e8062029, 0x388104062029, 0x34819c092029, 0x3c81a40ce029, 0x152029, 0x1a6c06082f415c02c, 0x1b406202d, 0x10407a02d, 0xd36010407a02e, 0x3f81bc0ce02f, 0x15e02f, 0x1babcd1030417a06102080f8070030, 0x33a024a0a002841320800308104070030, 0x34dc0a80388104074031, 0x1a6c0388104074031, 0x60810407a031, 0x1a4005401c4082031, 0x608204082031, 0x162031, 0x380076033, 0x104072037, 0xbf02000fe071033817807c037, 0x3c81dc0ce037, 0x3f81dc0ce037, 0x7b82dc14e037, 0x7b82fc16e037, 0x99816e037, 0x5e010007903b01d00b0038, 0x5e010007903b01d00d0038, 0xd37690417403a, 0xbf02000fe07d03b017807c03b, 0x3e81ec0b603b, 0x3f81f40f603b, 0xd7b6b1c2f810007d03a81d00c105f028013209304001f40e406a03081700b203c, 0x5f010007d03a01b00b803c, 0x5f010007d03d01d00b803c, 0x60820408203d, 0xea03d, 0x17a03d, 0x5f810007f03b01b80bc03e, 0x5f810007f03d01d80bc03e, 0x494040, 0x4081c40c2041, 0x4081e40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x37520fe07e02040c2041, 0x6082c4142041, 0x6082f4142041, 0x6082fc142041, 0x6082f4162041, 0x6082fc17a041, 0x18a045, 0x33813c092047, 0xd4e69b4190048, 0x6a68190048, 0x3881840a2049, 0x6b1819804c, 0x3e81840ba04d, 0xd646a6c19c04e, 0x6b1819c04e, 0x3f81bc0ce04f, 0x4081840be051, 0x1a2051, 0x1b2204981680ac054, 0x1f40ea055, 0x1b2059, 0xdeb83a412605a, 0xd926bdc1b405a, 0xe605b, 0x99c1c2061, 0x6d4b6460ea03901a80cc064, 0xda76c840cc064, 0x1ca065, 0x1dc0d2067, 0x1d2069, 0x36f9b4d07803a80e006a, 0x1b5107803a80e006a, 0xdbe6d3c1d406a, 0xe606b, 0x69bb3a206b, 0x34d806b, 0x1da06d, 0x1de06f, 0xdbe6c841e0070, 0xdbf6c8c1e0070, 0x1b7d07c03c80f0072, 0xdd56df41e4072, 0x6dfc1e4072, 0x6ea3642072, 0xea073, 0xee073, 0xf6073, 0xd926b1c126073, 0x6c88126073, 0x6d40126073, 0x1ee077, 0x19d107c03a8126078, 0xdd56c841f0078, 0x9281f607b, 0x1ba907f03f00fc07c, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x3100c80540260112086, 0x6520114086, 0x34c0e605702a014e086, 0x126087, 0x6401600a00488238118088, 0x3300c104e826412c088, 0x6a01d00b805802a4148088, 0x688324122089, 0x68832418a089, 0x4420ea05d02b815808a, 0x4520ea05d02b815808a, 0x12608b, 0x6401a00b0050024411c08c, 0x18c06602b012008d, 0x18c06602b013808d, 0x2b414a08d, 0x8741dc0be05802bc14c08e, 0x8c41dc0be05802bc14c08e, 0x6782bc12208f, 0x2bc14e08f, 0x608284132091, 0x788304162091, 0x78834419e091, 0x12a093, 0x12e093, 0x3300d805c0280132093, 0xec06601f00e005c0280132093, 0x19806c02f4132093, 0x136093, 0x10007a02f81780b80580290140093, 0x2290db03d81d40b805b82b014c093, 0x11003d81cc0be05b82b8150093, 0x23107502f415c093, 0x166093, 0x4420e907282f0170093, 0x1fa07e03ec174093, 0x1aa093, 0x1ae093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0x6c8b58e093, 0x6eab58e093, 0x3640093, 0x67019a0bc0500274134094, 0x8841e80bc05c02c8148094, 0x8a01e80bc05c02c8148094, 0x8c41e80bc05c02c8148094, 0x7c8364192099, 0x8841f40be05e02ec16409a, 0x8c41f40be05e02ec16409a, 0x49609a, 0x30417a09d, 0xe004001820be05e02e01600a0, 0x1c008003fc1c00c105e02e01600a0, 0x6a01d00b805802a414c0a4, 0x8a41e80ec07403941880a4, 0x3941520a5, 0x39415a0a5, 0x17a0a5, 0x3b41ca0a5, 0x5b82bc1520a7, 0x3bc15e0a7, 0x7883041620a9, 0x7c83a41ca0a9, 0x36fdb2307c83a81d20a9, 0x1b4ed9083c41d20a9, 0x7883041620ad, 0x30417a0ad, 0x7883041620af, 0x1fe08003fc1f40f907882f816e0af, 0x45210007f83f41e40f107503a01a00b0, 0x7c02000f107703a01a00b0, 0x7c02000f107703b01d00b0, 0x3041720b7, 0x7f830417e0b7, 0x7f83e41ee0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01b00b8, 0x7e02000f907b03d01d00b8, 0x9283f81fa08003f81fa0f907603041780ba, 0x30417a0bb, 0x7f83f41f60bb, 0x7f02000fd07a03b01b80bc, 0x7f02000fd07d03d01d80bc, 0x3f41820bd, 0x7f82000ff07d03d81dc0be, 0x4940c0, 0x1c406a03301900c5, 0x6e834419a0c5, 0x7c83a41ca0c9, 0x7883b41ca0cd, 0x3ec0fe07c03dc1cc0d6, 0x1ce0e5, 0x7c83c41d20e5, 0x1d60e5, 0x7e83c41da0e5, 0x3e41ea0e5, 0x3f41ea0e5, 0x6dfb64a0e5, 0x6eab6460ea, 0xdebeeaf6a60ea, 0x37ae111, 0x37ae119, 0x37ae11d, 0x37ae11f, 0x41a129, 0x432129, 0x37ae129, 0x40a137, 0x37ae137, 0x408141, 0x410141, 0x418141, 0x428141, 0x37ae141, 0x41a149, 0x408161, 0x418161, 0x42a161, 0x37ae161, 0x37ae171, 0x41a179, 0x430179, 0x37ae179, 0x41217d, 0x37ae17d, 0x40a17f, 0x41017f, 0x37ae17f, 0x462189, 0x44218d, 0x46218d, 0x462191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x462199, 0x44219d, 0x43a19f, 0x43a1a7, 0x4381a9, 0x4401a9, 0x44a1a9, 0x43a1b7, 0x4621b7, 0x4381c1, 0x4481c1, 0x4501c1, 0x4581c1, 0x4521c5, 0x44a1d9, 0x4381f1, 0x4401f1, 0x4481f1, 0x4521f1, 0x4601f1, 0x43a1f7, 0x4381f9, 0x4401f9, 0x4501f9, 0x4601f9, 0x43a1fb, 0x4421fd, 0x4601fd, 0x43a1ff, 0x3345977, 0x33a19a3, 0x33759a5, 0x34dd9bb, 0x34d99d1, 0x34819ff, 0x34d9a41, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3699b21, 0x364bb23, 0x36fdb53, 0x37adbab, 0x1bab12507e01f20f407402dc0fc03c01c00dc060020, 0x7282dc12603f, 0xce803941700a90500264126091, 0x2000ce04101f00f00700300148090040008, 0x4001f20e506c02dc152093, 0x36440f8072824c0c2030014809003e019, 0x1b2307c03c81d4078, 0xd9269b82380a804e024c0fa06101e00a003e019, 0x1ca0b7049818406c01f, 0x37560f907b82dc10007d03080f807601f, 0x6eaf53410007c83941780b7050024c0c201f, 0x2000f907b03a01ca0b70540294140093, 0x6f5f4d80b7040010407c03701800a4040008, 0x1a9a08003e41d00e505c024c052009, 0x364410007c83941780b704981c80c201f, 0x10007c83d81e80f107603a01cc0be05b82c0150093, 0x2000f907282f016e093039018405201f, 0x8003e41d00e505e02dc140093039018406001f, 0x6dfb64610007c83a01ca0be05e02dc160093040818406001f, 0x2801180728294142093040018406e03001600a003e014]
def ts : List Step := [⟨0x4001f20e807282f016e093039018406001f,53,0x61009c01fc01f009f01f0030001d0070021a02e0088016202a203b80c5805f00440100020818a010e02240c480d801c4042c08c00a102e205cc0740179006c01b004080f401ba02780390180024405d805800e9025004d00a10177024a06180900188⟩, ⟨0x8003e41d00e505e02dc14a0a004981c80c201f,41,0x10a015a02ac036815e00fe00f80ab80c001ec027c0868071017001400c180fa01fa042c050817102e603a00bc818002ec02c0074814202ee04940c30120031001a8034818c0230020407a00dd⟩, ⟨0x4001f20e807282f016e0a004981c80c201f,16,0x22001c40b100de01dc063406c00e20216046007a00dd03000488035018c⟩, ⟨0xdbf6c8c2000f907b03a01ca0bc05b829414209303080c405001f,49,0xbe022a05fc05d802800580354016803500d6005800a0065003405980568162030e044006100cc0188042c08f0179013c01c80c00122024804a40bb812500d4019c0448118010203d006e80fd02d205a802900fa02e205cc0740120⟩, ⟨0x4001f20e807282f016e0a504981c80c201f,65,0x1b00ea005c03b00d3017c0344088805102cc0594079815c02b6057c0850093015a02ec04a80ab00da020003f803e018001c008680b8031e05a40b5009f02e00148028005301f403ec07e80e2014205c40b980e802f206000bb00b001d205080bb8125030c04800c4006a00d20630044818e0230020407a00dd⟩, ⟨0x2000f907403941780b704981c80c201f,46,0x848097015a02ac022806d00fe00f804f80c00074043405c009a022004380b1015c01dc0640034806a03180360071010b023002840bc8036010203d006e809e00e406000910176016003a409c814202ee04940c30120⟩, ⟨0x10007c83941780b704981c80c201f,46,0x87809a021a0114060009000da020804f808e007a0588056805000a6026c071811f0204046c0c88188028404e40bb8125030c042c08c00a102e205cc074012002f200d804080f401ba02780390180024405d805800e9⟩, ⟨0x1ba9dbe04001f20f407503a017a0b704982040d4061,22,0x72010702d00594070816102c8044008680a4010c02080ba00ec02160458089008b0102046007a00dd⟩, ⟨0x1a6c08003e41d00e505b824c0e406101800a403e008,41,0x240144001c0050000025604b8001804a026404c00bd80410326013405000a6015e018c00e80cc01d2046009000a102f200d80360180010203d006e8122016203b003f0192015200400b5016d⟩, ⟨0x375610007c83a01ca0bd05b82bc12608003080ec03e01a,32,0x1fe045c06f816802a8058c0b081640180044005d8078030200b005f0177021604800bc812200fc0458082808b0102046007a00dd00d602780390180⟩, ⟨0x1ac608003e41ec0f1074039417a0b7057824c122080033818405201f,57,0x135026e002c023009a011a00ec02d00dc0128023c06080d70190025c06280cd00660350067809101be05140a18154028c053008e016302c8061c08800c40240047801b009e00e406000910105011602200450081006005a80b6817001ea01700c281720216046007a00dd⟩, ⟨0x358c1f008003c41d00b004881fc0de067,5,0xd70128042404a80ab⟩, ⟨0xdd4eb183e010007e03c41d00b004882000fe076033818407c03c01d80c803e01a,8,0xf000ac05e8141028401fc0cb803e⟩, ⟨0xdd4ec881fc0fc04981f80ec06101f00f0076037019009803e01d,18,0x4c0026004201dc012001e006800b00978129017802fc01b006c010203d006e802d⟩, ⟨0x358c23105f02c015e0a604881fc0de067,5,0xd30128034804a80ab⟩, ⟨0x6c882000f9074039416e093039018405201f,64,0xf000ac05e8141028401fc0cd015f033000f80cc8070021a02e00cb004d0140029005300af032a00b4035805d002c016002a0059003001a40ca018501d2030806600c402e8042c09000a102f202780390180016203b003f01160116022804080a902d200c00b5016d02e005c807500f50324046007a00dd⟩, ⟨0x6c882000f9074039416e093039018406001f,60,0x1f202a80b1808c00f4044000f80990042043404c00bf007a00f001f0047006804e009f00bd026604c809881340082064c057806301d2042c0900179006c01b0040809e00e4060009100b101d801f807e0116015200c00b5016d01ea064808c00f401ba02680be0053033605c00b900ea⟩, ⟨0x2000f907b03d01d40e805e82dc152093,12,0x1fc037c070815402c60590088010b020a046007a00dd⟩, ⟨0x1babce8099c36c19e07c82f414c09304001840b0020,14,0x240034027202f80bb811601100204018016a01ea046007a00dd⟩, ⟨0x6f5c3e010007883a01c00b004001fc0ec06102f016007c020,7,0x424055809700fe01140a10139⟩, ⟨0x1ba9d6307c02000fc07883a01c00b004001fc0ec06703081780b004101f00c404001d,16,0x2e00640cb807600fe050009b0047006802f40cf816902d405b40b80172⟩, ⟨0x1ba9dbe6b183e010007e03a01c00b004981fc0ec067030816007c03c01b80c403e01d,21,0x78017a00ac0a08142005a01ac03680660158068001f00ec006c05c00b900690230020407a00dd⟩, ⟨0x364410007c83a01ca0b704981c80c201f,64,0x38023c00b804401e205e801a0031027202f005f81a101400298057819e02ba054c0a7015202a003e0038010d01700674034819c013405f0029819b006005a40b500a902da05c00b900ea01d2042c09000a102f200d8036009e00e4060009100b101d801f807e011601ea022004501920230020407a00dd⟩, ⟨0x2000f907b03a01ca0b704981c80c201f,76,0x54024401380920068011806d009701340470084819f030e02b404e006d007001bc01f009f018000e808b80ff01c8037c0af016802ca03840aa014c02c605840b2019d0220039c08580a1023c05ac0b6017102e603a00bc8036013c01c80c0012202ec049005800e9020a03d4089008b0110022809c814202ee021005f01250344048008b01920230020407a00dd⟩, ⟨0x6bd82f816008003e81d40e807002f814009c04981f40e406a030817807803a01c00c4052020,18,0x2380790068010c018017202d405c002b8058023005c40b980e80108020407a00dd⟩, ⟨0x6eaf4dd9fe06082f415008003080c4050020,17,0x7a004600d0008803000bc00480b5004f00a401f808280f5017c045809f8177⟩, ⟨0x10007c83a01ca0b704981c80c201f,65,0x15d033e054804d00f802f806940d200ad013802ec036816e0070020001f009f00ea030001d018100e0043405c01a3008402100a1013f027204d005f0177024a0688073810b014205c40b980e8024005e401b006c013c01c80c00176024802c0074807e01f8045807a81120116022004501920230020407a00dd⟩, ⟨0x1f80f004982040e4061,10,0x5780be0158021004100e901d8020407a00dd⟩, ⟨0xf0075032015009304001c80d003e01e00dc060020,20,0x1c014c008008f02e002b00b900af01d604ac0bb81320268010407480ec00d8020407a00dd⟩, ⟨0x34d80fc07803a81d20e0054027012607201f00f006201f,23,0x1dc04d802c017c05dc016806b015e00c002c00a402d401a002980a902da05bc074817401d8020407a00dd⟩, ⟨0x8003e41ca0b704981c80c201f,38,0x1b80770136019405f0177015a03ac075017202e006a40d401a70202047c08d80a3034c03d408b007e032402c0074811802e205cc074012002f200d804080f401ba02780390180⟩, ⟨0x10007c83941780b704982040c201f,42,0x7d00f0030e05900868121017c05e006000a500d201f0042008501040360071010b023c00d803601800244029c05b809b02ee02740448087030405c805a8175024a02d80d501200230020407a00dd⟩, ⟨0xce805002300a104982000c203e01b80c003e00a,17,0x6000000a0000802200c8010400a801d0198046001b006c010203d006e816a⟩, ⟨0x36a3a4008003e41ec0e807282f81780b7058024c0d4031,18,0x528068030e03e807e80f002c8044006c00e20102042c08c00f401ba048008f0122⟩, ⟨0x8003e41ca0bc05b824c0c201f,37,0x80007c030008681ad035806ac04380890304020408c00f401ba05e40c000a7016602d005b81280268050804d8177024a048004e816f02da00400b80172016a05d405b01aa⟩, ⟨0x4001f20e505b824c0c201f,31,0xd003d8069006002f803180f5022c01f80d7016a02da05c009f817202ee02d40928175016c02d005901aa023004800bc806c0300020407a00dd⟩, ⟨0x1b22cd104001f00f4072838017c0bc05c02c014009303080c005201f,12,0x1b600a00ad014902fa055802600f601bc046007a00dd⟩, ⟨0x33a012808f024c0ce05e01f00dc060029010007c02200a,8,0x260014003800000040074066003f⟩, ⟨0x19a208c0284126037014807c02000a,17,0x900180080012802801aa005800a00c20198031008c006c010203d006e8169⟩, ⟨0x2000ff07e83c41d00e505e02e0152093,25,0x1190234032408a00c702ce04200ac815101f203c007780ee020003e807280d801c403a408c00f401ba04800918121⟩, ⟨0x33a012808f0440126081033818407c037014807c02200a,15,0x200028004012c00000d88002003a033001b00690230020407a00dd⟩, ⟨0x2000f8072838017c0bc05c024c10206101f00dc05201f,42,0xd800d6036400580da00c2019803100348118024602f8042016902d402e40938128025404b40bb80ba0158020800800a0014c02a40b8017201d402b805b017e024003a4041808101e8037407600a1⟩, ⟨0x8003941780b704982040c201f,34,0xd9810300a606d405300a9015805c00570172021802d807500be018005f805d0084010a020804180e901d80204085811801e803740900179013c01c80c001af⟩, ⟨0x6eaf4d810007282f016e0a8049818406001f,54,0x89811d0196037c08a80fb01fa030c077016602c0053c0a9814a0290051c063012300c400a005f003000c000300068042006401040c2013402ee031007300cc01b00364071010b0230048008f0179006c01b00c0008101e803740d781b60020014c0b5016d⟩, ⟨0x6f5c10007903380dc060029,3,0x15409e812d⟩, ⟨0x83410007903380dc060029,3,0x15409d812b⟩, ⟨0x364410007282f016e0a8049818406001f,35,0x4f00960074009201f40258041026406e4037005b0140029805d00af036e014c054817002e402d807500e901d804800508179006c01b00c0008101e803740d781b6⟩, ⟨0x19a208003fc1ec0f407883b01d00e507002f016e0b0054028012601c,22,0x7f80c30214037c0af014f02a603400ab815501bc00b807b80c401b0042c090011e0218046007a00dd⟩, ⟨0x66882000ff07e83d81e20e807283801780b7054028012601c,17,0x11301e403280700104020c06ec06600e20240047809181210218046007a00dd⟩, ⟨0x4001d00e505e02dc15009303080c005201f,73,0xd6019c03d807d80ed005e0560077014d0288052c0a400da005000a404d0073017006f001801ac02d404300540039001e015804f81b801b003880858118014205c40b980e8013c01c80bf01af024c04a0096813a027a0508019007d008206d809180be008404d00bb817900d8060001b008101e8037405800b502e405c00db8125024005d40dd00e9⟩]
def os : List (Nat × Nat) := [(396,0x4001f20e807282f016e093039018406001f), (397,0x8003e41d00e505e02dc14a0a004981c80c201f), (398,0x4001f20e807282f016e0a004981c80c201f), (399,0xdbf6c8c2000f907b03a01ca0bc05b829414209303080c405001f), (400,0x4001f20e807282f016e0a504981c80c201f), (401,0x2000f907403941780b704981c80c201f), (402,0x10007c83941780b704981c80c201f), (403,0x1ba9dbe04001f20f407503a017a0b704982040d4061), (404,0x1a6c08003e41d00e505b824c0e406101800a403e008), (405,0x375610007c83a01ca0bd05b82bc12608003080ec03e01a), (406,0x1ac608003e41ec0f1074039417a0b7057824c122080033818405201f), (407,0x358c1f008003c41d00b004881fc0de067), (408,0xdd4eb183e010007e03c41d00b004882000fe076033818407c03c01d80c803e01a), (409,0xdd4ec881fc0fc04981f80ec06101f00f0076037019009803e01d), (410,0x358c23105f02c015e0a604881fc0de067), (411,0x6c882000f9074039416e093039018405201f), (412,0x6c882000f9074039416e093039018406001f), (413,0x2000f907b03d01d40e805e82dc152093), (414,0x1babce8099c36c19e07c82f414c09304001840b0020), (415,0x6f5c3e010007883a01c00b004001fc0ec06102f016007c020), (416,0x1ba9d6307c02000fc07883a01c00b004001fc0ec06703081780b004101f00c404001d), (417,0x1ba9dbe6b183e010007e03a01c00b004981fc0ec067030816007c03c01b80c403e01d), (418,0x364410007c83a01ca0b704981c80c201f), (419,0x2000f907b03a01ca0b704981c80c201f), (420,0x6bd82f816008003e81d40e807002f814009c04981f40e406a030817807803a01c00c4052020), (421,0x6eaf4dd9fe06082f415008003080c4050020), (422,0x10007c83a01ca0b704981c80c201f), (423,0x1f80f004982040e4061), (424,0xf0075032015009304001c80d003e01e00dc060020), (425,0x34d80fc07803a81d20e0054027012607201f00f006201f), (426,0x8003e41ca0b704981c80c201f), (427,0x10007c83941780b704982040c201f), (428,0xce805002300a104982000c203e01b80c003e00a), (429,0x36a3a4008003e41ec0e807282f81780b7058024c0d4031), (430,0x8003e41ca0bc05b824c0c201f), (431,0x4001f20e505b824c0c201f), (432,0x1b22cd104001f00f4072838017c0bc05c02c014009303080c005201f), (433,0x33a012808f024c0ce05e01f00dc060029010007c02200a), (434,0x19a208c0284126037014807c02000a), (435,0x2000ff07e83c41d00e505e02e0152093), (436,0x33a012808f0440126081033818407c037014807c02200a), (437,0x2000f8072838017c0bc05c024c10206101f00dc05201f), (438,0x8003941780b704982040c201f), (439,0x6eaf4d810007282f016e0a8049818406001f), (440,0x6f5c10007903380dc060029), (441,0x83410007903380dc060029), (442,0x364410007282f016e0a8049818406001f), (443,0x19a208003fc1ec0f407883b01d00e507002f016e0b0054028012601c), (444,0x66882000ff07e83d81e20e807283801780b7054028012601c), (445,0x4001d00e505e02dc15009303080c005201f)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 396 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x265932498e4c526193009784bb25c92c892448f24412048f847523791b8856415208101880a3cb1da0e6c72037b1b50d9c6c435c1aa0cdc65c30a1818c086002f21690b445882b8139898446221e10b88083f41cb0e406ec31c1840af054829213f0748268126003 else (if page<2 then 0x3a71d24e8c74339e9cf0e727293929c88e3e70437f1b98dca6e03691b44d726b634199b4cc266032d995ccaa64132018f0c726203031800bee5dc2eb9734b845c02df96f0b745b32d916c0b5459c2c095d4ab25462a014f8a4e4ff27f13f09f64fa27713789b44d9 else 0x550aa7953aa91546a9e94eea7552e296d4b4a5952c295d4aaa52528a931480a3f51da8d945ea2d511286d426a11504a7c53b89c24d926c128c93f49e24c91f68d3468230915289944ba1d50ca81e40aa04cfde7ea3e31f04f7c7bd3dd9eb4f587ab3d51ea4f34751)) else (if page<5 then (if page<4 then 0x7053801be4ded6f43791baedd06dbb6d9b0ed5e6ab3549a90ce667233899becdc66d33659aecd666ab3519a6cd0666b32d994cc7662b30596ecb665932c595ccac64d32398e4c4c620b0e1866c1d60cb0297e0be35ecaf5d77cbaf5c42df96d2b295622ac1552aa2 else 0x895c49a23d11d88d44461f10f687a43ca1870b5859c2c61610af854428a13709a84bc222103074833c0a204f013809404601d00d805c025f86f8a7b2bcb5e3ef0c77dbbb9dd8ee9771bb69daeed0767bb31d8cebe75bba5dd24e8e73c39d9cbae57723b915c7ce25) else (if page<6 then 0x97dcb3255529a93bc96a4af2539224902473238916c8b2455228913489244321f90e486e43320a904c8163fd1fd8fdc7e63f11f28f8c7be3dd1ed8f647123371968cac65232518b8c345f22f717a8ba45a22c715b8ad45662b11578ab454228914089f44ca25b12c else 0x99eccf267733999b4cbe64d31f98c4c5e62930d))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 56, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4677 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 376) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4677 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4677) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg376 : ∀ k : Fin 4, 4677 ≤ seedRef (376+k.val) ∧ seedRef (376+k.val) < 4730 ∧ seedMask (376+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (376+k.val)-4677) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 376 ≤ i) (hi : i < 380) : 4677 ≤ seedRef (i) ∧ seedRef (i) < 4730 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-4677) := by
  have h := origin1Pg376 ⟨i-376,by omega⟩
  rw [show 376+(i-376)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4677 ≤ i) (hi : i < 4730) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (i-4677) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 4677+(i-4677)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt1 (i-4677) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg380 : ∀ k : Fin 2, 4730 ≤ seedRef (380+k.val) ∧ seedRef (380+k.val) < 4781 ∧ seedMask (380+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (380+k.val)-4730) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 380 ≤ i) (hi : i < 382) : 4730 ≤ seedRef (i) ∧ seedRef (i) < 4781 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-4730) := by
  have h := origin2Pg380 ⟨i-380,by omega⟩
  rw [show 380+(i-380)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4730 ≤ i) (hi : i < 4781) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (i-4730) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4730+(i-4730)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt2 (i-4730) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg382 : ∀ k : Fin 1, 4781 ≤ seedRef (382+k.val) ∧ seedRef (382+k.val) < 4824 ∧ seedMask (382+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (382+k.val)-4781) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 382 ≤ i) (hi : i < 383) : 4781 ≤ seedRef (i) ∧ seedRef (i) < 4824 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-4781) := by
  have h := origin3Pg382 ⟨i-382,by omega⟩
  rw [show 382+(i-382)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4781 ≤ i) (hi : i < 4824) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (i-4781) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 4781+(i-4781)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt3 (i-4781) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg383 : ∀ k : Fin 1, 4824 ≤ seedRef (383+k.val) ∧ seedRef (383+k.val) < 4875 ∧ seedMask (383+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (383+k.val)-4824) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 383 ≤ i) (hi : i < 384) : 4824 ≤ seedRef (i) ∧ seedRef (i) < 4875 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-4824) := by
  have h := origin4Pg383 ⟨i-383,by omega⟩
  rw [show 383+(i-383)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4824 ≤ i) (hi : i < 4875) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (i-4824) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 4824+(i-4824)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt4 (i-4824) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg384 : ∀ k : Fin 12, 4875 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 4926 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (384+k.val)-4875) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 384 ≤ i) (hi : i < 396) : 4875 ≤ seedRef (i) ∧ seedRef (i) < 4926 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (i)-4875) := by
  have h := origin5Pg384 ⟨i-384,by omega⟩
  rw [show 384+(i-384)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4875 ≤ i) (hi : i < 4926) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) (i-4875) := by
  simpa only [show 4875+(i-4875)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt5 (i-4875) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4926, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State5) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs382 : i < 382
  · by_cases hs376 : i < 376
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs380 : i < 380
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
  · by_cases hs383 : i < 383
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs384 : i < 384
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 50 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 50, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State6]
  by_cases h : i<4926
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4926 < 50 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4926) hj
    change Sat f (wantedMask (i-4926))
    rw [q]
    exact outGood f good _ hj
