import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x8a009002800c004, 0x6c00c004, 0x12808c010406e02900c8044014004, 0x148064012005, 0x19a208c0260070037010007c022005, 0x44009a0490180080022005, 0x4a00ce03701800a4022005, 0xa404a005, 0x4a00ce04901c00dc052005, 0xdeb821808c02600b0038010007, 0x148044012007, 0xf804401e007, 0x8c00e006e02000c8050022007, 0x8c00e006e0290100064028007, 0x1b807c02e007, 0x3380dc04e007, 0x334411804c024c0b003801b8080014008, 0x880140082029010004401c008, 0x46007002000c8058028008, 0x19a208c0260070037010007c028008, 0x19a2125046013006001c007c028008, 0x4a00d00380148098048008, 0x94019c08203801800a4048008, 0x9403a812606801b80c0052008, 0x930148064014009, 0x9302480a4014009, 0xcd106601700a004980a4014009, 0x18804401a009, 0x148064022009, 0x2c8124032009, 0x1a9a08003e41d00e505c024c052009, 0x112009, 0x2500ea04981c40d004901b80c005200a, 0x668825010007a02f81780b8058028012606701c00c005200a, 0x1e00b, 0xd3702a005000b, 0xd600b, 0x34d800b, 0x4700b803c010007402800c, 0x47807c02000f806802c00e, 0x4780bc03e010007c03400e, 0x11e00f, 0xcbb6524120010, 0x65d8120010, 0x20808403e011, 0x2080c4052011, 0x1a6c02080e8062011, 0x1a400540104062011, 0x288134092011, 0x126013, 0x4600b0038010006402c014, 0x74032015, 0x154032015, 0x4a015, 0x66015, 0x1bd702d80f807803b019008003e016, 0x9b01d807c03801b80c804c016, 0x4d80ec03b01c00dc04c016, 0x6f5c0ec05e02c015c08c016, 0x1b807c032017, 0x2f807c036017, 0x2f808403e017, 0x6688130018, 0x20808403e019, 0x6f5c0f403e01e00ec06401a, 0x1d807c03a01b, 0x2d80ec03e01b, 0xcd106701780a004d025011801c, 0x668813801c, 0x20808403e01d, 0x1bd704001f40b805b01f00f007601d, 0x10407a01d, 0x3e817409a01d, 0x3e81740b601d, 0xbf02000fe07d03b016c07c01f, 0x3f817c0ae01f, 0x3757a9a07c83d01d00b704981f807803701800a4048020, 0x6a683f012808c04001f20e807282e012606701b80c0052020, 0x14003f81c408203c01c00dc052020, 0x1bab12507e01f20f407402dc0fc03c01c00dc060020, 0x375610007c83941780b7054028012607e01e00dc060020, 0x1bd7d3666883300b7054028012608001f00dc060020, 0xa0020008203e01e00e0060020, 0x608204082021, 0x4a00d003801800a404c024, 0x36420f807803a80f006701b80c0052024, 0x364412807c039412604901c00c0052024, 0x66025, 0x14a025, 0x3380dc052027, 0x19c08e027, 0xd3702a00d6028, 0x69b0150028, 0x2080c405a029, 0x1a6c02080e8062029, 0x388104062029, 0x34819c092029, 0x3881a40ce029, 0x1a6c06082f415c02c, 0x34dc0a80388104074031, 0x1a6c0388104074031, 0x60810407a031, 0x1a4005401c4082031, 0x608204082031, 0x162031, 0xec06e033, 0x380076033, 0x4ce036, 0x104072037, 0xbf02000fe071033817807c037, 0xbf02000fe07a038819c07c037, 0x3f81dc0ce037, 0x4001fa0e807282f016e0b00548280126037, 0x5f82dc14e037, 0x7b82dc14e037, 0x7b82fc16e037, 0xbf02000fe07d03b017807c03b, 0x3e81ec0b603b, 0x3f81f40f603b, 0x1a4008003f41e20e807282f016e0b0050024c12203b, 0xd2002b815803b, 0x17603b, 0x1f408203d, 0x60820408203d, 0x17a03d, 0x2fc08003f81d80d603e, 0x7282dc12603f, 0x494040, 0x4081f40e2041, 0x4081fc0e2041, 0x4081fc0fa041, 0x6082f4162041, 0x6082fc162041, 0x6082fc17a041, 0x1a40ce047, 0x3c01c80e006a03481980c8048, 0x1f00ea064024c0f0048, 0xd4e69b4190048, 0x6a68190048, 0xd646a6c19804c, 0x6b1819804c, 0x35edac706b03500ac054, 0x1b2059, 0xdeb83a412605a, 0xd926bdc1b405a, 0xe605b, 0x1bab07e02000d605c, 0x1be05f, 0x1b2407002180d6060, 0x1b2407002180e6060, 0xd91038010c060, 0x1b24d638380126060, 0xf004001c20dc06c0340140060, 0x998494060, 0x6d4b6460ea03901a80cc064, 0xda76c840cc064, 0xda86c8c0cc064, 0x1ca065, 0x3757ac7072824c0d4066, 0xda76c841cc066, 0x1dc0d2067, 0x1d2069, 0x43a0ea074839419209303c01c80e006a, 0xd9183c81d40e903c01c80e006a, 0xd9083e01e00ea03c01c80e006a, 0x36fdb4f07803a80e006a, 0x1b5107803a80e006a, 0xdbe6d3c1d406a, 0x34d806b, 0x6c8f4d810106081e00e4070, 0xdbf6c8c1e0070, 0x6dfc1e4072, 0xd926b1c126073, 0x6c88126073, 0x1ee077, 0x1b7d07c03a8126078, 0x1b2307c03c81d4078, 0x9281f607b, 0x6eac1f807c, 0x6eac1fc07e, 0x202081, 0x6520114086, 0x126087, 0x1c80e303a01cc0d80648310126088, 0x7201d00d80680324188088, 0x8901d40c105d02c415208a, 0x4420ea05d02b815808a, 0x12608b, 0x18c06602b012008d, 0x8741dc0be05802bc14c08e, 0xce803941700a90500264126091, 0x4001e20ec07403841820be05e02e0140091, 0x6082c4152091, 0x788304162091, 0x708344192091, 0x7883841a2091, 0x12a093, 0x6601c20c905c0280132093, 0x3300f90708280132093, 0x136093, 0x8003d01e20e807283401780b70580290140093, 0x10007a02f81780b80580290140093, 0xfc84001ca0b70580294140093, 0x2000f907b03a01ca0bc05b82a0140093, 0x4420fd07282e0148093, 0x2290db03d81d40b805b82b014c093, 0x2000f907b03d01d40e805e82dc152093, 0x4001f20e506c02dc152093, 0x23107502f415c093, 0x8003fc1f80f907a03c41d00be05d02dc15e093, 0x166093, 0x11084001fa0e506e02f0170093, 0x4420e907282f0170093, 0x1fa07e03ec174093, 0x7e83c41d00e50708334182093, 0x1aa093, 0x1ae093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0x6c8b58e093, 0x3640093, 0x67019a0bc0500274134094, 0x6701b80bc0500274134094, 0x8841e80bc05c02c8148094, 0x8941e80bc05c02c8148094, 0x8a01e80bc05c02c8148094, 0x8c41e80bc05c02c8148094, 0x708364192099, 0x7c83841b2099, 0x8901f40be05e02ec16409a, 0x49609a, 0x7701f80dd06d035019809c, 0x30417a09d, 0x7e83841ba09d, 0x1fa0f907403601820be05e02e01600a0, 0xe004001820be05e02e01600a0, 0x6a01d00b805802a414c0a4, 0x3941520a5, 0x39415a0a5, 0x39418a0a5, 0x3a41ca0a5, 0x3b41ca0a5, 0x3bc15e0a7, 0x6082c415a0a9, 0x7883041620a9, 0x7c83a41ca0a9, 0x30417a0ad, 0x6082fc16e0af, 0x7f83c41de0af, 0x7c02000f107703a01a00b0, 0x3041720b7, 0x6082fc1760b7, 0x7f830417e0b7, 0x7f83e41ee0b7, 0x7e02000f907403941b00b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01b00b8, 0x7e02000f907b03d01d00b8, 0x9283f81fa08003f81fa0f907603041780ba, 0x30417a0bb, 0x7f02000fd07a03b01b80bc, 0x3f41820bd, 0x7f82000ff07d03b81bc0be, 0x7f82000ff07d03d81dc0be, 0x4940c0, 0x8083c41c20c1, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x7283341920c5, 0x7883841a20c9, 0x7c83a41ca0c9, 0x6d4b6460f907903a81d20c9, 0x1ce0e5, 0x3b41d20e5, 0x7c83c41d20e5, 0x1d60e5, 0x7e83c41da0e5, 0x3d41da0e5, 0x3e41ea0e5, 0x3f41ea0e5, 0xdebeeaf6a60ea, 0x37ae111, 0x37ae119, 0x37ae11d, 0x37ae11f, 0x37ae129, 0x37ae137, 0x37ae141, 0x37ae17f, 0x44818d, 0x438199, 0x440199, 0x450199, 0x45a199, 0x462199, 0x44819d, 0x45a19d, 0x4521a9, 0x4621b7, 0x4401c1, 0x43a1c7, 0x4521c9, 0x4421dd, 0x45a1e1, 0x4381f1, 0x4521f1, 0x4381f9, 0x4401f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x43a1fb, 0x4481fb, 0x4481fd, 0x4581fd, 0x43a1ff, 0x3345977, 0x33a19a3, 0x34d9a41, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x364bb23, 0x369db23, 0x37adbab, 0xdd583c01ca0a804981a80cc031, 0x7282dc126061, 0x1bab072838016e0a8050024c102078, 0x1bd7d4d66881fa0f907282dc1500a00498200060020, 0x66882500fd07c83c41ca0b7054028012609103380c005200a]
def ts : List Step := [⟨0x1babdbf6c8f5359a207e83e41ca0b70540280126080035019c06001f,30,0x89801e0114005c0100061014a0538015802c029a036c03f80fb00d602640a581400238045c09081490290009402e0143021c042407380c7⟩, ⟨0x6eaf3440fd072838016e0a8050024c0f001f,37,0x7701460294015805e00be00b4034014f021c041803f810901ce031c0a00148016002ac06d809a012a025004e811c0292045c0a1005c0286051404b8147012c02d80a5814c⟩, ⟨0xcd104a02000f907883941780b7054028012609103380c005200a,15,0x1cc01080cb0182045807d810900d801ac04c814b00fe039c063811a⟩, ⟨0x3757b7ed91ea6b34410007c839416e0a8050024c10006a03380f006001f,35,0x44c00f008a002e008003080a502a203a401580440058011402900db01f6042403f006c00d602640a5807f01ce031c0a0011c022e048409181490290009402e0143⟩, ⟨0x37560f907b82dc10007d01f00f007603801b80c804c01f,11,0x10001e007600e802cc01c00fe015c04880920149⟩, ⟨0x6eaf344100072838016e0a8050024c0f001f,52,0xec0100059804101a20110031008501d2032c0a9806a00f2028c052805d00bc017c0a9010900fc01b00a4011a016002ac06d805900b8050c0a2809700d6026404d00950128051c04b00b60296027408e0149022e053003d00b202a001fc07380c7⟩, ⟨0x37579a2072838016e0a8050024c0f001f,48,0x70015c01e8054009c01bc036806100cc02cc054810f02a801e805901500298016402e010900fc01b0035809900fe039c06381210244048c09200b001b6026804a8094013a04700a481170284050c0a28097028e025805b014b⟩, ⟨0xdd5edfb69e0fd07c839416e0a9050024c10206a,25,0x81014a013c07a813700e0033008300fb022e01b003580990296046807700f6016801ec0298067021201fc07380c7⟩, ⟨0x6eaf6fdb4f07c839416e0a9050024c10206a,28,0x19c038c07f013a0166013c04100b202ac019c029807b0168031006900fb0212045c036006b0132052c03f80e7018e046807700f6⟩, ⟨0xdd5edfb69e0fd07c839416e0a9050024c0d4067,35,0x1b805980b101fc0294073010201ea021005c813700e00384066010e020c02ec06200d200fe03ec084811700fc01ac04c814b01ce031c0920149023403b807b0157⟩, ⟨0xce803941700a9050024c04201f,10,0x5f002b007c00b001f807f01ce031c0a00141⟩, ⟨0x4001e80e805e02dc1600a90520280126037,11,0x3b4038812d0192038806200d201f6042407380c7⟩, ⟨0x8c0160070037010007c03a019,3,0xc8019803b⟩, ⟨0x6eaf3a010007c83941c00b7054828012601f,59,0x100020807600d400b801500be007c056c05980fe00880338074815a011c033c05a80bb0280050408f011a0286051404b80ee01ec01a0029015901f604240ab807a0164056004d009d0238045c055809501b602500a38148012c02d803f0123029201b00358099029601fc07380c7⟩, ⟨0x1babce803941c00b7050024c0f001f,44,0xec01b803200b30152043c0ae005202b201e8059015802ae05540a1809a0156051404a0095012e02c00a38148012c02d806d80fb0212027403f006c00d602640a5807f01ce031c0a0811c022e048c0920149⟩, ⟨0x1bd7d9165d81fa0f907283841780b7054028012608103c01c00cc01f,48,0x1600000088005006000a805f808700e6005c04600cb003c046006b0116014a027c01880dd016a02ec05b00fb022e027408a006b0132052c08e81210216014c033810900fe039c06380ab015a036c054002500b8050c0a280dc⟩, ⟨0x1bd7d4d04001f20e807282f0170093040819c06e029,18,0x71805802740058026801e01880348036011e024204680298067021201fc07380c7⟩, ⟨0x1a9a09403e41d20e504980dc060029,8,0x32022800b81120142045c0128143⟩, ⟨0x3757b22cbb03e41ca0e105e02dc1500a004982040f001f,25,0xb202bc0208040815f00a003ec085807b00a6058002e0143028a0370033810900fe04840a4806b0132052c07380c7⟩, ⟨0x1babd9166881f20e507082dc1500a004982040f001f,35,0x31800a012a006a04e8026004f010402c80830161003c058002e0143028a037007d806c00d602640a58140023c04840a4811a021601ec0298067021201fc07380c7⟩, ⟨0x7c83a01ca0e105c0280132093,9,0x13901fe04a407280c60216042407380c7⟩, ⟨0x6f5f647a9acd103f41f20e8072838417c0bc05c02a014009304081c006e01f,29,0x2000800a805f8118014c02700af805c004a02a00a180b5017602d808b809d00d8050008f01210216014c084807f01ce031c01f0163⟩, ⟨0x1bd7d3702a00d604101b8064022004,5,0x200b6009008f0121⟩, ⟨0x6f5f344098033810406e030014808003e011,8,0x6a0058009801c00d80478090803e⟩, ⟨0x3757b23cd103e41d00e507082f016e0a8050024c10201f,56,0x6c00e0006000f0000008c0b3009e02ca001001500bf023002a805580ac028a059001d803e02c601cc05700cb0062036c05a80bb016c03ec0a2014601b4045c03f006c028004780910149028e0204059008200a0042c03d806700a604240358099029601fc07380c7⟩, ⟨0x1babd91e6881f20e507082f016e0a8050024c10201f,21,0xab012202a8047811602ce020402800db00d602640a58149021601ec0298067021201fc07380c7⟩, ⟨0xfc84001fe0f607502f416e093,20,0x21003cc06a80cd027e04ec068012e027004d809d00fb020c03dc082008500fe042407380c7⟩, ⟨0xdd5e6881f20e507082dc1500a004982040f001f,30,0x1f015b01ca0238080816901fc02cc0410044016403a4083016802c4014c07d811700d801ac04c814b00fe04780a4811a0216042407380c7⟩, ⟨0xdd5ea6b3440f907282dc1500a00498200060020,14,0x59007a029a014803f006c00d602640a5807f01ce031c0918149⟩, ⟨0xdd5ea681f20e907282a012603e01b80c404001f,25,0x1c002001b814a0114023c08b0112006202ec0360121029202a00128065021201a402f005c028601fc07380c7⟩, ⟨0x3757a9acd103e41ca0e105e02dc1500a0049820004001f,29,0xff01940238064801000e600780b180cb02d801a00b5805c004a050c07d807e00d801ac04c814b00fe04780a4811a0216042407380c7⟩, ⟨0x37579a207c83941c20bc05c028012603d,20,0x20a03c809f00e1025804ac06f80ea0164011003d00470188034803f811a0216042407380c7⟩, ⟨0x66882300fd07c83a01ca0e105e02dc1600a8050024c04001f,22,0x2200ea02b6034c047012f01d603b001f007302c6032c07d806c00d602640a5807f0216042407380c7⟩, ⟨0x334411807e83e41ca0e105e02dc1600a8050024c04001f,18,0x8180fc01fa04f409e00c901c20454078816f0188034807d811a0216042407380c7⟩, ⟨0x37579a207c83a01ca0e105e02dc1500a0049820004001f,53,0x3a009601680468038006800d8019008e013c0240080007d0094032801d80b3019200f807f0073015c058c06580d701b2036009101240234042c0a380dc028a05b4059017000d001480b700fb021201f8091806c00d602640a5807f01ce031c08f0149⟩, ⟨0x1babcd103e41ca0e105e02dc1500a0049820004001f,38,0x200075008401a403180aa011e04580b880b202e001a002900ab0158051c06e014502da036c0a2014601b4045c03f006c00d602640a5807f023c048c0a4816e01f6042407380c7⟩, ⟨0xdd5e6881f20e507082f016e0a8050024c10001f,12,0x1a8049c0b180c6007c00fc0b9007f01f6042407380c7⟩, ⟨0x1a9a08003e41d00e505c02a0126009,3,0x17000f0143⟩, ⟨0x37af9a20cc02e014009301f00dc05202000f8064028009,13,0x2700440004001801a001a01b003f80e7018e0478090003b⟩, ⟨0x37af9a207e03e41d00e507082e01500a004e024c0fa06001f00f006201f,55,0xa800d80c2004c026002400e80116044005b808900b805d40ba0133026204c8098012a027204e009b8136027403fc00e801f011c00500ad8033007c058c06b80d9016a02ec05b0114028c036808b806c00d602640a0011e023e042c0848045008801fc07380c7⟩, ⟨0x6eaf3440f9072838416e0a8050024c0f001f,37,0x63014603700230092028a0124048816c011e05d80290045008802c8074810600f805cc0b500db01f604240a2014601b4045c03f006c00d602640a5807f01ce031c0918149⟩, ⟨0x1babce803e41ca0b7050024c0f001f,37,0xbc01bc010c07a00c0025604940ad00e101d201100ad803e011c058c067815901ec03b80bb810b0234031006900fb021201b00358099029601fc07380c7028204780a4815d⟩, ⟨0x10007e83941c20bc05c028013a093,12,0x20a03c809f00e1025804ac06f80ea018e0310069011b⟩, ⟨0x66882500f807403941c20b8052828013209303c00dc060029,30,0x9880b802500444072001a003e022000b005600aa03c002c006c00fe039c06380250136029c0540143028a037005800db015e045c06e809d⟩, ⟨0xcd104a01f00f407403941c20bc05c028013209303c00dc060029,23,0x1800440017018a006809380e002f4031006900250136029c0540143028a037005800db015e045c06e809d⟩, ⟨0x1bd7cd103f41f00e807283841780b8050024c10207801b80a404001f,25,0x120066006001d803e02f601100bc811b00d8047809080250286051406e00b0022e036c05a0067021201fc07380c7⟩, ⟨0x37ae0ea049819c06e030014807c02200a,13,0x860012005c005800a001c000000300b6006202ec0908059⟩, ⟨0x6eaf3440f807403941c20bc05b828012608103c00a404001f,41,0xc801e4046406080c3017e00ac0be80fd016602900410080016405f003380b400fe03ec084806b0132052c07380c70280052405680250136029c0540143028a037005800db015e045c06e809d⟩, ⟨0x3757a6ccd104001ca0e105e02dc1500a00498200060020,21,0xea01a602c8022012700f4011c028805201f6042403f006c00d602640a5807f01ce031c0918149⟩, ⟨0x1a4008003c41d00e507083041780b7052828012203b,6,0x7c0078017e03bc07900fb⟩, ⟨0x6eaf34410007c03a01ca0e105e02dc1500a004981e004001f,55,0xf0020003900e801d803780b301fa02fc08c80c8030002c803b80c300d200ac052005e005e0198032806802fe03ec084807e00d801fc0a0012202480524056814200b201ac04c814b01ce031c04d80a7015002bc06e809d02fc01700a1814501b802c008b80db⟩, ⟨0x375610107c03a81c209303c00dc052020,23,0x1e802700b2014802cc086010a021a0374084806c00fe039c0638123029202b40540143028a037005800db⟩, ⟨0x6f5c1d409303380f806e030014807c014008,17,0xe000000e000380570140005800b8031017601b003f80e7018e04840910059⟩, ⟨0x1babcd104001f00ea07403841740b805802b014009304081f40f006701f00dc05201f,32,0x1f203e805d01350250049c00d0183018600ac05980a402fa020804000670176037403f810901ce031c0a00149015a02a00128143028a037005800db⟩, ⟨0x1babcd103e01d00e507082dc1500a004981e004001f,67,0xa401400bd012601c80838108027e04d007d00f9016601d805880400186010403480620056029002f005d005e01980290184008802c80418085020803a407b810600f8060407d810900fc01b003f81400240048c0a480ad0284026c05380a8015e037404e818200b8050c0a280dc0160036c03580990296039c0638117⟩, ⟨0x1bd7d3603a812606802d80f806e029013008003e008,18,0x70000006e001c02b805e00ca005400b803101760424036007f01ce031c0908025⟩, ⟨0xdd5e6881f00e507082dc1500a004981e004001f,47,0x1480400066016401f005100cc01a802200938126003200680c3008f01e202840c280fb021201f8036007f024605240568142004a016402e006b0132052c07380c70136029c0540143028a037005800db015e045c06e809d⟩]
def os : List (Nat × Nat) := [(335,0x1babdbf6c8f5359a207e83e41ca0b70540280126080035019c06001f), (336,0x6eaf3440fd072838016e0a8050024c0f001f), (337,0xcd104a02000f907883941780b7054028012609103380c005200a), (338,0x3757b7ed91ea6b34410007c839416e0a8050024c10006a03380f006001f), (339,0x37560f907b82dc10007d01f00f007603801b80c804c01f), (340,0x6eaf344100072838016e0a8050024c0f001f), (341,0x37579a2072838016e0a8050024c0f001f), (342,0xdd5edfb69e0fd07c839416e0a9050024c10206a), (343,0x6eaf6fdb4f07c839416e0a9050024c10206a), (344,0xdd5edfb69e0fd07c839416e0a9050024c0d4067), (345,0xce803941700a9050024c04201f), (346,0x4001e80e805e02dc1600a90520280126037), (347,0x8c0160070037010007c03a019), (348,0x6eaf3a010007c83941c00b7054828012601f), (349,0x1babce803941c00b7050024c0f001f), (350,0x1bd7d9165d81fa0f907283841780b7054028012608103c01c00cc01f), (351,0x1bd7d4d04001f20e807282f0170093040819c06e029), (352,0x1a9a09403e41d20e504980dc060029), (353,0x3757b22cbb03e41ca0e105e02dc1500a004982040f001f), (354,0x1babd9166881f20e507082dc1500a004982040f001f), (355,0x7c83a01ca0e105c0280132093), (356,0x6f5f647a9acd103f41f20e8072838417c0bc05c02a014009304081c006e01f), (357,0x1bd7d3702a00d604101b8064022004), (358,0x6f5f344098033810406e030014808003e011), (359,0x3757b23cd103e41d00e507082f016e0a8050024c10201f), (360,0x1babd91e6881f20e507082f016e0a8050024c10201f), (361,0xfc84001fe0f607502f416e093), (362,0xdd5e6881f20e507082dc1500a004982040f001f), (363,0xdd5ea6b3440f907282dc1500a00498200060020), (364,0xdd5ea681f20e907282a012603e01b80c404001f), (365,0x3757a9acd103e41ca0e105e02dc1500a0049820004001f), (366,0x37579a207c83941c20bc05c028012603d), (367,0x66882300fd07c83a01ca0e105e02dc1600a8050024c04001f), (368,0x334411807e83e41ca0e105e02dc1600a8050024c04001f), (369,0x37579a207c83a01ca0e105e02dc1500a0049820004001f), (370,0x1babcd103e41ca0e105e02dc1500a0049820004001f), (371,0xdd5e6881f20e507082f016e0a8050024c10001f), (372,0x1a9a08003e41d00e505c02a0126009), (373,0x37af9a20cc02e014009301f00dc05202000f8064028009), (374,0x37af9a207e03e41d00e507082e01500a004e024c0fa06001f00f006201f), (375,0x6eaf3440f9072838416e0a8050024c0f001f), (376,0x1babce803e41ca0b7050024c0f001f), (377,0x10007e83941c20bc05c028013a093), (378,0x66882500f807403941c20b8052828013209303c00dc060029), (379,0xcd104a01f00f407403941c20bc05c028013209303c00dc060029), (380,0x1bd7cd103f41f00e807283841780b8050024c10207801b80a404001f), (381,0x37ae0ea049819c06e030014807c02200a), (382,0x6eaf3440f807403941c20bc05b828012608103c00a404001f), (383,0x3757a6ccd104001ca0e105e02dc1500a00498200060020), (384,0x1a4008003c41d00e507083041780b7052828012203b), (385,0x6eaf34410007c03a01ca0e105e02dc1500a004981e004001f), (386,0x375610107c03a81c209303c00dc052020), (387,0x6f5c1d409303380f806e030014807c014008), (388,0x1babcd104001f00ea07403841740b805802b014009304081f40f006701f00dc05201f), (389,0x1babcd103e01d00e507082dc1500a004981e004001f), (390,0x1bd7d3603a812606802d80f806e029013008003e008), (391,0xdd5e6881f00e507082dc1500a004981e004001f)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 335 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1f28f687503a61cf8e7471c38a1c20dd06e636d1b58d0867c3181898c406042f016f8b7856c28013d88e045422310f086841c20d10107e43e01df0ec875c3aa1d30e106d83681a20d0063c3081760b505742aa1510a484fc2740f5074827013009502d8044010003 else (if page<2 then 0x3e79e94f127803bd1de4ed67693b29d80eb875938d9c58e2a70e3841bc0ddc6eb3741ae0d626a234a1a4cd1c68a34418a0c0c5fd2f917c0bc25e02e51664b0e5752b6955caac5542a09410a0450127e93d49e64ed272936894849f24d12609104862409120878426 else 0x65d32a18e2c48610b055822bd75db2d955d8ae156f2b69592ab45592abd528a93545a9e54eaa6852a2931496a45522290d484a2950f28614269fa4fca7a53909b84d826a53469a04cf26112f49734b8259921889944ba12508e84141fa0d0ff47f63fa9facfd07e7)) else (if page<4 then 0x78b3c45e12f047813b75da2ec4754ba29ce0e6372ab8f5c78e3a719b8bdc36e016ffb771ba4dc96d4b679b32d92698b4bda5cd2d695b4a9a4ed246913485a40d1f68f3471a36d1a68cb461a2ed1668a344da1ad0b6833411a06d0267b33cd9decea66cb349998cc4 else (if page<5 then 0x92b49524a524c9254926491247922c91247723891248563e71ea8efc75e3931b28d8469e34d1a58d1c68a31b17e880c3d21cf0d4866c30216707482f41760b705a82cc15e0ad0557dabec5f4af707b23d8debcf5d7ae3d6deb0f477a23ce9e6af26791bc71e36f18 else 0x4af65792bb95cca76521286942c9e64f127693a49ca4cf265))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 10, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4753 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 330) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4753 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4753) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg330 : ∀ k : Fin 5, 4753 ≤ seedRef (330+k.val) ∧ seedRef (330+k.val) < 4798 ∧ seedMask (330+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (330+k.val)-4753) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 330 ≤ i) (hi : i < 335) : 4753 ≤ seedRef (i) ∧ seedRef (i) < 4798 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-4753) := by
  have h := origin1Pg330 ⟨i-330,by omega⟩
  rw [show 330+(i-330)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4753 ≤ i) (hi : i < 4798) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (i-4753) := by
  simpa only [show 4753+(i-4753)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt1 (i-4753) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4798, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State1) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs330 : i < 330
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
theorem osLen : os.length = 57 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 57, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<57) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<57) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State2]
  by_cases h : i<4798
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4798 < 57 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4798) hj
    change Sat f (wantedMask (i-4798))
    rw [q]
    exact outGood f good _ hj
