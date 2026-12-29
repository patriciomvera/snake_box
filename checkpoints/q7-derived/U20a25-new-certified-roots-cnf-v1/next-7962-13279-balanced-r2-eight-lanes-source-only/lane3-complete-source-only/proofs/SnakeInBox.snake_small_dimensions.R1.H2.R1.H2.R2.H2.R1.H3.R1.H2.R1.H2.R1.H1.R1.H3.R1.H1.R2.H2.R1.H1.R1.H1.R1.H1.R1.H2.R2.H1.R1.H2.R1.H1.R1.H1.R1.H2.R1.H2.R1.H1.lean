import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x8a009002800c004, 0x49802800c004, 0x19a209404601820a102080dc05202000c802800e004, 0x2300580208064022005, 0x23805c0208074022005, 0x1bd713380e00600290100064028005, 0xa404a005, 0x8c00e006e02000c8050022007, 0x334411804c024c0b003801b8080014008, 0x4600b00380100064028008, 0xcd1046013005801c0080028008, 0x4a00d00380148098048008, 0x94019c08203801800a4048008, 0x9403a812606801b80c0052008, 0x930148064014009, 0x148064022009, 0x112009, 0x3344118064824c12208902c00dc04000a, 0x220050018008002200b, 0xd3702a005000b, 0x69bb3a200b, 0x34d800b, 0x33740c10508078038010, 0x19d0060828403c010, 0xcbb6524120010, 0x65d8120010, 0x65d8280128040010406e03001780a4040011, 0x308104042011, 0x2080c4052011, 0x2080c405a011, 0x2080c405e011, 0x126013, 0x1bd702d80f807803b019008003a014, 0x74032015, 0x4a015, 0x19a404e0260038018, 0xcd265dc130018, 0x6688130018, 0x308104042019, 0x35edac704981840b2019, 0x3375977060828403c01c, 0x19d0060828403c01c, 0xcd106701780a004d025011801c, 0x668813801c, 0x30810404201d, 0xa002000c204101f00e006001d, 0x10407a01d, 0x3e81840ba01d, 0xce806642000e507002f81780b7054028012601e, 0x19d00cf03781820b7050026812c01e, 0xcdd668c13c01e, 0x674013c01e, 0xa004a00e2067030810407c03801800a404c020, 0x12505001c008001d80e0060020, 0xa0020008203e01e00e0060020, 0xa001f40c204101f00e0060020, 0xb0038010006102e01600a0020, 0xb0038010006102f01700b0020, 0x608104062021, 0x334809c0480184082021, 0x30817c0a2021, 0x142021, 0x4a00d006701b80c0052024, 0x7a025, 0x14a025, 0x6f5c0ec06e034019c08c026, 0x3380dc052027, 0x34dc0a801d00b8058028, 0x34dc0ba05702b0150028, 0xd376744150028, 0x69b0150028, 0x2080c405a029, 0x34dd9d102080e8062029, 0x1a6c02080e8062029, 0x388104062029, 0x34819c092029, 0x3881a40ce029, 0x1a6ece880e805c02c, 0x67f015802c, 0x1a6c06082f415c02c, 0x10407a02d, 0x1babcd1030417a06102080f8070030, 0x5c010007103701a00a0030, 0x34dc0a80388104074031, 0x60810407a031, 0x608204082031, 0x162031, 0x380076033, 0x104072037, 0xbf02000fe071033817807c037, 0x3f81dc0ce037, 0xd9184001e20ea06c030417c0bc05b82c014009603c01c80d4037, 0x7b82dc14e037, 0x7b82fc16e037, 0x99816e037, 0xd37690417403a, 0xbf02000fe07d03b017807c03b, 0x3f81f40f603b, 0x17603b, 0x5f010007d03d01d00b803c, 0x1f408203d, 0x5f810007f03b01b80bc03e, 0x5f810007f03d01d80dc03e, 0x494040, 0x37560fc04001cc0b8041, 0x4081c40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x6082c4142041, 0x6082fc142041, 0x808304142041, 0x6082f4162041, 0x6082fc17a041, 0x80830417a041, 0x80830417e041, 0x33813c092047, 0xd4e69b4190048, 0x6a68190048, 0x3881840a2049, 0xd646a6c19c04e, 0x6b1819c04e, 0x3f81840be04f, 0x4081840b2051, 0x1a2051, 0x1b2204981680ac054, 0x35edac706b03500ac054, 0x3e81840ba055, 0x1f40ea055, 0x3f81840be057, 0x4081840ba059, 0x1b2059, 0xdeb83a412605a, 0xd926bdc1b405a, 0x3f81840be05b, 0x1bab07e02000d605c, 0x6eac49410107c81e80e805c, 0x1be05f, 0x6eaf3440c105e82000d6061, 0x99c1c2061, 0xda76c840cc064, 0x1ca065, 0x1bc0d2067, 0x3f81c40de067, 0xe6067, 0x6eaf64a067, 0x1d2069, 0xd9183c81d40e903c01c80e006a, 0x36460f007501c80e006a, 0x36fdb4f07803a80e006a, 0xdbe6d3c1d406a, 0x69bb3a206b, 0x34d806b, 0x1de06f, 0xdbe6c841e0070, 0xdbf6c8c1e0070, 0xdd56df41e4072, 0x6dfc1e4072, 0xd926b1c126073, 0x6c88126073, 0x1ee077, 0x1f2079, 0x9281f607b, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x202081, 0x6520114086, 0x126087, 0x10e02c01580a004e024411c088, 0x3300b80500264126088, 0x58824411a089, 0x648264122089, 0x49421d05f02e814009f04e025811c08a, 0x24a08003e41d00d806082f817a0a004f825811c08a, 0x4420ea05d02b815808a, 0x43a0ea06082f415c08a, 0x12608b, 0x18c06602b012008d, 0x67817c0a004f826812c08e, 0x8a41dc0be05802bc14c08e, 0x57827c12208f, 0x6f833c13e08f, 0x1b00bc05c02c414009d04d026412c090, 0x608284132091, 0x60828413e091, 0x788304162091, 0x12a093, 0x12e093, 0x136093, 0x7e41fe0f905f02e816e0af050027c138093, 0x2000ff07c83d01d00e607002f81780b7054028013e093, 0x87417c0b1054828013e093, 0x8003fc1f20f407302f81780b70540290140093, 0x10007a02f81780b80580290140093, 0x4380fd07282e0148093, 0x166093, 0x1fa07e03ec174093, 0x1aa093, 0x1ae093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0x6c8b58e093, 0x6eab58e093, 0x3640093, 0x6eab750093, 0x67019a0bc0500274134094, 0x6701b80bc0500274134094, 0x8701e80bc05c02c8148094, 0x8841e80bc05c02c8148094, 0x8941e80bc05c02c8148094, 0x6781bc0be050027c134096, 0x60828413e099, 0x7c8364192099, 0x8841f40be05e02ec16409a, 0x49609a, 0x30417a09d, 0x6082fc16e09f, 0xe004001820be05e02e01600a0, 0x6a01d00b805802a414c0a4, 0x39415a0a5, 0x3a41ca0a5, 0x3b41ca0a5, 0x1a6ece882e815c0ac, 0x30417a0ad, 0xd3667f41740ae, 0x1a6ece8830417a0ae, 0x7883041620af, 0x1fe08003fc1f40f907882f816e0af, 0x7883bc19e0af, 0x7c02000f107603a01a00b0, 0x7c02000f107703a01a00b0, 0x7c02000f107703b01d00b0, 0x3041720b7, 0x7f830417e0b7, 0x7f83e41ee0b7, 0x7e02000f907b03d01920b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01b00b8, 0x7e02000f907b03d01d00b8, 0x30417a0bb, 0x3f41820bd, 0x4940c0, 0x8083e41e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x7c83a41ca0c9, 0x7701f80e006e83681a80cc, 0x7781fc0e006f83681ac0ce, 0x7883bc1a20cf, 0x1ce0e5, 0x7c83c41d20e5, 0x1d60e5, 0x7e83c41da0e5, 0x3e41ea0e5, 0x6dfb64a0e5, 0x6eab6460ea, 0xdebeeaf6a60ea, 0x37ae111, 0x41a119, 0x37ae119, 0x37ae11d, 0x41a129, 0x37ae129, 0x418141, 0x37ae141, 0x37ae161, 0x37ae171, 0x37ae17d, 0x37ae17f, 0x43818d, 0x440199, 0x44a199, 0x43819d, 0x44819d, 0x43a19f, 0x44019f, 0x45019f, 0x45a19f, 0x4381a9, 0x4381c1, 0x4481c1, 0x4501c1, 0x4381dd, 0x43a1df, 0x4381f1, 0x4521f1, 0x4381f9, 0x43a1fb, 0x4421fb, 0x43a1ff, 0x4581ff, 0x3345977, 0x33a19a3, 0x33759a5, 0x34dd9bb, 0x34d99d1, 0x34819ff, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x364bb23, 0x369db23, 0x37adbab, 0x1fe0f907a03a81d00be05e82dc13e093, 0x7282dc12603f, 0x2000ce04101f00f00700300148090040008, 0x232072035019008203801800a4048008, 0x2000f907b03a01ca0b70540294140093, 0xdd4ea682000f907883941780b7050024c0fc06701b80c0052020, 0x1a9a08003e41d00e505c024c052009, 0x2000f907b03a01ca0bc05b82a0140093, 0x10007c83d81e80f107603a01cc0be05b82c0150093, 0x1ba9dbe04001f20f407503a017a0b704982040d4061, 0x2000f907b03d01d40e805e82dc152093, 0x6f5c3e010007883a01c00b004001fc0ec06102f016007c020, 0x1ba9d6307c02000fc07883a01c00b004001fc0ec06703081780b004101f00c404001d, 0x6eaf4dd9fe06082f415008003080c4050020, 0xf0075032015009304001c80d003e01e00dc060020, 0x1b52078039415009303901a80cc031, 0x1b52078039415009303801a80cc031, 0xe505b824c0c201f, 0x3757ac7072824c0d4066, 0x5000fa06102080f8060019, 0x9303381900c204901800a403200a, 0x1f20e505b824c0c2036, 0xdd584001f20e505e02dc1500a004982040c2030, 0x19d008003e41ca0e005e02dc1600a8050024c03c01c, 0x19a20cc03a817c0bc05c02c414009f04e824c0c2021, 0x1bd7d3666883300b7054028012608001f00dc060020, 0x2fc08003f81d80d603e, 0xdd5e9b81fa0be05e02b01500a004f824c10007f03b019c07c03a01b80c0058028]
def ts : List Step := [⟨0x3757ac7cd106602000fd07c83941c00bc05b82c41500a5050027c12608001d00dc06002c,44,0x1e006401280ba01540250008004c001800f80a681440298029404f80bf026c037406f004001d403ec096012e019203f409980ff00b0019c084010e0262049406d00f301b002f4098009c013a04bc06580ca⟩, ⟨0x6eaf3a010007c839416e0a8050024c0c2030,46,0x5b00f9016600c408e81140182030c0a7012d0256052c02800a3006c00dc01a814a029200ac0168148006003680288033024c032006380bc01d403cc07e80fb0266050c07f805800ce036005e808a00bc051c0850131⟩, ⟨0x668825010007a02f81780b8058028012606701c00c005200a,14,0x1280aa001c004000601110080046806100db00ce03cc06c00bd⟩, ⟨0x34db9a209403e41d40bc05c02c414009d04981a80ce03701800a404800a,26,0x5b80d60174009404a0074001c0130025800c007c02f0079812e0192016003380d8017a04c0065812d0256027004780ca⟩, ⟨0xdebe9b73440f907a03a81780b80588280126080035019c0c203e01b80c005200a,29,0xaa015600a801280180220044c013001b01a4034c01b0040007e054405d80c4014e02c40540108024a00ac016810a00b0019c06c00bd⟩, ⟨0x1babce884001f20e505f82f016e0a8050024c100061,28,0xb2021404900830272029402e80eb019403cc06c00bd026602800a3810e0262032c0478144025a04ac0948096025804b806480fd⟩, ⟨0x1bd7d36e6882000f907a03a817c0bc05c0280126080035019c0c203e01b80c005200a,7,0x5400a9005800ce036005e8108⟩, ⟨0x8003e41ca0e005f02f016e0b0054028013e093,20,0x1f202d806a00b3017e047408a00de0232030806d80c8018e02f007500f301b002f407d80ff⟩, ⟨0x1babce884001f20e507002f81780b7054029414009f049820006e030,47,0x35c08a80e001a8039005080880128019803280a50098023404f80bf007c04d806e80de008002f006200f301b002f407d813301fe04200870131008a04c0065809c011e0510096812b02520258096012e019203f40650155⟩, ⟨0x6eac2000f907282f016e0a8050024c0c2030,43,0x3e405b00d40166047408a00d101820558019015402a6052006400c7017602f006200ea01e6036005e80fb025004cc0a180ff011401780a38131002801140a2012d025604a404b014f025804b806480fd⟩, ⟨0x375610007c839416e0a8050024c0c2030,51,0x12c03a000d0158004005480ad016a00ec011802d006e051403500320146038c028806f00e003c406c80e101e4055c0a2012d0256011404b0129029e02c405e00f3024e04a0096012e019203f4099814300b0051c03380d8017a04200850131⟩, ⟨0xdd588a43fc1f808003e81f20f107282f81700b705802bc11c08003e80f8076037,13,0x9800cc02d0030805c013e029407800e501f803fc0870131⟩, ⟨0x1bab11487e02000f9074039417a0b705802bc13e0930470200076037,21,0x660130018405a00a500b8027c09900f001d403f409980ff021c04c406d00a301e403cc06c00bd⟩, ⟨0x3757a6c08003e41ca0e005b82a014009f04982440e406a01b80c405201d,50,0x1100200016020c048815a008405040ac80c5024804880080120022e045808a80a9015a02cc05a805701c4012405880bc01d404cc02c010201fa042009880550074015006c80f1014603c8027004700ce03840aa80da00ac03cc06c00bd⟩, ⟨0x10e83a817c0bd050027c126091,10,0x5a80ad016002c405e00d901e203cc06c00bd⟩, ⟨0x6eaf3a010007c839416e0a8050024c0c2029,66,0x5780e6022a03a003b803100f601e40440038007202080770120023c0570052813201240268065812d0256056c00c001c009402f005380b1015003a806480fd014003fc08581310074049407080f101120270034002f0056036409300a300aa019c079015501b400cc0a1805602b0022802f014701e6036005e80ca⟩, ⟨0x1bd7d926b1c12607f03e819c0c205c01f00ec06e031,20,0xfa01fc0420063010a0200030806000b4031806400c7021a043802a805400ce03cc06c00bd⟩, ⟨0x37579d008003e41ca0b70540280126061,60,0x7001d803a0082012403b40778132017c03b0052815e0288032c02f812d025404ac022013f008c0574080009c00d000bc01580a3011203c406c80e101e4055406d0033024c0328075012c025c032407e81330286028007f808a00bc051c085813100ac015401d015801e6019c06c00bd⟩, ⟨0x375610007c83941780b70540280126061,52,0xee01e407d013d01d2039c08f80a501be046c076009f0104030806d813900b6054c05e00ea026603fc045005e028e04c402b0055007403cc0498092011e051004b004a008a04b009700c901fa019c06c00bd02b00280065812d025604a40af80ca⟩, ⟨0x8003fc1f80f907a03c41d00be05d02dc15e093,11,0x39406281230242048007800ec01d403cc06c00bd⟩, ⟨0x1bab08003e41ca0b70540280126061,50,0x3e808400fc0214040015e00c0016805281610146038c03800f202c00248049808f025e05100658062025a0128024012b008a0258094815f00aa056006300c8018e032803380f301b002f4096012e019203f409980a001fe051c0870131⟩, ⟨0x19d010e83f81c00be05b828012601e,13,0xb601f202cc018811d0228032006380bc01e6036005e8033⟩, ⟨0x67401fc0fc07002f81780b7050024c03c01c,12,0x1f0033c068011c0224058c0158126018c02f406400bb⟩, ⟨0x6eac1fc0fc078039417c0bc05b82a0140093040018406e030,36,0xa400f0026008e00b2024c0478144019604b40958045012c04a40b20036005a04b009700c901fa04cc0a1805801140178085010c021c04c405280640146019c06c00bd⟩, ⟨0x6eac2020f9075024c0ec06102e00f8062029,27,0x1fc03e0087010a02000308060009204ac09680cb01260128087013101e8029407b00a3010c01a0053006701ea03cc06c00bd⟩, ⟨0x6eac2020f907282a012606102e00f806e031,29,0x5301260578065812d025601180b3005a01200504034008600ce04b009700c9020404c407e80a601e8029407b00a301ea03cc06c00bd⟩, ⟨0xdd583e41ca0b70540280126061,37,0x93011e032c0a1012d009404ac022809602520590017816702ca028c07a00f501ec01c403900a602c4019c07980d8017a04b009700c90266050c045005e028e040809880fd⟩, ⟨0x37af9a2133826012608103080e00600290100050022006,11,0x4803d000000140014007801f0162040c0828025⟩, ⟨0x6f5f4dd9a213382a013009303080f80700300100074022006,15,0x20400180040002004c0b4802d00ce036005e8105020c04280108025⟩, ⟨0x6f5f4dd9d013382a014209303080f806e01e,35,0x210097802701960080001812d00ae000409580430026011800f001d003805a80038021004a00b806a8029002e00cc09300c801e6016003380d8017a0228082803d⟩, ⟨0xdd583e41ca0b7054024c0c2030,57,0x1a009a00a000b0050006a00b401b006b014a03b009d00fe012402500518034006e03ec09400a001fe01600450108021400f4037006d00d803cc03380d8017a04c00658042008a02700478144025a04ac094809602d605a0098805e028e050c099812c025c032407e80ca⟩, ⟨0x37afac7049818407c03c01d80e0064029010007403200a,10,0x1380840012008000700210190041409780cb⟩, ⟨0x19a2050824c030010,10,0x5c0018004a049405380b1015003cc06c00bd⟩, ⟨0x6eac1f20e505b82a0126061,38,0xc802401720354019016e02da015c00b0048003801500b6012d0256011400a012902d600f40b4013101e6049c094012c025c032407e81330286016003380d8017a022802f0147⟩, ⟨0x6f5c2000f907282dc1500a004e824c0c2030,43,0x4dc04c806b0068052c0a5003002aa0364075013300b0019c045005e019c049806d00330252050c07980d8017a010804580950136027808080ca01fa025c066808c028e0118095812d019805bc084010a⟩, ⟨0x37ae10007c839416e0a8050024c0c2030,38,0x9d813701f802640358034005a00b001581700214042009980ff00b0019c06c00bd019c049809480420116025404d809e0202032807e8097019a02300a38046025604b4066016f⟩, ⟨0x353419808003f81f20e507002dc1620a004981c806e030014808003c01c,37,0x80154020809a80ab01dc04e005900dd01bc0100067802a01860480089010f02c8058c05d80ea011803fc02c0067012e005406d003301b200ac0930129025603cc06c00bd⟩, ⟨0x2000f907282dc1500a0049818406001c,31,0x37805f80c102e40528018015501b200ac07500fb01fe022802f0147013c040407e8046024c03680198129025604b4066016f028603cc06c00bd⟩, ⟨0x4001f20e505e02dc1500a004982040c2030,26,0x9b809900d601a40a380ce008c022c04a809b013c040406500fd012e04ac09680cc02de0334046002c02e6019c06c00bd⟩, ⟨0x6a682000f907282e014a093040019c07c03c01c00c0052020,7,0x4e009a00de0080019c06c00bd⟩, ⟨0x2000f907282f016e0a8050024c0c2030,41,0x16301a203040ba81740176031007500fb026603fc02c008a00bc051c023008b012a026c04f0101019403f404b80cd011803680198129025604b4066016f028603cc017002c02e6019c06c00bd⟩, ⟨0x6a683f012808c04001f20e807282e012606701b80c0052020,18,0x6b00750010012c041000d01dc04e007e80ff00b0019c06c00bd002a0498094812b⟩, ⟨0x7c83a41ca0a804982000e403e01e00dc060020,5,0x14001f803dc04880fd⟩, ⟨0x10007c839416e0a8050024c0c2030,48,0x240058c0bb813202f004100838109006e01a805100f202ec00b0017017302e203a809980ff00b0019c045005e028e0338023008b012a026c04f0101019403f404b80cd011803680198129025604b4066016f028603cc06c00bd⟩, ⟨0x7c839416e0a8050024c0c2030,48,0x20e00f80848040009800b4068809902c8058c07a00f501ec01c4053017901760310075013301fe0160033808a00bc051c023008b012a026c04f0101019403f404b80cd011803680198129025604b4066016f028603cc06c00bd⟩, ⟨0x1bd7d4d024c12208903b01b80ce05802780dc052020,11,0x104039804b00ea00440828015024c04a40958042⟩, ⟨0x3e41ca0b70540280126061,74,0x3c813e014805ec03c00e6013002d002e009f0104045807800ae015202cc090011e016a00ac0ae004f01b20384079013202aa03f007a00990030011c025001c0074015402b017a0178029c05880a800ce03a809980ff011401780a380ce008c022c04a809b013c040406500fd012e03340460125024c03680198129025604b4066016f028603cc06c00bd⟩, ⟨0x3e41ca0b7054024c102061,54,0x9d00fe01d80288052009900d401ac03480fb01fe033806d006e00d805ac02f0147026604b009700c901ee01d40a3002501aa00cc093008b012a026c04f0101019403f404b80cd0038005c0be012901e6050c03380d8017a011800a812b011804b4066016f⟩, ⟨0x1f20e505b82a0126061,47,0x80000104020e00180848134005a05f40070025005c007006a8029002e00f40be008b0066049804a8046002a025c094809b025602780968101019805bc00f80b10194033407980fd011804cc0a18058028e019c06c00bd⟩, ⟨0x2000f405f02f01700a9052028013e093,5,0xc001a2030805d80c4⟩, ⟨0x33a010007c83d01d40e807002dc1520a4050024c06e01e,15,0x46006e016300b804c809e006f02fe0368019806701d403cc06c00bd⟩]
def os : List (Nat × Nat) := [(334,0x3757ac7cd106602000fd07c83941c00bc05b82c41500a5050027c12608001d00dc06002c), (335,0x6eaf3a010007c839416e0a8050024c0c2030), (336,0x668825010007a02f81780b8058028012606701c00c005200a), (337,0x34db9a209403e41d40bc05c02c414009d04981a80ce03701800a404800a), (338,0xdebe9b73440f907a03a81780b80588280126080035019c0c203e01b80c005200a), (339,0x1babce884001f20e505f82f016e0a8050024c100061), (340,0x1bd7d36e6882000f907a03a817c0bc05c0280126080035019c0c203e01b80c005200a), (341,0x8003e41ca0e005f02f016e0b0054028013e093), (342,0x1babce884001f20e507002f81780b7054029414009f049820006e030), (343,0x6eac2000f907282f016e0a8050024c0c2030), (344,0x375610007c839416e0a8050024c0c2030), (345,0xdd588a43fc1f808003e81f20f107282f81700b705802bc11c08003e80f8076037), (346,0x1bab11487e02000f9074039417a0b705802bc13e0930470200076037), (347,0x3757a6c08003e41ca0e005b82a014009f04982440e406a01b80c405201d), (348,0x10e83a817c0bd050027c126091), (349,0x6eaf3a010007c839416e0a8050024c0c2029), (350,0x1bd7d926b1c12607f03e819c0c205c01f00ec06e031), (351,0x37579d008003e41ca0b70540280126061), (352,0x375610007c83941780b70540280126061), (353,0x8003fc1f80f907a03c41d00be05d02dc15e093), (354,0x1bab08003e41ca0b70540280126061), (355,0x19d010e83f81c00be05b828012601e), (356,0x67401fc0fc07002f81780b7050024c03c01c), (357,0x6eac1fc0fc078039417c0bc05b82a0140093040018406e030), (358,0x6eac2020f9075024c0ec06102e00f8062029), (359,0x6eac2020f907282a012606102e00f806e031), (360,0xdd583e41ca0b70540280126061), (361,0x37af9a2133826012608103080e00600290100050022006), (362,0x6f5f4dd9a213382a013009303080f80700300100074022006), (363,0x6f5f4dd9d013382a014209303080f806e01e), (364,0xdd583e41ca0b7054024c0c2030), (365,0x37afac7049818407c03c01d80e0064029010007403200a), (366,0x19a2050824c030010), (367,0x6eac1f20e505b82a0126061), (368,0x6f5c2000f907282dc1500a004e824c0c2030), (369,0x37ae10007c839416e0a8050024c0c2030), (370,0x353419808003f81f20e507002dc1620a004981c806e030014808003c01c), (371,0x2000f907282dc1500a0049818406001c), (372,0x4001f20e505e02dc1500a004982040c2030), (373,0x6a682000f907282e014a093040019c07c03c01c00c0052020), (374,0x2000f907282f016e0a8050024c0c2030), (375,0x6a683f012808c04001f20e807282e012606701b80c0052020), (376,0x7c83a41ca0a804982000e403e01e00dc060020), (377,0x10007c839416e0a8050024c0c2030), (378,0x7c839416e0a8050024c0c2030), (379,0x1bd7d4d024c12208903b01b80ce05802780dc052020), (380,0x3e41ca0b70540280126061), (381,0x3e41ca0b7054024c102061), (382,0x1f20e505b82a0126061), (383,0x2000f405f02f01700a9052028013e093), (384,0x33a010007c83d01d40e807002dc1520a4050024c06e01e)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 334 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2a0149ca4a51828914209fc4fa26f13689b24cd25692ac9524a8247921090247f23a91bc8b24582030f747963c91da0d906b833a1970bec5f02f21740b945a42d115d0ad843c21d109083c4001fa0eb872c3761af0d7068c3301760a903a415608f044803400a003 else (if page<2 then 0x47da3d51b08d346822f114a89944ba07902a8133f79f20f8e7c63e09efcf7c7bb3d61eacf527a83cd1d4ce9c74239e9ccce5272238f9b98dca6e03699b48d726b634199b4cc265b32a992cc806062fb97d8bc05d62e69708b805bf2d996c8b605aa2ba9564aa2546 else 0x65db2e196ecae65632398f4c7262c312d87ac3661630297c6bdd5ebaf1d78cba95d12ddd6deb295582a95544aa154f2a7551aa8053aa96d4b4a52528a90147ea3b517a8b5436a12507282d4129fc4fba7cd3de9dc4e126c132c96a4aa254128893f49e24c924890f)) else (if page<4 then 0x808c03a01b00b804be4df1af787b2bc61e2ef147863bb9db4ed0767bb31d92ec675f3addd2ee92748ba05cf0e7673839bdcbae4a6f937c5bd0dd06db3689b0ed5e6a93521a72d0a671b3899c2ce066fb3759b8cda66cb35d9accd566a334d9a0ccb661b305980cbc else (if page<5 then 0x9abcd4a6a334f9a2ccda66332698dcc6255327792bc93648923a91cc8b645922a914489244321f90e486e43320e90547fe3fd1f88f7c7b239d1c88cac65232517a8b645ae2d31688b2458a2b115789fc4ca25711187c42d616309b84bc2060e9070833c0a204f013 else 0x2831417a0b5056829413a0950428033f79fa4f5e79935a))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 50, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4677 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 306) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4677 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4677) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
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
theorem origin1Pg306 : ∀ k : Fin 3, 4677 ≤ seedRef (306+k.val) ∧ seedRef (306+k.val) < 4730 ∧ seedMask (306+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (306+k.val)-4677) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 306 ≤ i) (hi : i < 309) : 4677 ≤ seedRef (i) ∧ seedRef (i) < 4730 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-4677) := by
  have h := origin1Pg306 ⟨i-306,by omega⟩
  rw [show 306+(i-306)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4677 ≤ i) (hi : i < 4730) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (i-4677) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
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
theorem origin2Pg309 : ∀ k : Fin 1, 4730 ≤ seedRef (309+k.val) ∧ seedRef (309+k.val) < 4781 ∧ seedMask (309+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (309+k.val)-4730) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 309 ≤ i) (hi : i < 310) : 4730 ≤ seedRef (i) ∧ seedRef (i) < 4781 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-4730) := by
  have h := origin2Pg309 ⟨i-309,by omega⟩
  rw [show 309+(i-309)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4730 ≤ i) (hi : i < 4781) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (i-4730) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4730+(i-4730)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt2 (i-4730) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg310 : ∀ k : Fin 5, 4875 ≤ seedRef (310+k.val) ∧ seedRef (310+k.val) < 4926 ∧ seedMask (310+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (310+k.val)-4875) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 310 ≤ i) (hi : i < 315) : 4875 ≤ seedRef (i) ∧ seedRef (i) < 4926 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (i)-4875) := by
  have h := origin5Pg310 ⟨i-310,by omega⟩
  rw [show 310+(i-310)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4875 ≤ i) (hi : i < 4926) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) (i-4875) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 4875+(i-4875)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt5 (i-4875) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg315 : ∀ k : Fin 6, 4926 ≤ seedRef (315+k.val) ∧ seedRef (315+k.val) < 4976 ∧ seedMask (315+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (315+k.val)-4926) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 315 ≤ i) (hi : i < 321) : 4926 ≤ seedRef (i) ∧ seedRef (i) < 4976 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-4926) := by
  have h := origin6Pg315 ⟨i-315,by omega⟩
  rw [show 315+(i-315)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 4926 ≤ i) (hi : i < 4976) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (i-4926) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 4926+(i-4926)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt6 (i-4926) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg321 : ∀ k : Fin 2, 5024 ≤ seedRef (321+k.val) ∧ seedRef (321+k.val) < 5081 ∧ seedMask (321+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (321+k.val)-5024) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 321 ≤ i) (hi : i < 323) : 5024 ≤ seedRef (i) ∧ seedRef (i) < 5081 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-5024) := by
  have h := origin8Pg321 ⟨i-321,by omega⟩
  rw [show 321+(i-321)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5024 ≤ i) (hi : i < 5081) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (i-5024) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 5024+(i-5024)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt8 (i-5024) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg323 : ∀ k : Fin 11, 5081 ≤ seedRef (323+k.val) ∧ seedRef (323+k.val) < 5145 ∧ seedMask (323+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (323+k.val)-5081) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 323 ≤ i) (hi : i < 334) : 5081 ≤ seedRef (i) ∧ seedRef (i) < 5145 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (i)-5081) := by
  have h := origin9Pg323 ⟨i-323,by omega⟩
  rw [show 323+(i-323)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5081 ≤ i) (hi : i < 5145) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) (i-5081) := by
  simpa only [show 5081+(i-5081)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt9 (i-5081) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5145, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs310 : i < 310
  · by_cases hs306 : i < 306
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs309 : i < 309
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
  · by_cases hs321 : i < 321
    · by_cases hs315 : i < 315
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
    · by_cases hs323 : i < 323
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 51 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 51, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<51) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<51) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10]
  by_cases h : i<5145
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5145 < 51 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5145) hj
    change Sat f (wantedMask (i-5145))
    rw [q]
    exact outGood f good _ hj
