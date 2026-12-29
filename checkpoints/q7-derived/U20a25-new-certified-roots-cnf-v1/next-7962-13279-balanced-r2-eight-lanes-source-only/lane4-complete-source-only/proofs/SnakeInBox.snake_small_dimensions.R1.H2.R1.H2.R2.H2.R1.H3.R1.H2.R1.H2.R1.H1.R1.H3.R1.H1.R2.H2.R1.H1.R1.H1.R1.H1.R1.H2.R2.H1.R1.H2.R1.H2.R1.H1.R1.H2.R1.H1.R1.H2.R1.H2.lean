import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x8a009002800c004, 0x49802800c004, 0x6c00c004, 0x34012005, 0xc8044012005, 0x23004100c8058022005, 0x47007602000f8074022005, 0x6f5c0c20550208074032005, 0x1b2109403e01e40ea03901c40d403801800a4032005, 0xc8044012007, 0x8c00e006e02000c8050022007, 0x4600b00380100064028007, 0x1b807c02e007, 0x9c02e007, 0x3380dc04e007, 0x19a208c024c0b003f00f8064014008, 0x334411804c024c0b003801b8080014008, 0x4400a00300100044018008, 0x880140082029010004401c008, 0x46007002000c8058028008, 0x8c00fc07001f00d8064028008, 0x4600b00380100064028008, 0x4600c20490208064028008, 0x19a2125046013006001c007c028008, 0xcd1046013005801c0080028008, 0x1bd7070818408202000e8068032008, 0x1bd7d91038412606100f8074032008, 0x4a00700300148098048008, 0x4a00d004101800a4048008, 0x4a01d609303400c0052008, 0x930148064014009, 0xcd106601700a004980a4014009, 0x112009, 0xdeb824c0d0030014808003200a, 0x6f5f3a009804981c40d006102c012407000a, 0x1a00b, 0x3600b, 0xd3702a005000b, 0x1a6e05d02b815800b, 0x69bb3a200b, 0x34d800b, 0x23802000e806802800c, 0x4700b603c010007402800c, 0x26807402200d, 0x6f5c0dc03e01800bc04c00e, 0x17807c02200f, 0xbc04e00f, 0x33480e10608284038010, 0x19a20608284038010, 0xcbb6524120010, 0x65d8120010, 0x34dd9d102080e8062011, 0x1a6c02080e8062011, 0x8140f207202d0164032012, 0x126013, 0x11902d80f807802000f807402c014, 0x8c01e40ae03801b8080032014, 0x1bd702d80f807803b019008003a014, 0x74032015, 0x66015, 0x7a015, 0xea015, 0x4600b00380100074032016, 0x2f011804001e40ce05801c0080032016, 0x1bd702d80f807803b019008003e016, 0x9b01d807c03801b80c804c016, 0x23208003c819c0b003e01c00dc064016, 0x1b807c032017, 0x1dc0ae017, 0x19a404e0260038018, 0xcd265dc130018, 0x6688130018, 0x3a81c00d8030010403c019, 0x308104042019, 0x5000fa06102080f8060019, 0x104072019, 0x1a6c0a0024010004101f00f0074019, 0x308164092019, 0x5e010007903b019c092019, 0x3c81640aa019, 0x3c81640ae019, 0x3c81840b2019, 0x19d0060828403c01c, 0x668813801c, 0xa002000c204101f00e006001d, 0x10407a01d, 0x3e81840ba01d, 0x19d00cf03781820b7050026812c01e, 0xcdd668c13c01e, 0x674013c01e, 0x6f5f4d99a2050826412603e01b80c404001f, 0x30810404201f, 0x2080fc05e01f, 0x2080fc07601f, 0x3f810407e01f, 0x37560fe035818408201f, 0xa0020008203e01e00e0060020, 0xa001f40c204101f00e0060020, 0x60810407e021, 0x7081840ba021, 0x142021, 0xb4052025, 0x194052025, 0x7a025, 0x3380dc05e027, 0x1a40ce027, 0x14e027, 0xd3702a00d6028, 0x1a6e07582e8150028, 0x69b0150028, 0x104072029, 0x348194092029, 0x3c81a4092029, 0x6d4b6460e607201c40d2029, 0x6d4b6460e607201e40d2029, 0x1a6ece880e805c02c, 0xd3600e805c02c, 0x10407a02d, 0x15a02d, 0xd36010407a02e, 0x1babcd1030417a06102080f8070030, 0x60810407a031, 0x608204082031, 0xec06e033, 0x34d810007d03841820be05e027c126036, 0x8741f00e605b8298126036, 0x10e839817c0b705702a0126036, 0xdb03e41ce0be05c02dc126036, 0x69b036c0e705f02e0126036, 0xdb02f81700b7059029812c036, 0xdb03d81700b7059029812c036, 0xdb03d817c0b805b82c812c036, 0x4ce036, 0x104072037, 0x3c81dc0ce037, 0x6eaf6460fc07502000f20720320160082038, 0x5e00fa0790340160082038, 0x1b50d9185e00f207603a01c4082038, 0x2f008003c81cc0b0038, 0x5e010007903b01d00b0038, 0x5e010007903b01d00d0038, 0x60810407e039, 0x1e4082039, 0xd3668fc17403a, 0x10407a03b, 0x5f010007d03a01b00b803c, 0x5f010007d03d01d00b803c, 0x60810407e03d, 0x1f408203d, 0xea03d, 0x60820408203f, 0x19d00cf03f81bc0c805b828013809804981840b003f, 0x67403300d805c026412603f, 0x34d80e1060827c12603f, 0x7282dc12603f, 0x17e03f, 0x494040, 0x5e010007903a01a00b0041, 0x5f00fa07903601940b8041, 0x5f010007d03601940b8041, 0x4081c40c2041, 0x4081e40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x4081e40e2041, 0x4081fc0f2041, 0x6f5b753b2107e03e0102041, 0x6082c4142041, 0x6082f4142041, 0x808304142041, 0x6082f4162041, 0x6082fc162041, 0x1f00ea064024c0f0048, 0xd4e69b4190048, 0x6a68190048, 0xd646a6c19804c, 0x7081840b2051, 0x1a2051, 0x6c901c009303001680ac054, 0x35edac706b03500ac054, 0xcd106601700a004981e40c2059, 0x1b2059, 0xdeb83a412605a, 0xd926bdc1b405a, 0xe605b, 0x1bab07e02000d605c, 0x1ba05d, 0x1b2407002180d6060, 0x1b2407002180e6060, 0xd91038010c060, 0x1b24d638380126060, 0x998494060, 0x70830417c09f04e8264126061, 0x7083641a2061, 0x7083741a2061, 0x7083741b2061, 0x70837c1b2061, 0x8083841b2061, 0x6d4b6460ea03901a80cc064, 0xda76c840cc064, 0xda76c841c8064, 0x1b40d2065, 0x3e81c40da065, 0x1f40ea065, 0x1ca065, 0x36a5b2303c81d40d4066, 0x3757ac7072824c0d4066, 0x6c8c1f00f207303900f0066, 0x1bc0d2067, 0xe6067, 0x1ce067, 0x1b50d9181e40e2069, 0x1d2069, 0xd9183c81d40e903c01c80e006a, 0xd9083e01e00ea03c01c80e006a, 0x36460f007501c80e006a, 0xd9183c81d40e905481e00e406a, 0xdbe6d3c1d406a, 0xdbf6d441d406a, 0x1baacbb02180e406b, 0x69bb3a206b, 0x34d806b, 0x36fdb2307503a4152070, 0xdbe6c841e0070, 0xdbf6c8c1e0070, 0x1b7d07c03c80f0072, 0xdd56df41e4072, 0x6dfc1e4072, 0xd926b1c126073, 0x6c88126073, 0x1ea075, 0x1ee077, 0x19d107c03a8126078, 0x1b7d07c03a8126078, 0x1b2307c03c81d4078, 0xdd56c841f0078, 0x1f2079, 0x9281f607b, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x202081, 0x6520114086, 0x21c07083041500a004c824c120086, 0x34c0e605702a014e086, 0xd9165d81d6086, 0x126087, 0x3e01ca0e006482f01700b00548260126088, 0x1d00e506c03241780b805802a4126088, 0x13303f417809d04d026412c088, 0x6482a4122089, 0x43a0ea05d02b815808a, 0x4420ea05d02b815808a, 0x12608b, 0x708304142091, 0x6082c415a091, 0x6082c415e091, 0xd1f0304162091, 0x3e00f10758384182091, 0x708344192091, 0x12a093, 0x12e093, 0x6601c20c905c0280132093, 0x3300d805c0280132093, 0x3300f90708280132093, 0x136093, 0xfd07c83ac150093, 0x2000ff07e83c41d00e505e02e0152093, 0x166093, 0x1fa07e03ec174093, 0x1aa093, 0x1ae093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0x6c8b58e093, 0x6eab58e093, 0x6c93592093, 0x3640093, 0x6eab750093, 0x6701b80bc0500274134094, 0x8701e80bc05c02c8148094, 0x8841e80bc05c02c8148094, 0x60828413e099, 0x708304142099, 0x7c83841b2099, 0x7f83f41ec0ee05f02ec16409a, 0x49609a, 0x70830414209d, 0x30417a09d, 0x7e83841ba09d, 0x70830414209f, 0x6082fc16e09f, 0xe004001820be05e02e01600a0, 0x21c07202b01500a5, 0x22107202b01500a5, 0x2c415a0a5, 0x3a41ce0a7, 0x3bc1ce0a7, 0x3dc1ce0a7, 0x7483941920a9, 0x7883a41ca0a9, 0x7c83a41ca0a9, 0x7883041620ad, 0x4941fa07f03ec1b40ad, 0x1d60ad, 0x7e83c41da0ad, 0x7883041620af, 0x6082fc16e0af, 0x7f83bc1ce0af, 0x1d60af, 0x7c02000f107703a01a00b0, 0x3e010007883ac1d00b0, 0x3041720b7, 0x6082fc1760b7, 0xff04001fe0fa07c837817c0b7, 0x7f830417e0b7, 0x7c83dc1ce0b7, 0x7f83dc1ce0b7, 0x7e02000fd07c83d81d00b7, 0x7f83e41ee0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01b00b8, 0x7e02000f907b03d01d00b8, 0x30417a0bb, 0x1d60bb, 0x7f83f41f60bb, 0x3f41820bd, 0x1ea0bd, 0x7f82000ff07d03d81bc0be, 0x7f82000ff07d03d81dc0be, 0x4940c0, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x7c83841b20c9, 0x6d4b6460f907903a81d20c9, 0x7883841a20cd, 0x7c02000f107703b01d00d0, 0x4380fc07c03d41c80d4, 0x3f010007c83d81d00d8, 0x3f810007e83e81d80dc, 0x9984940e0, 0x21d07903a81cc0e4, 0x22107903a81cc0e4, 0x36a5b2307903a81cc0e4, 0xda76c841cc0e4, 0x1d60e5, 0x7c83c41d20e7, 0x1d60e7, 0x7f83c41de0e7, 0x3dc1de0e7, 0x6eab6460ea, 0xdebeeaf6a60ea, 0x1da0eb, 0x1de0eb, 0x34d80eb, 0x3f41f20f5, 0x37ae111, 0x408119, 0x37ae119, 0x37ae11d, 0x37ae129, 0x37ae137, 0x37ae141, 0x37ae179, 0x37ae17d, 0x438199, 0x44a199, 0x45a199, 0x43819d, 0x44219d, 0x44819d, 0x45019d, 0x45a19d, 0x45a19f, 0x43a1a7, 0x43a1b7, 0x4401b7, 0x44a1b7, 0x4581b7, 0x4381c1, 0x4381f1, 0x4521f1, 0x4381f9, 0x44a1f9, 0x4581f9, 0x43a1fb, 0x4421fb, 0x4581fd, 0x4481ff, 0x3345977, 0x33a19a3, 0x33759a5, 0x34dd9bb, 0x34d99d1, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x364bb23, 0x36f9b23, 0x36fdb53, 0x37adbab, 0x19a208c0260126058010005002200a, 0x7282dc126061, 0xd3602e815c0ac, 0x3344098040010407c037018007c03a008, 0x7282dc140093, 0x7282dc150093, 0xf9074039416e093, 0x1babd9184001d00e505e02e015209304081e40e406a]
def ts : List Step := [⟨0xdd5e7401d00e507002dc126030,47,0xb0068002d00d000c0029008c00ee015404a806003360218075019a022404e404d0085010802fc03200a90150066004e014b023e04240cc818802d805b406300bc017603300b0819302b606300c700be032002f407b0195⟩, ⟨0x6eaf3a00e507002dc126030,34,0x4a80600112029004300de01b0067006d00c601c602ec05e0190017a03d808900cc0134021404200bf032a027008f810900c806600cc816102b605b00b68193⟩, ⟨0x37af9d00708284126037,29,0x2900460008000800a000a010c01d005300620164023812001fc048c08e00f201fa03d80a580850138047c0848064030e06200b40169⟩, ⟨0x1bd7d36674014209904980f806e031,8,0xb2016808d814b023e04240320188⟩, ⟨0x1bd7cd103e01ca0e005e02e01600a904c024c10006703000f8078020,36,0x860100059004800f6013c02800b50098004007d002001ee02b8027008601d404480ad8085010802fc04e011f021205a00b6016d005006300c700be032002f407b0047⟩, ⟨0x7c839416e093,3,0x6680970199⟩, ⟨0x37579d007282dc126030,9,0x19e033a064c04200bf032a047c0848198⟩, ⟨0x1bd6dd4edf02000f807403941780b8054824c102079,10,0x8580df01de029805200a5022c027008f8109⟩, ⟨0x9300c8044014009,5,0x12001001b00fd⟩, ⟨0x19d007282dc126030,48,0x25a037c0d180a4032e0690029803100b2011c014019e024003f8091811c01c4063005e80e5031c03ac0b0011702280688089011601e403f407b013902b6026804200bf032a02a405401980138052c08f8109033206840c38188⟩, ⟨0x67401f00e507002e01520a1049818007c031,28,0x33e06300d000c6031c05840c980bb017802f80b00190017a03d80ad80cc010802fc03200a70150062003d00790138052c08f8109⟩, ⟨0xce8039416e093,59,0xd401b81670084005c063807b0348036401a002801c4036c0c600e5031c03ac0b001140074010c0c9805300620164023819e024003f8091811c034c01e403d01a5030e062001b0112022c03c807e80f60272052c0ad80cc0134021404200bf032a027008f810900c806600cc81a1⟩, ⟨0x1bd7d3767444940e105082000f207603380f8070030,23,0xb0016805800d203400398053005e0230048007500aa0254030009c03120628032016c02da048c090014b⟩, ⟨0xdd5ec8c2000e505e02e015209304081e40e406a,9,0xde0336029004e011f0212056c0718112⟩, ⟨0xd37674734409c04c024c12007901f00dc062020,34,0x5b80390166013c03d8038032800cc01d003100a6011c0c3810e0220043c07900fd01ec02140138190022605a00c98114031c06300c580790138052c08f8109⟩, ⟨0x34dd9d104e026012609003b019c07c037018808003e018,28,0x8200300070000000c01ec0198031008a011801b00f201fa03d80c4818a010a027008f8109004e05a40b58193022806380c6018b⟩, ⟨0x2f013604001e40ce03e01c00dc02c015,6,0x34808c008200f401d8086⟩, ⟨0x39416e093,58,0x10001301f004b00d600b5007e02b4021804e035601600d501a80352048007f0123023805b40b58168017c021806881930320033808a0113031c063007400dc0316069c0d081990150029c05480640330021404200bf032a02680c5018d031e04440ad809c0272052c08f8109⟩, ⟨0x1bab07c82f016e0a8050024c102036,28,0x2500494093817d023405e40bd008302ca050009e00ee01e002880518104020a043004e0139035a02fc0a6014b02ac021008f8109⟩, ⟨0x3e41d40b70500264126036,22,0x94808202a804f40c1015702f205c40b7811d021004140860112027206b40a6014b02ac021008f8109⟩, ⟨0x6eaf6459a207c82dc1500a004980f806c030,44,0x30205040ba00b5023000540910165007803b806a0060009400780108049008e06bc0298054035c01e0037006d005006300c700f5022603d8082009c0272061c05f816802d8064c0a6014b02ac021008f8109⟩, ⟨0x6eaf3440f907502dc1500a004980f806c030,38,0x94813f010406040bc817402e40460091005300a806b807700780094012c09e804702b206bc0b08104020a0430089009c027206b405f816c032605300a581560108047c08481b0⟩, ⟨0x37579d007c82dc1500a004980f806c030,31,0x300092005900a6011c02d805400940184051006e01dc01b00850145036206340c78115032006c004e014b031002fc0ab0084023e04240b60193⟩, ⟨0x6eaf4d80f807502f016e0a004982040e4036,35,0x3f00978133024a05f408f017902f404f80af008002b404f006c80ee01e0035807480a20146028005080f101fa043008b009c0272052c0d680bf0108047c08480dd⟩, ⟨0x9982500fd07c03a81780b8050027413209303c0194060029,17,0xac020c01bc0b8001c02e8008008c00f902440410082809c02ac047c0848066⟩, ⟨0xdd5e9b33a010007c03a816e0a004c824c10007801f00d8060029,35,0x1f009200ed00b20248031805b0196018404a00ee0368032006c80e9022c04e40d6815602d405b806e80780296014c02a00bf010801b804e011f021205b00c98188⟩, ⟨0x6eaf53426605e02e014009d04c824c10007901f00c0052020,25,0xae020c01c00b8001c02e8008008c00f90244019c077006000c2041008280bf02ac05a80b6019300dc027008f8109⟩, ⟨0x4cc0b704f8274132093,7,0x300092014b017e055808f8109⟩, ⟨0x3757a9ace803e01d40b7050026412608001f00d8060029,24,0x29a06d407701b600c2016c02c81b7027205580c600780296014c02a00bf010801b804e011f021205b00c98188⟩, ⟨0x3757b22ce802dc1500a004980f806c030,77,0x13702be02ac08180d601040200019000802fe055c0bc8012000205d40b9002e00d4003405600510160046000d8013002c0054091014d00ee019c01e00d401dc018000f00210094012402381b800a601500d9807800dc01b401400dd0318063807280f5022603d808201050218044808b009c0272052c0d68187031002fc0ab0084023e04240b3016802d405b00c981b2⟩, ⟨0x1b2307c03c81c8078,6,0x6780d102ba03840750191⟩, ⟨0xdd5ec8f3a00ea05b828013209303c80f806c030,59,0x34c06b80da026e017c095013c0156020804180d401ce038c060809d0116022808380b402fe05c00bc817502e805c808c0122029a0254077006000c2016c02c81b702080414086013902ac05b403c014b00a6015005080bf0108023804e011f021205b00c4015902c2064c08901ad⟩, ⟨0x6eaf6479d007502dc14009303c80f806c030,58,0x9900d702aa034c09800da01f6017c02c813a027804d00920083030a060c0bc817602e4039c08c009d0116038c091014d012a0228077006000a2012802480470376044007e8104020a0430089013902ac05b403c014b00a6015005080bf0108023804e011f021205b00c98188⟩, ⟨0x1babce802dc1500a004980f806c030,37,0xf400fa05e00b7801f003a01c80c900e301c806380c6002600d805900ae8145026c04c40de01ba031a063c08a8190037206c807b01120272052c08f8109035a06200b50193⟩, ⟨0x3757b22ce803e416e0a8050024c06c030,40,0x30005e40aa0083028003c005a805e001e035002c801e004201b404c8028008e06300d7818e01ea044c07b0105021804e40c3818802d0064c04d8062037a02700a6014b02ac021008f8109⟩, ⟨0x1babd9189983f019c07c83d81d40bc05c028013a09304001c80cc03c,25,0xca018c024407300d5017203b80a101540244030c05d01180208044805f816e01d805300a58156023e04240b08193⟩, ⟨0x1bd7d3667404cc0a804980fc03a019,17,0x140032016400f006d013200a005f815602d00188046809c0296047c084803a⟩, ⟨0x375626612507f83f00ff07c83d81d00be05b820007801d,17,0xed0276024802b00c401cc03b80aa0143027e04e405f816e032605300a58156⟩, ⟨0x1bd7074824c078030014808003a019,7,0x8c0150021016c03500b4803a⟩, ⟨0x6eaf3a02660ff07e033c0f907b03a016e0a004e026012603f,18,0x4b814f018802d40e08154017e026c04b0093013805300a58156023e04240298188⟩, ⟨0x3757b7ed91e7404cc1fe0fc06781f20ea05b82a014009c04c024c07e030,32,0x44013401280ad01c007080a8015c01a8070c0e00053017e0188049808d0138052c08f8109031a063c08a8190008e062009e815902c2064c08901ad⟩, ⟨0x3757b23ce809983fc1f80cf06701f20ea05b82a014009804981c807e030,18,0xdf81210388038c09c8096012602700a5811f0212034809e815902c2064c08901ad⟩, ⟨0x37579d007c83a816e0a8050024c06c030,37,0x118018605200e18154028602d805c01c5030c06000bb817302f605e40be017a00fe04f40ac81af02c204100890139035a02fc0c9809b037a05300a581560108047c08481be⟩, ⟨0x1babce803e416e0a8050024c06c030,65,0x2b00a602bc08c00110154054406100b1006204e00a9010201c001c40c900d401c60074072001f031c05f80b9016f031801f8013006c02c8058c0b1015d028a04d809881c6031a063c08a8190037c0530082011201e403f407b0139035a061c0c400bf02ac02100b3016a0326026c03101bd0138052c08f8109⟩, ⟨0x69b043a0ea05f02dc126036,9,0x8002ae05e408901390296047c08481ad⟩, ⟨0x6701fa0e105e028013a093,4,0x24404600848104⟩, ⟨0x6f5f6459d013308703fc0ff07c03d81780b7054028012603f,45,0x1460292023c0620101013003cc023801a00a607240a98119024a043807b0104021802fc04d814e02e405f4093007600e8017002e80590132055804e01ad003e05bc0368188005006300c701130272052c08f8109⟩, ⟨0x1babd91674016e0a8050024c06c030,55,0x52809a810d032c05100a381ca027c06180ac018402f605e8040806a0036007c0b781c800ca01d80a7007401e0017002e805e00b201b404c80280318063807a811301ec04140860112027206b40c3818802ac02100b50193013602340de809c0296047c08481c7⟩, ⟨0x36c0e705f02dc126036,9,0x12b0102020c082810c0272052c08f8109⟩, ⟨0x1babd9186701d40e105e028013a09304001e40b0038,16,0x192022004f008701dc02e80e481180208027008f810902dc02280b68193⟩, ⟨0x37579d013308844381fe0cf06601f00ea07382f016e0a8050026412603f,33,0x153028c04640a4813e01f8049c078010001fe01780928057018a031004c00f3021c03d807e8104020a043004e0139029606b405f8156023e042404d817d⟩, ⟨0x11c010007402800b,3,0xa40118024⟩, ⟨0x1babd91e7404cc22110e07f833c19807c03a81780b7054028012603f,54,0x598044016e022c01500cd0006001c0358001003e073c0c7000b0030063001d003e0380011c0e70053039a0438088010f02ac05a00b4816d00c40258049808d013806340c78115032003480ac8161032605cc05a01ba035a04480c400bf0272052c08f8109⟩, ⟨0x6eaf6479d007c03a816e0a8050024c07e036,39,0x32404f80560110014c04380ee0242051c0e8008a016806180b8817702f605e40be017a039805640b08139031002fc042016d02dc064c04d8096011a02700a5811f021206e80d68112⟩, ⟨0xdd5e74016e0a8050024c06c030,36,0x32401c8071801d01c8007c0c7016f031801f8013006c02c805740a28136026207440c6818f022a06e80c801cb038e026c0de816a0326044809c814b023e04240d68188⟩]
def os : List (Nat × Nat) := [(412,0xdd5e7401d00e507002dc126030), (413,0x6eaf3a00e507002dc126030), (414,0x37af9d00708284126037), (415,0x1bd7d36674014209904980f806e031), (416,0x1bd7cd103e01ca0e005e02e01600a904c024c10006703000f8078020), (417,0x7c839416e093), (418,0x37579d007282dc126030), (419,0x1bd6dd4edf02000f807403941780b8054824c102079), (420,0x9300c8044014009), (421,0x19d007282dc126030), (422,0x67401f00e507002e01520a1049818007c031), (423,0xce8039416e093), (424,0x1bd7d3767444940e105082000f207603380f8070030), (425,0xdd5ec8c2000e505e02e015209304081e40e406a), (426,0xd37674734409c04c024c12007901f00dc062020), (427,0x34dd9d104e026012609003b019c07c037018808003e018), (428,0x2f013604001e40ce03e01c00dc02c015), (429,0x39416e093), (430,0x1bab07c82f016e0a8050024c102036), (431,0x3e41d40b70500264126036), (432,0x6eaf6459a207c82dc1500a004980f806c030), (433,0x6eaf3440f907502dc1500a004980f806c030), (434,0x37579d007c82dc1500a004980f806c030), (435,0x6eaf4d80f807502f016e0a004982040e4036), (436,0x9982500fd07c03a81780b8050027413209303c0194060029), (437,0xdd5e9b33a010007c03a816e0a004c824c10007801f00d8060029), (438,0x6eaf53426605e02e014009d04c824c10007901f00c0052020), (439,0x4cc0b704f8274132093), (440,0x3757a9ace803e01d40b7050026412608001f00d8060029), (441,0x3757b22ce802dc1500a004980f806c030), (442,0x1b2307c03c81c8078), (443,0xdd5ec8f3a00ea05b828013209303c80f806c030), (444,0x6eaf6479d007502dc14009303c80f806c030), (445,0x1babce802dc1500a004980f806c030), (446,0x3757b22ce803e416e0a8050024c06c030), (447,0x1babd9189983f019c07c83d81d40bc05c028013a09304001c80cc03c), (448,0x1bd7d3667404cc0a804980fc03a019), (449,0x375626612507f83f00ff07c83d81d00be05b820007801d), (450,0x1bd7074824c078030014808003a019), (451,0x6eaf3a02660ff07e033c0f907b03a016e0a004e026012603f), (452,0x3757b7ed91e7404cc1fe0fc06781f20ea05b82a014009c04c024c07e030), (453,0x3757b23ce809983fc1f80cf06701f20ea05b82a014009804981c807e030), (454,0x37579d007c83a816e0a8050024c06c030), (455,0x1babce803e416e0a8050024c06c030), (456,0x69b043a0ea05f02dc126036), (457,0x6701fa0e105e028013a093), (458,0x6f5f6459d013308703fc0ff07c03d81780b7054028012603f), (459,0x1babd91674016e0a8050024c06c030), (460,0x36c0e705f02dc126036), (461,0x1babd9186701d40e105e028013a09304001e40b0038), (462,0x37579d013308844381fe0cf06601f00ea07382f016e0a8050026412603f), (463,0x11c010007402800b), (464,0x1babd91e7404cc22110e07f833c19807c03a81780b7054028012603f), (465,0x6eaf6479d007c03a816e0a8050024c07e036), (466,0xdd5e74016e0a8050024c06c030)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 412 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x1be8dec6f23761ba0dac6943461a18cf864e3101878b7c5bc2c51620a9052428712e08dc46822a114889c43c21d10c885c40c2020eb874c38c1ba0d906a034e1a30d106743301920c786102fa1760ba05a82be15d0ab054427c0d406182340fc05702b002000a003 else (if page<2 then 0x3691b44da06cd3589a50d1c6723289920c6e611308182cc125ff2fe17e8bc05da2e51680b3458d2b795a4ace5532a794f0a1050426f93789b24cd26593209884c2260129493449524311ac82c410206102480a3fe1fd0fd87da3e21ed0f607863bb1cf8e48714384 else 0x4e426c13529a34d0265130897a4b9a5c12cc95c48624152088f144ba12508e8413fb1fd4fe67f13f79fb4fd47e63f01f7cfbc7dd3ec9f60fac7cf3d41e94f447a03c79e38efa7793bc1dd0ee67583aa9cf8e7a73939a1ccce487223909c1cdd66e836d9b60dae6d4)) else (if page<5 then (if page<4 then 0x663b2f5842c1560a2fad776bb55d9ad9560cb00578abb15c2ade56eab69592abc55b2ad1564ab1557aab1528a93545aa2950aa7953c29dd4d0a6652d29554a8a4e523a915488a4251ea8c9460a2750da86142ca13509283140ca004fca7a53c49e14f027753b89d3 else 0x7883c3de1cf097843c11e04ee176ebb41d9eec4760bad9d6aeb1751ba29d12e7e72e396dcb4e32714389dc02ded6f43771ba4dcf6d4b689b32d886c234b5a58d2b694349da4cd256923489a42d2068fb479a36d1868ab4499eccf367833bd9d8cea669333d99acc9) else (if page<6 then 0x91dc8e23bd1d68ea474e3a51c08dc46ca3631b08d7c6ba34d1a48d145de2d510187a439e19b0c085d42ce12f07d83b41d60e907383341960c906282cc14a09f04a824c10a06301b7ff3fa9f9afb57d6bd79ebaf5c7ac3d1de8cf3d79d3cbde5cf2678e3c6de30f11 else 0xa1550a685141199ecc0e5732b39484a3250f28593cc9e24ed274936c9ae4d1267932c9624a924b925492248d244))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4753 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 20, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 4753 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 404) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4753 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (i)-0) := by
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
  · by_cases hh320 : i<320
    · by_cases hh256 : i<256
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
    · by_cases hh384 : i<384
      · have h := origin0Pg320 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := origin0Pg384 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4753) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg404 : ∀ k : Fin 2, 4753 ≤ seedRef (404+k.val) ∧ seedRef (404+k.val) < 4798 ∧ seedMask (404+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (404+k.val)-4753) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 404 ≤ i) (hi : i < 406) : 4753 ≤ seedRef (i) ∧ seedRef (i) < 4798 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-4753) := by
  have h := origin1Pg404 ⟨i-404,by omega⟩
  rw [show 404+(i-404)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4753 ≤ i) (hi : i < 4798) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (i-4753) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 4753+(i-4753)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt1 (i-4753) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg406 : ∀ k : Fin 1, 4855 ≤ seedRef (406+k.val) ∧ seedRef (406+k.val) < 4908 ∧ seedMask (406+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (406+k.val)-4855) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 406 ≤ i) (hi : i < 407) : 4855 ≤ seedRef (i) ∧ seedRef (i) < 4908 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-4855) := by
  have h := origin3Pg406 ⟨i-406,by omega⟩
  rw [show 406+(i-406)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4855 ≤ i) (hi : i < 4908) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (i-4855) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 4855+(i-4855)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt3 (i-4855) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg407 : ∀ k : Fin 1, 4908 ≤ seedRef (407+k.val) ∧ seedRef (407+k.val) < 4957 ∧ seedMask (407+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (407+k.val)-4908) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 407 ≤ i) (hi : i < 408) : 4908 ≤ seedRef (i) ∧ seedRef (i) < 4957 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-4908) := by
  have h := origin4Pg407 ⟨i-407,by omega⟩
  rw [show 407+(i-407)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4908 ≤ i) (hi : i < 4957) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (i-4908) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 4908+(i-4908)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt4 (i-4908) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg408 : ∀ k : Fin 4, 5112 ≤ seedRef (408+k.val) ∧ seedRef (408+k.val) < 5163 ∧ seedMask (408+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (408+k.val)-5112) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 408 ≤ i) (hi : i < 412) : 5112 ≤ seedRef (i) ∧ seedRef (i) < 5163 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (i)-5112) := by
  have h := origin8Pg408 ⟨i-408,by omega⟩
  rw [show 408+(i-408)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5112 ≤ i) (hi : i < 5163) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh8) (i-5112) := by
  simpa only [show 5112+(i-5112)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt8 (i-5112) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5163, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State8) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs406 : i < 406
  · by_cases hs404 : i < 404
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
  · by_cases hs407 : i < 407
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs408 : i < 408
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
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
theorem osLen : os.length = 55 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh9) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 55, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<55) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<55) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State9]
  by_cases h : i<5163
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5163 < 55 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5163) hj
    change Sat f (wantedMask (i-5163))
    rw [q]
    exact outGood f good _ hj
