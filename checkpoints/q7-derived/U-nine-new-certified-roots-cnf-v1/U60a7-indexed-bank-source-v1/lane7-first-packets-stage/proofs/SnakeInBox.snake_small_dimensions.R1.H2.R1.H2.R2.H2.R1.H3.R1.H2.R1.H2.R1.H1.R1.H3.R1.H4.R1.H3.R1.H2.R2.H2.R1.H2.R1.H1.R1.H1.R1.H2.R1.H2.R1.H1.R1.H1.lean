import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x1a80a404a006, 0x11404a006, 0x2a812408a006, 0x5200ce06102480a4032007, 0x3380a404e007, 0xa0030010004101e00a4040019, 0x218042019, 0x2080e4052019, 0xa0030010c08003f810406a019, 0x2300980308154070019, 0x4901180308154070019, 0x25c0700164072019, 0x2c8154092019, 0x2c815c092019, 0x308164092019, 0x3c8164092019, 0x3081640aa019, 0x3c81640aa019, 0x3081640ae019, 0x3c81640ae019, 0x3c81840b2019, 0x8903c819c0b2019, 0x35e9ac706b03500b2019, 0x5e010007903b01d00d0019, 0x920132019, 0x21803c01c, 0x27807c01e80d005801c, 0x3e810407a01d, 0x5801c0080030817809a01d, 0x2080fc05e01f, 0x2080fc06e01f, 0x3f810407e01f, 0x17c07e01f, 0x30817c09e01f, 0x2800c0043020008203801b80d4052020, 0xa0030010007d02080d4052020, 0xa003000fe07902080e006e020, 0x50018007f02080f0070020, 0xd4e68fc2800c004000f8070020, 0xd8583a41800a90430104070020, 0x1af4d6384601f20d90648218070020, 0x25c124050018008003e8180082020, 0xb0038010006102f01700a0020, 0x1bd7d7a83c01c008003881a00b0020, 0x4a00d003801800a404c024, 0x2500a803400e0052024, 0x14a025, 0x4a015006801c00c0052026, 0x6f5c0ec06e034019c08c026, 0x3380bc052027, 0x3380dc052027, 0x19c08e027, 0x14e027, 0xd403c41ca0b805682a4110028, 0x4b2028, 0x960062029, 0x4b8128054019c06e029, 0x6f5c1300860308124070029, 0x4b80e00408104072029, 0x6f5f5900ce066028810c0680338124082029, 0xdeb89941800980430200082029, 0x13283201800980430200090029, 0x290067030815c092029, 0x34819c092029, 0x13283301800980430200098029, 0x1af515005c010007c03881900a0029, 0xb803c0100071036019c0a0029, 0x15005c010007f038819c0a0029, 0x6c2f47e0e006401a40c0029, 0x35ea2580b803c00c2029, 0x3881a40ce029, 0x5c82a4112029, 0x7482e4152029, 0x960152029, 0x35ea2580b804041f2029, 0x3e41e40f107503a019a0bc05682900e002c, 0x6b01d80bc056829011802c, 0xd0a679c3580ec05e029011802c, 0x6b01d80bc05682a811802c, 0x6b01d80bc05682a814802c, 0x72836019a0c905e02b415202c, 0xd0a679c15802c, 0xd0a679c16202c, 0x4ba02c, 0x6b81dc0be05782a814c02e, 0xd0a679c15c02e, 0x82031, 0x34801b60d903d81700b4053025806c034, 0xd20684c168034, 0x4ca034, 0x2300980430160070035, 0x1a9cd1f850018008604001fc070035, 0x3e810407a035, 0x3e81e40ea035, 0xd20684c16c036, 0x3c81dc0ce037, 0xcf4046014409804301600aa038, 0x23009804301840ae038, 0x25c03c81800b2039, 0x9640d2039, 0x172039, 0x1f40ba03d, 0x1f40da03d, 0x17a03d, 0xa844b8140040016408203e, 0x1fc0be03f, 0x17e03f, 0xcc0600218098040, 0x9702300e004c02180b0040, 0x1a3f07803000e0040, 0xe004001f20c105a82b4140040, 0xe004001fa0c105c02b4140040, 0x7002000c105f02e0140040, 0xd4e68fc180040, 0x4081c40c2041, 0x4081fc0c2041, 0x1b9307582040c2041, 0xd7a82040c2041, 0x1bd6dc982040c2041, 0x1bd612e04041fe0c005102180c2041, 0x1b6704081c80e2041, 0x4b80f904302040fa041, 0x4920c005082180fa041, 0x49223106c03401700b005482180fa041, 0x1b0b0780380102041, 0xf906082a410c041, 0x960182041, 0x290068028012408c044, 0x29006802c0140092044, 0x1ac90a403e41b20990340184092045, 0x2900680308160092046, 0x18e047, 0x1a3f0708344098048, 0x3617a3f07482a40f0048, 0x1a9c064028810c048, 0x1b66d4e032010c048, 0x1840a2049, 0x1c40a2049, 0x6a742900f106881a00b0049, 0x35360e506483140a804c, 0xdeb033010c04c, 0xec07403841aa0cd064823011004c, 0xd4e87301ca0e106a834015a04c, 0xd646a6c19804c, 0x6a7419804c, 0x3e81840ba04d, 0x6d9c2e00f004001a00ce04d, 0x3e81c40da04d, 0xd4d87583a40f207083601a80c904b01580a804e, 0xdeb033810c04e, 0x3f81bc0ce04f, 0x1c40c2051, 0x7082040c2051, 0xa84102051, 0x1a2051, 0x1af5d6387e01c20b805481e00ac054, 0x35ebac70fc04001d00d805c01e00ac054, 0x358e0e106c81e00ac054, 0x6d9f58e1f808003e41e40e806c02e00ac054, 0x358e1f808003f41f20e806c02e00ac054, 0x1ac706b03500ac054, 0xe006a02180c0054, 0xdb3035010c054, 0xd7a6b1c1a8054, 0x6b241a8054, 0x6b241ac056, 0x510218100058, 0x7082040c2059, 0xd6487e02000f907402e00c2059, 0x1b2059, 0x1b0b07203800c8060, 0x1b0b07e03800f8060, 0xdb3038010c060, 0xdeb038010c060, 0x10007e83a01ca0e106a8324140060, 0xd7a87802000d706a8340140060, 0x4c825c05c82d4152060, 0x25c12402e416e060, 0x2a012e03e4172060, 0x26412e0920180060, 0x7802000e106f03701b0060, 0x6bd41c0060, 0x1b0b08083e41e2060, 0x1b6715005c01e407203881b00d0061, 0x36ce0f204081c80e2061, 0x6c2c1e00c00510218102061, 0xd7a83e0102061, 0x9241c2061, 0x9601c2061, 0x36160f003f01f00e0064, 0x6bd41c8064, 0xce065, 0x1ac8d4d85c01e80f007403941b00c906202b414808804001c40d0067, 0x12e01e40d2067, 0xd6067, 0x1ac707803900e0067, 0xe6067, 0x1ce067, 0x6bd753a1c80b803c01d00d80648220100068, 0x7f03f01e40ea03f01f00e406a, 0x1da06d, 0x46010007903c41d00e607082b4144070, 0x4001f20f107283841a00c905c02b4152070, 0xf804001e20e506802b4152070, 0x1bd6d8584001f20d806482e0152070, 0x1fa0f907883a01b00d506802e015a070, 0xd7ae8fc3e00f1074038415a070, 0x2000f907a03c41d80e806c0340170070, 0x1b6711603e41e40e806c0340170070, 0x1b0b07c83a4192070, 0x7c02000f107603a01a0070, 0x6d9c3e010007603a01a0070, 0xdeb6cdc1e0070, 0x6d9c1e0070, 0x542070, 0xa801e2071, 0xdb381f80f8072, 0x1b6707e03c80f8072, 0x1ea075, 0xd7a8404182078, 0x6d9c1f0078, 0x1f2079, 0x1b0b07303900fc07c, 0xdc983ac0fc07c, 0x6bd40fc07c, 0xdeb6e4c0fc07c, 0x1fa07d, 0x6bd41fc07e, 0xdeb6e4c1fc07e, 0x1fe07f, 0x35ea25807c03841a2080, 0x202081, 0x45a0d806802e01600a20500264110086, 0x2290510248114086, 0x32c0b604f026012e086, 0x23107083601a00b805802a4132086, 0x118828813a086, 0x118828813e086, 0x6082e0152086, 0x3e41e6086, 0x3724086, 0xf407603a01ca0d80668324148088, 0x8003e41ca0d50680324170088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x2a4132089, 0x970192089, 0x11a08b, 0x33415a08d, 0x1a208d, 0x36c0be05c02dc14c093, 0x6d81ec0be05c02dc14c096, 0x6b82dc132097, 0x492098, 0x304142099, 0x6bd4142099, 0xd403a016a0b00548298148099, 0x5c82d4152099, 0x5c82dc152099, 0x35ea22d0fc04001f20d006482e0160099, 0x7c82e416e099, 0x7201f20e80680324188099, 0x3b80fc06e835019809c, 0x3841820a1, 0x43a0f207503981c80a2, 0x4420f207503981c80a2, 0x35ea0a3, 0x8841e80ec07403941880a4, 0x8b01e80ec07403941880a4, 0x5a82b41520a5, 0x7282b41520a5, 0x5b82bc1520a7, 0x4b20a8, 0x7e83941b00d5068032415a0a9, 0x7c82e416a0a9, 0x7c82e416e0a9, 0x7c83041720a9, 0x25c07c83801720a9, 0x3900f906a83341920a9, 0xd7a83a41920a9, 0xd7a83c41d20a9, 0xd7a83e41d20a9, 0x1d60ab, 0x11083b01d00e506a831016a0ad, 0x76839419a0ad, 0x7883b419a0ad, 0x7883b41ca0ad, 0x35eba3f07883b41cc0ad, 0x7c02000f107583a01a00b0, 0x7c83d41ca0b5, 0x7c83dc1ae0b7, 0xd7a87e02000f907403841aa0b8, 0x7e02000f907a03a01ae0b8, 0x7e02000f907b03a01b00b8, 0x12e03e41820b9, 0x9941ea0bd, 0x3fc1ee0bf, 0x26412e09201c00c0, 0x8083e41e20c1, 0x7283541920c5, 0x72835419a0c5, 0x3d41ca0c5, 0x34419e0c9, 0x3c41a20c9, 0x12e03a41ca0c9, 0x7c83c41d20c9, 0x3c41a20cf, 0x3c41c20d1, 0x7c83d41ca0d5, 0x7f83841be0d7, 0x4041e20e1, 0x1af5d1f84041f20e1, 0x1b66d8583a81cc0e4, 0xdeb6c2c1cc0e4, 0x7c83c41d20e5, 0x7e83e41ea0e5, 0xd7a83e41e20e9, 0x22c07f03f01e40ea, 0x1da0eb, 0x1de0eb, 0x35ea0eb, 0x36ce0eb, 0x5420f0, 0x1b6708083e41e40f1, 0x8083fc1f20f1, 0x1bd6dc984041f20f1, 0x35ea0f3, 0xdeb6e4c1fc0fc, 0x1fe0fd, 0x37ae119, 0x41a129, 0x37ae129, 0x43213d, 0x418141, 0x432141, 0x37ae141, 0x37ae149, 0x42a161, 0x37ae161, 0x428171, 0x430171, 0x37ae171, 0x37ae179, 0x462197, 0x4581a9, 0x4381ad, 0x4421ad, 0x4621ad, 0x43a1af, 0x4421b3, 0x43a1b7, 0x4581c1, 0x4621c1, 0x4401c9, 0x4521c9, 0x45a1c9, 0x4601c9, 0x45a1cd, 0x4601cd, 0x4501d3, 0x4501d7, 0x4501dd, 0x4501e1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4381f9, 0x4401f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x9704b0248, 0xa844b8248, 0x9944b8258, 0xa804b8258, 0x542259, 0x34259e7, 0x347da13, 0x3535a3f, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0x3781af5, 0x366db0b, 0x37adb67, 0x37adbc1, 0x1a41, 0x1a15, 0x19e9, 0x6bd445210007883a01c20d005682a4144070, 0x8003c41900c004c0120080019, 0x4001e20c80600120080019, 0xf10640300090040, 0x640300090040, 0x679810c067, 0x347e0e00518218058019, 0x6082a4132086, 0x2a012e04001e40f107503981ca0d806a832415a0a2, 0x1f00e0043019c058019, 0x1c008603380b0050019, 0x6b201f20e005102180ce06002c00b0052020, 0x35902a107c828810c0670308160058029]
def ts : List Step := [⟨0x36cdaf4d6389702300f907883b01d00e506482e01440860380160070020,15,0x4140b1812d00c005b006780a201a400a0079012f01ec039c0530186⟩, ⟨0x6bd01c00860338160058019,50,0x160033000202000440082000600fc0438194023c036006f01500292052c013807300ec01e4039003a00ac02e403880ee022a04400bb01930324029807800c4018a05f40bd817a00a60144003018d02f205e00c60190032205f00bf0185⟩, ⟨0x35380f90700360180086040819c0c005602a00e0058020,38,0x26815a021c019c07c816f02200094066809f016405d806c00ab01ac047809d007900f001f003880c400a6014407380ac015405f40bd817a02f205e00c600bf0142053c0568185⟩, ⟨0xd7a038010c0810338124058019,29,0x100fe00100198099005e05d801b802d022003b8093019602a0052c056800d0018003801f8006032006440be017e0152002c0ca8053⟩, ⟨0x4b810007c83601920c105802b4144086,23,0x4a009e8125024001c0037817102d8057c07400fe025e04c407e814200fc05cc0bb011001dc049807780f6⟩, ⟨0x1c008604081c80e2041,3,0x2b003c0072⟩, ⟨0x361610007c83c41d00e006c03401700ad03e01c00c8060,5,0xcf0276047805580aa⟩, ⟨0x1b93d7a6b1c54025c07903c41cc0c9056828810207c0308164082019,9,0xde031e028c0398074002005f405480e7⟩, ⟨0x6bd01c0086040819c058019,35,0x668059019b01ac0664097813100f201f00388198010c065c07380f0017e0310062817d02f605e8029805200a206340bc8178031803bc0c8017c02fc02a40ca8185⟩, ⟨0x7c83801b00d004302000e00670300104058020,29,0x7b02da00a4069019a00a4053c05680b2016c04e808f00d501580144055017d02f605e80bc8178031802fc03e811002ec03580298185⟩, ⟨0x1af407002180e00670300104058019,41,0x3b008802180978132033a012c0338005021c01f4088013a02ec035406b005300a200180c680ef032006440be017e015206540ce00aa02fa05ec0bd017902f0063005f814f015a05040560185⟩, ⟨0x29012805401a00ce05002480e0060029,6,0x807f000800cc017802d⟩, ⟨0x6d9c2e01480a004a01f208604001c40ce04902080e0052019,15,0x19806c00420086035c002817700fa01240cf80890188001802b0046⟩, ⟨0x1af407002a410c0670300104058019,40,0x11e0140049006701ae00140bb807d0092014400300a9015405f40bd817a017e011804301a0033c05540a8014f029602b4056019c001606540298191032005f00bf018d02f205e00c60185⟩, ⟨0xd7a038010c0670300104058019,59,0x57807d816e01f804880920016024203c802c006a025e02d8000010401fa01a00a10004006801780b98176005e00b401c0110034204c007b0086034001180cf015502a0053c0a580aa015802b405f817d02f605e80c6817902f006300c8019102f805f8005819500a6067002b0184⟩, ⟨0x36cfa1312e03e41e40d806a83241500a203381580a8029,24,0x2dc042004f00f20208017801c014b028605040c100c502f605e80bc80f601fa05cc0978131028405d80880184⟩, ⟨0xdb3679c1c80be05e02a00d006701c00c0058029,24,0x2b8056402a0055009e00c401a002e005e00b408d013f027c052c09c0139018a05f40bd817a02f205e00288185⟩, ⟨0x35e814007002a010c0680338104058019,56,0x1c2052c0118008005a0160017011b02160584082811e025604d00d2006700d4001403400f000a20018005819c00ac01f807e8173025e04c40a101760220068c043000e02f805f8051817b02f4004800801a2015206540c880ef032006340bc805302f006300c20185⟩, ⟨0x1af407002a010c0680338104058019,38,0x82005e01e400e00a281390294053c0a681a5025e03f40a1017302ec044007800c502fa06400c880a3002005ec0bd00f6010c00380d1019502f805f80c6817902f006300298184⟩, ⟨0x6f584b80f907283601aa0d006482e015a0a905102180c2041,7,0x1dc0a380f2022203c007b007d⟩, ⟨0xdeb058028013c07f0380180086040018409a04101f80f4058019,8,0x380068034800801c403900a380f0⟩, ⟨0x1af4072838010c0710338104058019,62,0x10802a0032024400d80e101ca06a004a812e034e02300280067004c00140a8814c029c054c0aa815401800438095813401e0014400300a900160670051801001ec02180be017e031a025c08a805300fa02140be817b02f403740c8017902f0063000701a2032a035c0bb8049034c01180c88185⟩, ⟨0xd7a038010c0710338104058019,28,0xcc03780210043000a05540a781390352035c0bb807d0092069804b8046018a05f40bd817a02f205e00c60006032006440ce01a2⟩, ⟨0x679c2c00e807003601800b8054828811008604001f40c204101f80f4058020,27,0x56007401000134043c03d00fd00aa00a802f010d02520074010001e00b0016400c806500b8006c0bc005300a401440c28184⟩, ⟨0x1ac707c83c81b00d506683241780ad05101c00ce02c,15,0x468027011d02120568061816100a003e008b00c5022005d806b0053⟩, ⟨0x160070021810007f030813408203f,4,0x32007000f8069⟩, ⟨0xdebebd01c00860338104058019,55,0x510063818f019a04bc06f80de017a06b404781ac0356019c013000502a4053c07800bf018403100628051000c03bc0c880a900160670051801001ec0344043000e034406540be017e031a05f40bd817a02f205e00c6011500fa04400bb00d60354014c0c80185⟩, ⟨0x6bd01c00860338104058019,27,0x51406a00cc035c0454088017601ac06a8043000e034403c00c0817d02f605e8029818d02f205e00c6019002f805f80548195⟩, ⟨0x35e80e0043019c058019,34,0xcf8150029602b4044800e010c06600950046028403580bb0037022003b80930071035e002c054819502f805f8029805200a206340bc8178031806400c88185⟩, ⟨0x6a701c00860338100058019,28,0x10c066000700a9014c02e006b01760220036c077012600e20310029805200a206340bc817803180374077819002fe02d40d80185⟩, ⟨0x3801500860338100058019,62,0x370057031200000b0015e02ba03f009101a3000800d00b9016e02de0294052002f005a02a0009000e0020002c05480a601fe02e00230104027803f406b005e009401140b98176006e00e008800c400a601440c6817902f006300778190032205fc05a814b02aa060c0c001b002f806c40c20185⟩, ⟨0xd7aea7454025c07c83c81d00e006002900e206702000a4040019,27,0x3c407b013403160290048000e002002a404980c80056035c0208097016e02e002300c402fe02d405f00bf02aa060c0c0017c⟩, ⟨0xd7aeb244b80f907883b01d00e507003241700b004301c0080019,18,0x81806c02e000400b5816c0148034c079012f01ec02d40a481830300050c077817f⟩, ⟨0x1c00860338100058019,48,0x1d0034007f80f50102022803600800110003801f81890368050c08f806d036605dc087011901dc012408a81b202f806c4062805300a40144003018d02f205e00c600ef032006440bf80b5017c02fc0a48150030606000d80185⟩, ⟨0x6bd747e0f907903981ca0d805e02e015a0a903801580a802c,17,0xf9019601300b5815a02e005bc04e0143023e03540bd817a01ba05fc08c810e⟩, ⟨0x1c00a9043019c058019,40,0xcc010404b80b7008c06d8033800502ee01f40248115018803140298051000c03bc0c8019102fe02f805f814f02aa060c0c000a9002000480530075036a06340bc8178031802d40d80185⟩, ⟨0xe0043019c058019,63,0x3dc074804c01f405780ad0034005c05b80b8016f005e00b404e006700d40118082011f0278001407e806801ac0178025004500fc05cc0bb0038022006dc009001001520298003807500ac06d40aa814f0296060c05a81800360064406e8190031a03140bd817a02f205e00298051031800180c20185⟩, ⟨0x1af5d1f89704b210007803a017008604001e00d005602a0120078019,21,0xc601ec01c40b1018b000a05c0077009c02f605e8003014f02aa060c0c00036022002a4053010a⟩, ⟨0xd7a83e410c0710338184058019,49,0xa4011a05f007c007100d6062c0028047022806e4009000e0020024c03300c8014c035c0208097016e02e002300bf01880144003010a028c05fc0a78155030606000ba00bb00a600d806e813702f205e00c60119022002f00dc0185⟩, ⟨0xd7a83e41720860338184058019,50,0x52017c031e01c40c40022014e016804e805e00b000e4030800a0226044808a0064018a05ec0bd0051000c04280a00146017c02fc0a4814f0306060000c01740176014c01b01100178037409b81b802f205e00c600d5037405fc0c20185⟩, ⟨0x6bd43f00e106a032017008603c019c0c2054,17,0x8602f800f8052009b02f605e80bc8178031804280a80183030000d808800bc⟩, ⟨0x6bd41f20860338184058019,42,0x100800006062004c000700c6029800480100378048c06500ee037605c00c3813301aa06e808c813701ba05e40bc0051031804280bf80be017e05240a801830300006005d8036022002f00dc0185⟩, ⟨0x35ea0860338184058019,7,0x5005300dc017406f4085017f⟩, ⟨0x1af507883841700a904302000ce06002a0120058029,34,0xbe00a400e2063c01e003d016603f407580c9026c04cc06b8118018a05e40bc005300a401440c60140028c02f805f8183030002a4053010a01dc05dc0248185⟩, ⟨0x35eba9b07283841a00c905c02c015a0a9044021810006002a0130058029,18,0x9380f10238014002000b301fa03ac0b200f30116045c02980a9014c042808700ee⟩, ⟨0x1af505c02a411008604001a00ce05402400b0052019,37,0x15b02cc01300470067023803e00520005012005f00c580860380021004901bf02f405e40bc0052000c06e0085017f029e05540c18180037c043805f00bf00a206300770185⟩, ⟨0x1af507c02e0152086040019c058019,28,0x2b003a007f803501fa0508073017302ec00d80e0805200a206300dc00be017e030402980a90022005400780a6021403700bf8185⟩, ⟨0xd7a89704b00e105c82a410c08003c819c0c0019,44,0x14802b80be018a00b6009006c80e000ba005c02f805e00b0040807f818e026c046005800fd028405d40b98176018805e40bc018c000c05180bf80be017e053c0ab0183030003040310011001e02980850184⟩, ⟨0xd7a8a802000f105c82a4132086040019c0a804801c00b0052020,29,0xa4031e05f00c500710044016002f010102040638062817902f0014c028818c0280051805f00bf029e060c0c000a9014c04280c20185⟩, ⟨0xd7aea6c54025c0f007703ac1d20e403d01e20ec07403841b00c9056829013809604401d80d006703001580a8026,24,0x168041809a814801c6025801800830128028007a00f1031e03140bd810a0280051805f00bf030606000998136⟩, ⟨0x35ea0f105c82a410c08003c819c058019,66,0x1e80b3020e02bc05280a402f802180e280da002e00c802f80ea00bc02c407e81c402c605a80b4816802ce03b0076815702d8061c06480ce026c04cc08f80d7018a05e80bc8178000c05180ab018303000304054806200220054009800f014c042808700be017e01440c60177009000d80e181be0370014c0c20185⟩, ⟨0x353a0f407403941c20d005682900a804c,8,0x2180594096008e02380290048017c⟩]
def os : List (Nat × Nat) := [(404,0x36cdaf4d6389702300f907883b01d00e506482e01440860380160070020), (405,0x6bd01c00860338160058019), (406,0x35380f90700360180086040819c0c005602a00e0058020), (407,0xd7a038010c0810338124058019), (408,0x4b810007c83601920c105802b4144086), (409,0x1c008604081c80e2041), (410,0x361610007c83c41d00e006c03401700ad03e01c00c8060), (411,0x1b93d7a6b1c54025c07903c41cc0c9056828810207c0308164082019), (412,0x6bd01c0086040819c058019), (413,0x7c83801b00d004302000e00670300104058020), (414,0x1af407002180e00670300104058019), (415,0x29012805401a00ce05002480e0060029), (416,0x6d9c2e01480a004a01f208604001c40ce04902080e0052019), (417,0x1af407002a410c0670300104058019), (418,0xd7a038010c0670300104058019), (419,0x36cfa1312e03e41e40d806a83241500a203381580a8029), (420,0xdb3679c1c80be05e02a00d006701c00c0058029), (421,0x35e814007002a010c0680338104058019), (422,0x1af407002a010c0680338104058019), (423,0x6f584b80f907283601aa0d006482e015a0a905102180c2041), (424,0xdeb058028013c07f0380180086040018409a04101f80f4058019), (425,0x1af4072838010c0710338104058019), (426,0xd7a038010c0710338104058019), (427,0x679c2c00e807003601800b8054828811008604001f40c204101f80f4058020), (428,0x1ac707c83c81b00d506683241780ad05101c00ce02c), (429,0x160070021810007f030813408203f), (430,0xdebebd01c00860338104058019), (431,0x6bd01c00860338104058019), (432,0x35e80e0043019c058019), (433,0x6a701c00860338100058019), (434,0x3801500860338100058019), (435,0xd7aea7454025c07c83c81d00e006002900e206702000a4040019), (436,0xd7aeb244b80f907883b01d00e507003241700b004301c0080019), (437,0x1c00860338100058019), (438,0x6bd747e0f907903981ca0d805e02e015a0a903801580a802c), (439,0x1c00a9043019c058019), (440,0xe0043019c058019), (441,0x1af5d1f89704b210007803a017008604001e00d005602a0120078019), (442,0xd7a83e410c0710338184058019), (443,0xd7a83e41720860338184058019), (444,0x6bd43f00e106a032017008603c019c0c2054), (445,0x6bd41f20860338184058019), (446,0x35ea0860338184058019), (447,0x1af507883841700a904302000ce06002a0120058029), (448,0x35eba9b07283841a00c905c02c015a0a9044021810006002a0130058029), (449,0x1af505c02a411008604001a00ce05402400b0052019), (450,0x1af507c02e0152086040019c058019), (451,0xd7a89704b00e105c82a410c08003c819c0c0019), (452,0xd7a8a802000f105c82a4132086040019c0a804801c00b0052020), (453,0xd7aea6c54025c0f007703ac1d20e403d01e20ec07403841b00c9056829013809604401d80d006703001580a8026), (454,0x35ea0f105c82a410c08003c819c058019), (455,0x353a0f407403941c20d005682900a804c)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 404 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x34119f0cee6703349950c8663b31317c8bb05a72d11620b0a5832b915b0a5652327993b09b04cf26192fc9744b324a92508f447323891b48d0440219902c7fa3fa1f48f907ba3db1eb0f547a43d11e10f0077e3be1d40e7c73c38b1b50d4067c077037810806c031 else (if page<2 then 0x532a9814a8a4a521a909480a285132895448a1f50da8593fa9e24eb275534a9884c225e92ec9664b2a5812be94b4a024d520690146da319150899449224111088540d2010fa27ce3891c40e1a7093811bf4df86fb3771b30d966c93609aa4d4869f34b9a58d2868b else 0x7353999cb4e24711b845c10dee6f3b77dbb2dd16e4b71db8adc26d7b6adae2d706b6b541a60d22690b4459fcce6672b38d9c2cdd66b3355996cca664b305970c9c64db169832c045f8af9d7c2bcd5e62f09722b7d5b42c79604b0156eab6d5b2ac55602a9d516a6f)) else (if page<5 then (if page<4 then 0x953ca8a52927392d48163991bf8c746062ed1678b1456a29b05e82dc12e08503f81dc0ca05902180fc06a03101680ac04a01b00c804c01a004ffc7f6bf45f7cfbd7de3e59f28f927c0be01ed6f617af3d21e76f307963ca9e4cee57613a91d42e9e74e3a51d26e8d else 0xaf15786bbf5d5ade56dab655b0ad6569ab0b57cab3d56aa77537a96d4a6a13500a7c537e9a14cba60d2aa945496a48d20a8e744aa19d0c685d42da11504e81b40ca024fe67e13ee9f44f867b53d69dece567293899c34de26a335099b4bae5a52ca960cae65712b4) else (if page<6 then 0xbf25f86fc17dfbef5f6afb17d6be65f2af937c5be25ef6f797bbbdcdee2f597abbd55e4ef0f77dbb8dd9eecd75bbad5d66eaf749ba45cc6e4d71fb8f5c6ae33711b7e5baadad6d5b6a5af6d7767eb35d9aaccf65fb15d89ec31605b0257f2be95f3af8d7c2bd15e6 else 0xdb86dbf6d5b61da7ed37697b4ace8e6d32df92fc65e0df06d835bf65faefcd7e5))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6125 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6125 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6125 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6125 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6125 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6125 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 4, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6125 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 388) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6125 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6125) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg388 : ∀ k : Fin 3, 6172 ≤ seedRef (388+k.val) ∧ seedRef (388+k.val) < 6226 ∧ seedMask (388+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (388+k.val)-6172) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 388 ≤ i) (hi : i < 391) : 6172 ≤ seedRef (i) ∧ seedRef (i) < 6226 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6172) := by
  have h := origin2Pg388 ⟨i-388,by omega⟩
  rw [show 388+(i-388)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6172 ≤ i) (hi : i < 6226) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-6172) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 6172+(i-6172)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-6172) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg391 : ∀ k : Fin 1, 6310 ≤ seedRef (391+k.val) ∧ seedRef (391+k.val) < 6378 ∧ seedMask (391+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (391+k.val)-6310) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 391 ≤ i) (hi : i < 392) : 6310 ≤ seedRef (i) ∧ seedRef (i) < 6378 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-6310) := by
  have h := origin4Pg391 ⟨i-391,by omega⟩
  rw [show 391+(i-391)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6310 ≤ i) (hi : i < 6378) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (i-6310) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 6310+(i-6310)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt4 (i-6310) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg392 : ∀ k : Fin 1, 6434 ≤ seedRef (392+k.val) ∧ seedRef (392+k.val) < 6492 ∧ seedMask (392+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (392+k.val)-6434) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 392 ≤ i) (hi : i < 393) : 6434 ≤ seedRef (i) ∧ seedRef (i) < 6492 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-6434) := by
  have h := origin6Pg392 ⟨i-392,by omega⟩
  rw [show 392+(i-392)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6434 ≤ i) (hi : i < 6492) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) (i-6434) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 6434+(i-6434)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt6 (i-6434) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg393 : ∀ k : Fin 1, 6492 ≤ seedRef (393+k.val) ∧ seedRef (393+k.val) < 6560 ∧ seedMask (393+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (393+k.val)-6492) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 393 ≤ i) (hi : i < 394) : 6492 ≤ seedRef (i) ∧ seedRef (i) < 6560 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-6492) := by
  have h := origin7Pg393 ⟨i-393,by omega⟩
  rw [show 393+(i-393)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6492 ≤ i) (hi : i < 6560) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (i-6492) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 6492+(i-6492)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt7 (i-6492) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg394 : ∀ k : Fin 2, 6560 ≤ seedRef (394+k.val) ∧ seedRef (394+k.val) < 6619 ∧ seedMask (394+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (394+k.val)-6560) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 394 ≤ i) (hi : i < 396) : 6560 ≤ seedRef (i) ∧ seedRef (i) < 6619 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-6560) := by
  have h := origin8Pg394 ⟨i-394,by omega⟩
  rw [show 394+(i-394)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6560 ≤ i) (hi : i < 6619) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (i-6560) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 6560+(i-6560)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt8 (i-6560) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg396 : ∀ k : Fin 8, 6961 ≤ seedRef (396+k.val) ∧ seedRef (396+k.val) < 7025 ∧ seedMask (396+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh15) (seedRef (396+k.val)-6961) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 396 ≤ i) (hi : i < 404) : 6961 ≤ seedRef (i) ∧ seedRef (i) < 7025 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh15) (seedRef (i)-6961) := by
  have h := origin15Pg396 ⟨i-396,by omega⟩
  rw [show 396+(i-396)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 6961 ≤ i) (hi : i < 7025) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh15) (i-6961) := by
  simpa only [show 6961+(i-6961)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt15 (i-6961) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7025, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State15) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs392 : i < 392
  · by_cases hs388 : i < 388
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs391 : i < 391
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs394 : i < 394
    · by_cases hs393 : i < 393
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
    · by_cases hs396 : i < 396
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin15Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin15Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 52 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh16) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 52, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<52) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<52) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State16]
  by_cases h : i<7025
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7025 < 52 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7025) hj
    change Sat f (wantedMask (i-7025))
    rw [q]
    exact outGood f good _ hj
