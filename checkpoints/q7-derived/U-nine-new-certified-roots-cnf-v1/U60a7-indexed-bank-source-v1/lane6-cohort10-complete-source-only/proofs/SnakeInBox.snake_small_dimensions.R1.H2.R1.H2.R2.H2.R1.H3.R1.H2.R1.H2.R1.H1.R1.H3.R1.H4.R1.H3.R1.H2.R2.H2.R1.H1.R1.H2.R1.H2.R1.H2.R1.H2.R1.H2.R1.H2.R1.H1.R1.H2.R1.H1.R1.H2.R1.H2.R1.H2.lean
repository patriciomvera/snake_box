import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x6f5c08802400a0030010006, 0xb401a006, 0x11401a006, 0x13401a006, 0x2a806402a006, 0x2a807402a006, 0x1680a404a006, 0x3280a404a006, 0x3280b404a006, 0x26812408a006, 0x2a812408a006, 0x32812408a006, 0x32813408a006, 0x6f5c08c02600b0038010007, 0x13c01e007, 0x11c02e007, 0x11c04e007, 0x27812408e007, 0x33812408e007, 0x33813c08e007, 0xa703380dc05e02b814009e007, 0x10e007, 0x6f5c0a00300100038018008, 0x6f5c0c204f0178080018008, 0xdeb897009e04d016808003e008, 0x52009, 0x92009, 0x4b015806c01e00b404800c, 0x97025806c01e00b404800c, 0xa603300d805c028013408800c, 0xa603300d806102a813408800c, 0xa603300d206502e014009a00c, 0x1e00d, 0x13403a00d, 0x13405a00d, 0x4b815c06e01780a804c00e, 0x4b815c06e01f00bc04c00e, 0xa703380dc05e028013c08c00e, 0xa703380fe067030813c08c00e, 0x5801c0080030816003e00f, 0x4200f, 0x13c05e00f, 0x46013008601c008002c014, 0x22805401a0070030015, 0x17403a015, 0x12a015, 0x17c03e017, 0x12e017, 0x6601b00a004c824c110018, 0xcc606601b00c906082e0128018, 0x6630130018, 0x384142018, 0x492018, 0x184042019, 0xa0030010c08003f810406a019, 0x3c8104072019, 0x3c81840b2019, 0x21803c01c, 0x83003c01c, 0x85403c01c, 0x86403c01c, 0x663413801c, 0x18404201d, 0x4900e0060010407a01d, 0xfc04201f, 0x3f80fc05e01f, 0x50018008002080f8078020, 0xb003800fe079030815c0a0020, 0xb003800c205e02e01600a0020, 0xb003800fe06102e01600a0020, 0xb0038010006102f01600a0020, 0xd7aea741c00d606701f40b0020, 0x184082021, 0x2180c2021, 0x19e805102600c2021, 0x66340c2021, 0x142021, 0x5480a404e025, 0x6f5c0ec06e034019c08c026, 0x3380bc052027, 0x1a40ce027, 0x14e027, 0x4b2028, 0xdeb81e40dc06702b811805e029, 0x6f5c0f206c032811006a029, 0xdeb81b80d006702b811806e029, 0xd2081a4092029, 0x4a805802b, 0x19e705702b005c02c, 0x4ba02c, 0x97006202d, 0x3e810407a02d, 0x6a7419807d032818408802d, 0xd0a679c15c02e, 0x67a415c02e, 0x6202f, 0xa703380ce05e028013c08c02f, 0x82031, 0x2e807c03a81900a8034, 0x4ca034, 0x3c8104072035, 0x685416c036, 0x69042800c003f8184070037, 0x5001800710308104078038, 0x23009804301e40ae038, 0x5e010007903b01940b0038, 0x2a012e03800f2039, 0x172039, 0x17a03d, 0x1fc0be03f, 0x7002000c105f02f0140040, 0x4b80e006082e4152040, 0x7002000c105f02f0170040, 0x6904180040, 0x290058028012408c044, 0x29006702c0140092044, 0x29006802c0140092044, 0x34812408e045, 0x1a40ca045, 0x18a045, 0x29006802c0140092046, 0x2900680308160092046, 0x2b813c092047, 0x33813c092047, 0x5200d0065030815c092047, 0x33815c092047, 0x1ce07703781a00cf047019c092047, 0x33815c09e047, 0x67817c09e047, 0x1bc0ce047, 0x18e047, 0x6904190048, 0xd2083c41d2048, 0x29006702c015409a049, 0x14409e049, 0xa4028810006803281600a0049, 0x1840a2049, 0x1c40a2049, 0x6f5f5ea0f004001a00b0049, 0xd2081e40d2049, 0x192049, 0x11083b01a00ce066831011804c, 0xe603b01b80d0066831011804c, 0x8b41d80dc066831011804c, 0x7301e20dc066831015a04c, 0x8a41d80dc067033418804c, 0x6a7419804c, 0x14409e04d, 0x1a9d077839c0e004e, 0x88439c0ee06f035c1a00cf063028812404e, 0x6a7419c04e, 0x3f817c0ae04f, 0x3f81840be04f, 0x36ce0f003e81b80d0050, 0x1ac906c83240ac054, 0x6b241a8054, 0x1aa055, 0x6b241ac056, 0x3c81dc0ce057, 0x3f81e40ee057, 0x1ae057, 0x5e010007903b01d00d0058, 0x510218100058, 0x7081840ba059, 0xd7ae904190059, 0x1b2059, 0x2040fa05d, 0x1ba05d, 0x2040fe05f, 0x1be05f, 0xd20838010c060, 0xf004001fa0e106a8340132060, 0x7803bc10007f03841b80d0067028013c060, 0x36ce1e008003c81c20d806a834013e060, 0x1af5d1f87802000d80678334140060, 0xd7a87802000d706a8340140060, 0xf004001c20de06a8340140060, 0x26412e0920180060, 0x2210f0039c1c20dc06c0340182060, 0xd208380190060, 0x7802000e106f03701b0060, 0x6bd41c0060, 0x36ce0f204081c80e2061, 0xd208300102061, 0xd7a83c0102061, 0xd7a83e0102061, 0x6f5c4620e0068028011c061, 0x9601c2061, 0x69040cc064, 0x6bd40cc064, 0x6bd41c8064, 0x1b40d2065, 0x1d40d2065, 0x1ca065, 0x6bd41cc066, 0x1bc0d2067, 0x1ce067, 0xd2083200e2069, 0xd2089700f2069, 0x1d2069, 0x1da06d, 0x1de06f, 0x1e108003c81e20ea07403981b00c90580288110070, 0x7e83c41ce0d80678324110070, 0xdb387c02000fd0728340152070, 0x35eba41d1f87c02000f9078834015a070, 0xd7ae8fc3e00f1074038415a070, 0x12c07c02000f10740334160070, 0x6d9c162070, 0x6d9c3e0100074039419a070, 0x6d9c4b01f0080039c19a070, 0x7c02000f107703941a0070, 0x7c02000f107603a01a0070, 0x7c02000f107703a01a0070, 0x7c02000f107703b01a0070, 0x6bd43e00ff07c83b81a0070, 0xd63e9041e0070, 0x542070, 0x6c2f4820ea07002040f8071, 0xdb381f80f8072, 0x1b6707e03c80f8072, 0x3482073, 0x1b0bd2083e01e4078, 0x6d9c1f0078, 0x6bd41fe07c, 0x1fa07d, 0x6bd41fc07e, 0xd7a83e01c0081, 0x202081, 0x11683401600a20500248110086, 0x4620d806802e01600a20500264110086, 0x11083d01b80d806a8288114086, 0x4620ce057027811e086, 0x6581f20c105c827812e086, 0x110828813a086, 0x10e828813e086, 0x38c0e6067032018e086, 0x8c418c0a604b0238110087, 0xf607903841ae0c6053027c110087, 0x116087, 0x33c11e087, 0x1108278138087, 0x1140304142087, 0x8881d00e706a8340192087, 0x4620d00580280116088, 0x8c41a00b00500238118088, 0xd403a01700b00548298148088, 0x7201ce0d80680324188088, 0x11103a01c80d0066032418c088, 0x11803a01c80d0066032418c088, 0x7201d00d8068032418c088, 0x10007c83d01de0e706c0340192088, 0x11e089, 0x142089, 0x324152089, 0x970192089, 0x231070828412408a, 0x8c41b80bc050027412808c, 0xe603b01b80d0066832818808c, 0x11e08d, 0x22106602b013808d, 0x14208d, 0x33415a08d, 0x14208f, 0x12e093, 0x3a80f406e03601aa093, 0x7501e80dc06c0354188094, 0x22107a03901b80d806a8330190094, 0x7501e80dc06c03541a4094, 0x8b41ec0f206f035c18c096, 0x6f835c1a6097, 0x492098, 0x6bd4142099, 0x5c82d4152099, 0x5c82dc152099, 0x6082e4152099, 0x6c8354192099, 0x7c83641ae099, 0x3b80fc07003741a809c, 0x38414209d, 0x7e837419a09d, 0x3bc0fe06f835819c09e, 0x70837c1ae09f, 0xf004001c20de06e03601a00a0, 0x12e87802000e106e03601a00a0, 0x3841820a1, 0x34820a3, 0x3b41ca0a5, 0x3bc1ce0a7, 0x4b20a8, 0x6082e416e0a9, 0x7201d00d806803241880a9, 0x3900e706c033c1920a9, 0x6bd43900d706a83401920a9, 0x3d80fc07683901980ac, 0x4ba0ac, 0x7e830417a0ad, 0x7883b419a0ad, 0x7883b41ca0ad, 0x35eba3f07883b41cc0ad, 0x7e83c41da0ad, 0x7883bc1ce0af, 0x7f83c41de0af, 0x3e80fc07a83901a80b4, 0x7e02000f907b03a01b00b5, 0xd7a87e02000f907403601aa0b8, 0x7e02000f907a03a01b00b8, 0x12e03e41820b9, 0x11403f41f20f107603701aa0bc, 0x8b02000fd07a03b01b80bc, 0x8c02000fd07a03b01b80bc, 0x3f41da0bd, 0x3fc1de0bf, 0x8083f41e20c1, 0x9703900e806c03401920c4, 0x8841e80dc06c03581aa0c4, 0x1c407203501900c5, 0x6a83341920c5, 0x7283541920c5, 0x3bc1d607f03d81c00d806b834819c0c6, 0x7581ec0de06c035c1a40c6, 0x73835c1920c7, 0x3bc1ce0c7, 0x3c41a20c9, 0x6c835c1aa0c9, 0x7083641aa0c9, 0x7c83641aa0c9, 0x72819c0cb, 0x34419e0cd, 0x3c41a20cd, 0x7e83741aa0cd, 0x7883b41ca0cd, 0xa803e010007e83c41d00cd, 0x7e83c41da0cd, 0x3841a20cf, 0x7f837c1ae0cf, 0x7f83841be0cf, 0x7883bc1ce0cf, 0x7f83c41de0cf, 0x3c41c20d1, 0x7481a80d3, 0x7481ac0d3, 0x7c83641ae0d5, 0x7c83d41ca0d5, 0x7e83d41ca0d5, 0x7e83e41ea0d5, 0x7c83841b20d7, 0x7c83dc1ce0d7, 0x7f83e41ee0d7, 0x7e02000f907b03d01d00d8, 0x3f41da0dd, 0x3f41ea0dd, 0x6bd41cc0e4, 0x7e83c41da0e5, 0x7e83e41ea0e5, 0x7f83c41de0e7, 0x3dc1de0e7, 0xd7a83e41e20e9, 0x35ea0eb, 0x3f41ea0ed, 0x3fc1ee0ef, 0x1b6708083e41e40f1, 0x8083f41f20f1, 0x35ea0f3, 0xd85e9041fc0fc, 0x6bd41fc0fc, 0x1fe0fd, 0x41a115, 0x37ae119, 0x42812b, 0x37ae12d, 0x37ae12f, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae14f, 0x37ae161, 0x430175, 0x37ae179, 0x43a197, 0x45a199, 0x462199, 0x4621a9, 0x4621c1, 0x4421c5, 0x4521c7, 0x4381c9, 0x4401c9, 0x45a1c9, 0x4601c9, 0x4421cb, 0x4421cd, 0x4521cd, 0x4601cd, 0x43a1cf, 0x4521cf, 0x4601cf, 0x4421d3, 0x4421d5, 0x43a1d7, 0x4421dd, 0x43a1df, 0x4461e1, 0x45a1e1, 0x4381f1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4421f5, 0x4401f9, 0x4501f9, 0x4581f9, 0x4601f9, 0xa804b8258, 0x34839e6, 0x34259e7, 0x347da13, 0x3535a41, 0x3539a41, 0x37ada41, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0x34820d406401c40d0006, 0x690410007703401840b0049, 0x1a4112402000fa06e03401840b0049, 0xd7a82880f20680308140092038, 0x5b02d006c034, 0x5482180f2039, 0xd2083fc1e20ec0640318112051, 0xd2087e02000f907b03a018007d03a01b00c202d, 0x69041fe0e804381c00ca049, 0x29006502c013c092045, 0x1a4107f83e41e20e106a821809e049, 0xd2083f01c006903281780a0049, 0x6f5c4620e0068033c0c2021, 0xd20833c0d2049, 0xdb387c039810007e83c41ca0dc06803340e004c, 0x69041e208703c81c40d0049, 0x1a4108083840d0049, 0xd2087c02000fd07883701a00cd04081fc0e004c, 0x34820fe070833c19a049, 0xd2081a009a049, 0x1a41070833c0a0049, 0x1a41070833c0ca049, 0x1a410e004001c20d906b828012608603e81540a2049, 0x1a41070833c092046]
def ts : List Step := [⟨0xd20838419e049,49,0x9b038202c005700e501e0041c04e81b100fc01f404101c202fe064c0c5019903300650069814b017c02f00e0015201b003400448088037e054007001bd0376053808f01a6034606880d081a0035406a40d3808c012406f80dc01a4⟩, ⟨0xd2083fc1dc0e006b834019e08603081600a0047,28,0x2100254086818a033006500ca808001ae057002200b6014c038c02480a2023c03740bc01a502d606a804100e00352069c0d2014f⟩, ⟨0x69041fe0ee06b833c140049,25,0x7e031802f005d000b01e000540e2014f029002480df007900e8022005981c3014802300d481a7034806e00ba81a5⟩, ⟨0xd20833c0ae049,14,0x5e807c00fa01e405981c30370029004601a9034e06900ba81a5⟩, ⟨0x1a4107f83b819e049,34,0x7900b7031606b403f00810178043c005811001e000540e281c4029002480df007900e8022005981c3014802300dc0175034a03800d4814f013a07180d381a4⟩, ⟨0xd2083fc19e049,14,0x4c81520192071c07001aa0352069c0d201b8011002cc0e1808c⟩, ⟨0xd2083c019e049,11,0x2e004501a5014806a40d381a4037002cc0e1808c⟩, ⟨0xdeb87c41d80e0067833418807f03081600a004c,12,0x174040c082808e014e01140db8187033206540bc0148⟩, ⟨0x1ac90f807302000fd078833c19a070026012408e045,13,0x9b0014052800901b9018405800a880d6035406a40a4014d⟩, ⟨0x1a41118040019e049,56,0xe2019c099806c024e01ac09b0090026405940ab014a02c403780d580be0374005404380a2016c072c0cf0189023c03740ba01a8034c068c0b581aa00f202740e301ca029a07240b680e2039001dc03a0175011002cc0e18092037c06e0052008c0352069c0d201a5⟩, ⟨0x69043e010007e83c41c00dc06802040fe04c,11,0x6f006d01a8034c068c0b301a9034e02480d200e1⟩, ⟨0xd20840019e049,50,0x21007100d803c809a8188011e02380ac0105013602e8005006d017c03c000a8046010e02880e680a7008a06dc0e6011e02e805e00a401ca029a07240b680e2039001dc03a0175011002cc0e18092037c06e0052008c0352069c0d201a5⟩, ⟨0x690419e049,51,0xfc01e004202f201b40138062008c00d000b000200140190024003700c2005405081ae00e206b004380a201be04e4072016a039c072407080e202da072003a00880166070c0dc011e02e805d40bc017a034a06a800d00a4011806a40d381a4⟩, ⟨0x69040d0049,15,0x2f003d81b400f001d00ba81a5014802300d481a7010c02580e781a4⟩, ⟨0x1a4107e8184092045,51,0x4d009400910124026c05b80a7001200280230045001c00a004c002601b6038406e817702f006940d500a4010c02580e780de011605ac0d4007700ea02f009500be00ec06a40d381a4024e067c06c80d8018a02300d301a30176014802b01d0⟩, ⟨0x353a25808003c41d80e806703100e004c,13,0x8d032a04180678149012403400d501a9034e049c0cf80d9⟩, ⟨0xd208184092045,64,0x1d804340c0819d033805740ab015c008e012406e016c03a202ec06e80c4002a055c04d8085014805d40548025018602180bb802f001a003804b001a034a00240e9012a017c049c0cf80d900ee05a406f008b035005ac0d501a9034e014802b00d8034c068c062808c018e073c0d2007500a002f003b01d0⟩, ⟨0x6904092045,49,0x1b501c402a805401d30144009400700150136002404281d20254030c05f00bc00ea01d803b811e02ea05dc0d280a4010c02580e780c702d2037804581a802d606a80d481a7034803600d301a3024e067c029005601b203140e8008c⟩, ⟨0xd2083540c0049,54,0xda80f1022e05b005680af02b2054c0ca8193033005740ce0197019c049c0cf805200ac03640d101a10340056c0610073018e0568059809d00f401c80ea0086014805d40d28096039e05a406f008b035005ac0d501a9034e069006c00c503a002300d301a3⟩, ⟨0x69040c0049,73,0xac023400cc0af816e02800010097815401360754098015d0338064c0c8818f033406340cb8198032806540ad0153019c02cc0d101a10340031c0b481aa01b0049c04100c102b6030806f008b02d606a00d301a3013a01e80000008017a01cc00d0001002201c80ea0086014806a40d38175034a02580e781a400b2067c029005601b203140e8008c⟩, ⟨0x1f107f03d81c00d806b835019c0c6,7,0x4fc0aa0191031e06340ca0195⟩, ⟨0xd2083300aa049,28,0x3c02480bb0001002201c802c819f00a4015806c80c5017e02f403981d4014802300ba81a5010c02580e781a9034e06900e801d6⟩, ⟨0xd7a87c41fc0f907b03c41c00d706a033819a0c606202b4038018,14,0x1e81180064040808a81d7025805b40a48106030e051c0c30195⟩, ⟨0x69041a8049,68,0x22c03a808101b302dc04a40ec8147027806400c381860300065408300cf0292076000280040136047806380d002d206a806c0127010403040ad80c201bc022c0b581a8034c068c04e807a0000002005e807300340004008807203a8021805201a9034e05d40d28096039e069002c819f01b2031404600bb03ac014802b01d0⟩, ⟨0x69043e2049,61,0x10d01d203ac05481b2036606d806e016c02b20574098819c02f6065c0cc0194023c037406381690354036002c819f01b2031404100c0017e02f40ad80c200e602ec0eb005200ac05580ed00de011607400b581a8034c068c04e807a00e4075004300a4011806a40ba81a5012c073c0d381a4⟩, ⟨0x3482049,58,0xcd810b02ba056405380dc003e017004900d203b605580ed01d6005a00000ad80c1013a002000080c2017a01e8008807300e4075002c819f02d2014806f00d801b2015804580c5018e07400430096039e029000d008c01ba05d40bb01a5035006980d1816b035406a40d381a4⟩, ⟨0x7b01f20f507683541980ac,3,0x4980ac8157⟩, ⟨0xd7a87c02000f70778340152070,6,0x66016d02c005a00b201aa⟩, ⟨0x1a4108003f41f20f107783b41aa088,11,0x3ec0b0015902c206a40d381a40286051804181dc⟩, ⟨0x34821f008003e41aa070,34,0xc2019d0246057409f015702c0058c0b601df03bc048407f819f024e03340a301a80352069c0d201a20342068006c80d401aa050c041808401b006980d181dc⟩, ⟨0x34821a805702b014807d03c81c00dc06c033815c09e04d,37,0x7100b6048800d80f600ca0088026805100ba0160027005300aa01fc04f01a002e4069406801aa0352069c0d2008401b006980d180c601fe020c0ee00520242067c09380d9⟩, ⟨0x1a4112e07002000be05481f407a02d,7,0x474037806e00e001c402d806c⟩, ⟨0xd2087242000ce06602f815c0ac03e81c00d802d,42,0x2600f50208005807400eb01d4003800a800600380788011005a023c05c80d280d0035406a40d3814301b006980d180ff010607700498092012c0690090801900a4067c09380d9030606080bf8185⟩, ⟨0x1af510a87802000d706a834007e021,5,0x3e007602bc020004c⟩, ⟨0x69043e010007e03601aa070,74,0x170060007600340098021000600580f2017100ae008c0120029009e017c02c01e3013a07840bf0185019404e808f017302ee06940b300d00190032406f81e001b805ac06e8138025c030809f011f01fe024c04900d102c006a804b0152003201480cf81270256058c0b601a801aa06a40d381a401a802100a180d8034c068c04181dc034406840d000d9⟩, ⟨0x34821f008003f01aa070,49,0x4a00bc011c05a805300fe04500a2809a028802940f28052033e049c09580c2012c04b80b1815201b805b00d2811e01ba06a00d101a1034005ac04e00d901a8032406a81430106021006c01a60346077006f81e0035406a40d381a4⟩, ⟨0xd208a804b80f806c83540fe065,17,0x6900d4038c04f8145013402940bd01a50106077004e00df035406a40d381a4⟩, ⟨0x37ae22107a03701b00d506701fc0dc06502b813c09a029,16,0x5a00000018007021801dc00a01550276025c0500177012600640c7018d⟩, ⟨0xd2089703300e006c02a4128021,12,0x6201bc03880350096012004181dc016a06a40d381a4⟩, ⟨0x1a410cc03e01c00d805702b015205e02a013c09a03400e0054018008,22,0xb7803a0056006001c0058008c005c0f480e3016a06800bc01a501be06a80d481a70348049c049802d⟩, ⟨0x26412e08843c010007e839c1c20dc06c03541a0060,4,0x21e02c405580b2⟩, ⟨0xd2089904b823111087802000fd07c03d81ce0e106e03601ae0d5069834018c0bc053025012405d,21,0xed021c040c08d8101020003c407700ef0144028c05c81eb023c05ac0d481a7034803fc04181dc⟩, ⟨0xd2088c44421e008003f41f00f607a039c1b80d806b83541a00c605e02b81580a9053017409e04d01a0054018008,20,0x13007a805a81ec021800b0016809c01b6038406e81aa0352069c0d2012702fa04240c70063⟩, ⟨0xd7a87802000dc06c01fc0be04f,4,0x16802d404c00a9⟩, ⟨0x6f5c0ca0440148050018006,3,0x38019⟩, ⟨0x69043e010006a81c008800c,73,0x2a0220013000780f4004a039c0d8000e002a07bc0f68054003a04780b8017602ee034006400df026e04800b2012d0126048407c8019013a07a00c180fa00a4067c0a8809202ce03240d281ee03ce02f80f0019201f0050807f81270258053006c809402c0058406a80db01c203740d5015e03cc0350042014301b006980d1808303b806a40d381a4⟩, ⟨0x348223111083d01b80d806a833815208803c81c00dc06502f013c09a045,31,0xa8088004c001e03d001280e7036000b400700150214003003b811e02e005dc0d280d0035406a40d381a4028603600d301a301060770049818e⟩, ⟨0x1a410f804001aa070,62,0x120041002000e402c0015004a00840110003004007c00f881ee030603e80f3819201f003e40908093025a05080a8809401fe067c0490160017c049c06d815e0298059c0b0812c01c2079806f81e00192035406a01a001ba05cc0bb81a5035406a40d381a401b202100a180d8034c068c04181dc⟩, ⟨0x348210007e83e01ce0dc06c0354152070,53,0x1af00cc00d803880e3016a00c008881120226046c07280e6022001a008c809d0360049409200fe02e005d00d280d0033206440c2019302f8066006f80eb01e602100a180d8034c068c0cb008303b806500f9011e02dc036c07080dd035406a40d381a4⟩, ⟨0x69041c008603f81e40ae050,8,0x92010c05a8178034a06a40d381a4⟩, ⟨0xd2089602000fd07383701b00d504401e40e004f,37,0xb4017607d004980920232027409e8141019603dc07d01910308064c0cc00eb01e602100a180d8034c068c0cb008303b806500f9011e02dc036c07080dd035406a40d381a4⟩, ⟨0x348210007e83e01ce0dc06c03540e004f,26,0x5d00b5023803f407e01f5033e04840f981a501b2050c06c01a60346020c0ee0199032606600f900df035406a40d381a4⟩]
def os : List (Nat × Nat) := [(451,0xd20838419e049), (452,0xd2083fc1dc0e006b834019e08603081600a0047), (453,0x69041fe0ee06b833c140049), (454,0xd20833c0ae049), (455,0x1a4107f83b819e049), (456,0xd2083fc19e049), (457,0xd2083c019e049), (458,0xdeb87c41d80e0067833418807f03081600a004c), (459,0x1ac90f807302000fd078833c19a070026012408e045), (460,0x1a41118040019e049), (461,0x69043e010007e83c41c00dc06802040fe04c), (462,0xd20840019e049), (463,0x690419e049), (464,0x69040d0049), (465,0x1a4107e8184092045), (466,0x353a25808003c41d80e806703100e004c), (467,0xd208184092045), (468,0x6904092045), (469,0xd2083540c0049), (470,0x69040c0049), (471,0x1f107f03d81c00d806b835019c0c6), (472,0xd2083300aa049), (473,0xd7a87c41fc0f907b03c41c00d706a033819a0c606202b4038018), (474,0x69041a8049), (475,0x69043e2049), (476,0x3482049), (477,0x7b01f20f507683541980ac), (478,0xd7a87c02000f70778340152070), (479,0x1a4108003f41f20f107783b41aa088), (480,0x34821f008003e41aa070), (481,0x34821a805702b014807d03c81c00dc06c033815c09e04d), (482,0x1a4112e07002000be05481f407a02d), (483,0xd2087242000ce06602f815c0ac03e81c00d802d), (484,0x1af510a87802000d706a834007e021), (485,0x69043e010007e03601aa070), (486,0x34821f008003f01aa070), (487,0xd208a804b80f806c83540fe065), (488,0x37ae22107a03701b00d506701fc0dc06502b813c09a029), (489,0xd2089703300e006c02a4128021), (490,0x1a410cc03e01c00d805702b015205e02a013c09a03400e0054018008), (491,0x26412e08843c010007e839c1c20dc06c03541a0060), (492,0xd2089904b823111087802000fd07c03d81ce0e106e03601ae0d5069834018c0bc053025012405d), (493,0xd2088c44421e008003f41f00f607a039c1b80d806b83541a00c605e02b81580a9053017409e04d01a0054018008), (494,0xd7a87802000dc06c01fc0be04f), (495,0x6f5c0ca0440148050018006), (496,0x69043e010006a81c008800c), (497,0x348223111083d01b80d806a833815208803c81c00dc06502f013c09a045), (498,0x1a410f804001aa070), (499,0x348210007e83e01ce0dc06c0354152070), (500,0x69041c008603f81e40ae050), (501,0xd2089602000fd07383701b00d504401e40e004f), (502,0x348210007e83e01ce0dc06c03540e004f)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 451 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<8 then (if page<4 then (if page<2 then (if page<1 then 0x20e10107f63ed1f60fa87ca3c31c68dd066c3031800bdc5e82d8135096045621310086c83221810bf85bc2da15f0ae04fc26412c095848824011008783641ae0bd053825411408604182000fc075033016809c04101f80f807a03201800b804001e008804001e006 else 0x54a2a4151ca8d545aa2950aa8354029f14bea4c525a9053c09d94e8a7212a693f492248d1da8ea465a2d915c87c437a06cfd67c93df1edcf6c72b3909c10dee6bc35819a4c326112fd9758b185882b515a0a6650127d13e09ee4e926d134099a4cc26512e48a4447) else (if page<3 then 0x72138f1c58e2b6fe37b1bd0de76f23715b60da86d1b681b3ed856c23609ad2d686b1b521a34d1968a344da12d0867933a59ccce066fb3759aaccf65eb2c98b0c2e616b091838bf05d5aea5746b955bf2df56f8b305942bf15c4ae156eab5159cac25602a79538a96 else 0x8aa453629514189fc4e626f136899c46e2050fa87542ea15907f82b413208302980ac04e0170078033fddfeaff47f93fa9fccfe37e73f1df38f8f7c73dc5ed0f617abbd59ea4f507a53d09e82f2c790bc6de28f067763b95d90ebc74bba4dd18e76733397dca2e44)) else (if page<6 then (if page<5 then 0xa7453529a14cea63d31297b4a7a4dd26292f491a43d1f68dd44fa1d508e843410a07d0368154069fbcfd67bb3dc9ea4f167693ab9c2cd426233059824be65c72da9664b1a56f2af94aca4e525281938497a4851fd8fa47c63c91d68e3c64a31117d8bd45de2df15f else 0xb945bc6dc36e0b6b5b26d7769cb3859aacbb64ab0f585ec1f5f7af3d792bc35e0aed5742b9f5ccae55712b655a4ad1d666b2d58eabad5d2ad3566ab25586abd55caadd556a9f54daa354fea7b53ca9dd4dea69532a97d4b2a53525a8ed436a1950ba8553f29dd4e9) else (if page<7 then 0xd896c3f61db0ad7febef5dbae4d676b33583ac0d59eabf55baa0d4f690f1e38eec50df0ef817bfbdf5ef6f797bbbdd5edef6b7b4bd4de72f3779abcc5e32f1778abc4de22f0f786bb9ddc6ed3764bacdd52e9d74cba55d1ee8d744ba15cf2e75739b9b5cd6e6572a else 0x6c6b631b15))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6092 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6092 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6092 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6092 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6092 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6092 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 43, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6092 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 427) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6092 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6092) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg427 : ∀ k : Fin 1, 6271 ≤ seedRef (427+k.val) ∧ seedRef (427+k.val) < 6334 ∧ seedMask (427+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (427+k.val)-6271) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 427 ≤ i) (hi : i < 428) : 6271 ≤ seedRef (i) ∧ seedRef (i) < 6334 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-6271) := by
  have h := origin4Pg427 ⟨i-427,by omega⟩
  rw [show 427+(i-427)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6271 ≤ i) (hi : i < 6334) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh4) (i-6271) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 6271+(i-6271)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt4 (i-6271) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg428 : ∀ k : Fin 2, 6334 ≤ seedRef (428+k.val) ∧ seedRef (428+k.val) < 6395 ∧ seedMask (428+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (428+k.val)-6334) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 428 ≤ i) (hi : i < 430) : 6334 ≤ seedRef (i) ∧ seedRef (i) < 6395 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-6334) := by
  have h := origin5Pg428 ⟨i-428,by omega⟩
  rw [show 428+(i-428)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6334 ≤ i) (hi : i < 6395) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh5) (i-6334) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 6334+(i-6334)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt5 (i-6334) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg430 : ∀ k : Fin 1, 6700 ≤ seedRef (430+k.val) ∧ seedRef (430+k.val) < 6770 ∧ seedMask (430+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh11) (seedRef (430+k.val)-6700) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 430 ≤ i) (hi : i < 431) : 6700 ≤ seedRef (i) ∧ seedRef (i) < 6770 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh11) (seedRef (i)-6700) := by
  have h := origin11Pg430 ⟨i-430,by omega⟩
  rw [show 430+(i-430)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 6700 ≤ i) (hi : i < 6770) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh11) (i-6700) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  simpa only [show 6700+(i-6700)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt11 (i-6700) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg431 : ∀ k : Fin 5, 6770 ≤ seedRef (431+k.val) ∧ seedRef (431+k.val) < 6840 ∧ seedMask (431+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh12) (seedRef (431+k.val)-6770) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 431 ≤ i) (hi : i < 436) : 6770 ≤ seedRef (i) ∧ seedRef (i) < 6840 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh12) (seedRef (i)-6770) := by
  have h := origin12Pg431 ⟨i-431,by omega⟩
  rw [show 431+(i-431)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 6770 ≤ i) (hi : i < 6840) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh12) (i-6770) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  simpa only [show 6770+(i-6770)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt12 (i-6770) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg436 : ∀ k : Fin 4, 6840 ≤ seedRef (436+k.val) ∧ seedRef (436+k.val) < 6882 ∧ seedMask (436+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh13) (seedRef (436+k.val)-6840) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 436 ≤ i) (hi : i < 440) : 6840 ≤ seedRef (i) ∧ seedRef (i) < 6882 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh13) (seedRef (i)-6840) := by
  have h := origin13Pg436 ⟨i-436,by omega⟩
  rw [show 436+(i-436)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 6840 ≤ i) (hi : i < 6882) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh13) (i-6840) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  simpa only [show 6840+(i-6840)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt13 (i-6840) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg440 : ∀ k : Fin 11, 6882 ≤ seedRef (440+k.val) ∧ seedRef (440+k.val) < 6939 ∧ seedMask (440+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh14) (seedRef (440+k.val)-6882) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 440 ≤ i) (hi : i < 451) : 6882 ≤ seedRef (i) ∧ seedRef (i) < 6939 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh14) (seedRef (i)-6882) := by
  have h := origin14Pg440 ⟨i-440,by omega⟩
  rw [show 440+(i-440)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 6882 ≤ i) (hi : i < 6939) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh14) (i-6882) := by
  simpa only [show 6882+(i-6882)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt14 (i-6882) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6939, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State14) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs430 : i < 430
  · by_cases hs427 : i < 427
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs428 : i < 428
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
  · by_cases hs436 : i < 436
    · by_cases hs431 : i < 431
      · obtain ⟨lo,hi,eq⟩ := origin11Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin11Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin12Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs440 : i < 440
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 52 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh15) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 52, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh15]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State15]
  by_cases h : i<6939
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6939 < 52 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6939) hj
    change Sat f (wantedMask (i-6939))
    rw [q]
    exact outGood f good _ hj
