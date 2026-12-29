import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x37ae26412c09200c204101f807c018008, 0x32009, 0x6f5c0fa06d010007402800c, 0x5681b405a00d, 0x2c80e4032015, 0x2c8154032015, 0x46013005501c0080032016, 0x12e017, 0xc80508264090018, 0x26010c018, 0x6601b00b804c824c110018, 0x26412e0284132018, 0x384142018, 0x6798142018, 0x492018, 0x2080e4052019, 0x4b806002c80e4052019, 0x2080e406a019, 0x2080e406e019, 0xb605a0104072019, 0x3c8164072019, 0x25c1240180072019, 0x2c8154092019, 0x308164092019, 0x2c815c0aa019, 0x3081640aa019, 0x3c81640aa019, 0x37ac0e705482180aa019, 0x3081640ae019, 0x3c81840b2019, 0x35e9ac706b03500b2019, 0x21803c01c, 0x2080fc05e01f, 0xa0030010007d02080d4052020, 0x97428008003c810406a020, 0x50018008002080f0070020, 0x6c2c1d208603c8104072020, 0x50018008002080f8078020, 0x25c124050018008003e8180082020, 0xb0038010006102f01700a0020, 0x2180c2021, 0x142021, 0x10007883941a00b805482200e0028, 0x19e8054028810c028, 0xdb302a010c028, 0xcf302e010c028, 0x2000f907403601aa0b505682a4110028, 0x33d00a80510284132028, 0xd4d02a0146028, 0x4b2028, 0x1bd71328300130086040010406a029, 0x3c8104072029, 0xd7a89202e00f0054820009a029, 0xd0a679c3580ec05e029011802c, 0x96014602c, 0x72836019a0c905e02b415202c, 0xd0a679c15802c, 0x4ba02c, 0x500180079030810406a02d, 0xd858300146072030810407002d, 0x6c2c1f20a9051818408202d, 0x3e81b409a02d, 0x6bd42e00ff07803980c202d, 0x3e81b40ca02d, 0x3e81c40da02d, 0xd0a679c15c02e, 0x22110e83fc1cc0e405c02dc15e02e, 0xd20684c168034, 0x4ca034, 0x5e82d412a035, 0xd20684c16c036, 0x2080fc072037, 0xdc983f81f80c00308104078038, 0x4b80e00600164082039, 0x3481a1305b02d0082039, 0x9240b2039, 0x172039, 0xd0989602800ff07c83401700a3040018008203c, 0x1f40da03d, 0x17e03f, 0xc80600218090040, 0xcc0600218098040, 0x6bd41900c005081e40b2040, 0x68fc1d40e006001a80c0040, 0x1a3f07803000e0040, 0xf806002180f0040, 0x1a9c073830010c040, 0xdb3030010c040, 0xd4e68fc180040, 0xdeb68fc180040, 0x6904180040, 0x6a68180040, 0x35ea25d07e03200b2041, 0x36160e906002a410c041, 0x3617a3f07482a40f0048, 0x1a9c064028810c048, 0xdeb032010c048, 0xd4e68fc190048, 0x1840a2049, 0x3081640aa049, 0x3c81640aa049, 0x3081640ae049, 0x3c81840b2049, 0x14409804301840b2049, 0x14409804301e40b2049, 0x192049, 0xdeb033010c04c, 0x7301d80dc068033411604c, 0x3d01e40ec06e03541a00cd062025011804c, 0xe603b01a00cd065031011804c, 0x11083b01a00ce066831011804c, 0xe603b01b80d0066831011804c, 0x8b41d80dc066831011804c, 0x11083b01b80d0067033411804c, 0x66028413204c, 0x6b23536221075835414204c, 0xd4e87301ca0e106a834015a04c, 0xd646a6c19804c, 0x3e81c40da04d, 0x1ac706b03500ac054, 0xdb3035010c054, 0xd7a6b1c1a8054, 0x6b241a8054, 0x6c281a8054, 0x3c81840b2055, 0x7982180c2055, 0xd7a6b1c1ac056, 0x6b241ac056, 0x3c81840b2057, 0x510218100058, 0x600218100058, 0x1010788384130059, 0x1b2059, 0x1f40da05d, 0x1be05f, 0x1b0b07203800c8060, 0x1b0b07803800e0060, 0xd20838010c060, 0xdb3038010c060, 0xdeb038010c060, 0xd858380146060, 0x4900e506002a414a060, 0x25c12403e4172060, 0x2a012e03e4172060, 0x26412e0920180060, 0x7802000e106f03701b0060, 0x1b0b07303901c0060, 0x1b0b07f03f01c0060, 0x6bd41c0060, 0xd9c6c2c1c0060, 0x1b0b08083e41e2060, 0x708374142061, 0x808384142061, 0x9601c2061, 0x9741c2061, 0x1b0b07c03900f0064, 0x6bd41c8064, 0xd9c6c2c1c8064, 0x3e81c40da065, 0xd9c83e00f006a, 0xdb36ce41d406a, 0xfa06b, 0x2040fa06d, 0x2480f804001e20e806802c00fa06d, 0x1da06d, 0x358e0f807903c00f0070, 0xdeb03c010c070, 0x10007c83d01e20e706b8324142070, 0xf804001e20e506802b4152070, 0xdeb6c2c3e00f906802b4152070, 0x1b0b07c83a4152070, 0x1af5d1f83a4152070, 0x7c02000f1077033415a070, 0xe484001e20e8073834015a070, 0xd7a87c01fe0f9078834015a070, 0xf803fc1e20ec0740340160070, 0x7f83e41e20e706c034016a070, 0x2000f907a03c41d80e806c0340170070, 0x7f83e41e20e706f034017c070, 0x1b0b07c83a4192070, 0x7c01fe0f9078839c1a0070, 0x7c02000f107603a01a0070, 0x7c02000f107703b01a0070, 0x36ca10107c83c81c2070, 0x1bd6d8584041c2070, 0x1b0b07f03f01e0070, 0xd63e9041e0070, 0xd9cec2c1e0070, 0xdeb6d941e0070, 0x6d9c1e0070, 0xfa073, 0x3cc10c078, 0x1b0b12e07201b00d00648310152078, 0x1b6708083c8182078, 0x1b9308083c41c2078, 0x1b0b07c03981c8078, 0x6d9c1f0078, 0xde06e4c1f0078, 0xfe07d, 0x1fa07d, 0x6f5b67207d, 0x6bd41fc07e, 0xdeb6e4c1fc07e, 0x2210510248114086, 0x37ada3f06002e4130086, 0x110828813a086, 0x10e828813e086, 0x6798144086, 0x6a68144086, 0x6082e0152086, 0xd8502e0152086, 0x3ac1a8086, 0x6a681ca086, 0x3724086, 0x8b01d80e805e02e016e0ad0548290118088, 0x7c83941b00cd06482d415a088, 0x8003e41ca0d50680324170088, 0x11104001f20e50708324170088, 0x7201ce0d80680324188088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x7201d00e506c0334192088, 0x142089, 0x19608b, 0x14208d, 0x12a093, 0x12e093, 0x36c0e705f02e016e093, 0x1a6093, 0x7501e80d806a8348188094, 0x3a80f306c035419a094, 0x8b41ec0f206f035c18c096, 0x8c41c00c00508278138098, 0x22107a03701b00d506202d0138098, 0x492098, 0x304142099, 0x384142099, 0x6634142099, 0x6a68142099, 0x6bd4142099, 0x25c1240380172099, 0x3780fc06002f416809c, 0x3b80fc07003741a809c, 0x2f414209d, 0x38414209d, 0x1620a1, 0x26412e030417a0a1, 0x3841820a1, 0x66341820a1, 0x67981820a1, 0x6a681820a1, 0x1a20a1, 0x66341c20a1, 0x67981c20a1, 0x6a681c20a1, 0x9703e20f207503a01cc0d806a83401920a2, 0x4420f207503981c80a2, 0x2e01520a3, 0x1ca0a3, 0x1ce0a3, 0x33180a3, 0x8b01e80ec07403941880a4, 0x3d41ca0a5, 0x4b20a8, 0x7c82e416a0a9, 0x11083b01d00e506a833416a0a9, 0x7e02000f9072836016a0a9, 0x25c07c83801720a9, 0x4ba0ac, 0x10007c83941c20cd06482e016a0ad, 0x3e80fc07a83901a80b4, 0x4ca0b4, 0x4580f907a03c81d40e807083601700b5, 0xd7a87e02000f907403601700b5, 0x7a83941aa0b5, 0x7c83d41ca0b5, 0x7f83e41ee0b7, 0xfc04001fe0f907403601ae0b8, 0x7e01fe0f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x6a83341920c5, 0x7283341920c5, 0x7283541920c5, 0x6e835419a0c5, 0x72835419a0c5, 0x3d41ca0c5, 0x73835c1920c7, 0x73835c19e0c7, 0x7201d00d706a833c19a0c9, 0x7883a41ca0c9, 0x7c83a41ca0c9, 0x12e03a41ca0c9, 0x7883a41ce0c9, 0x7c83a41ce0c9, 0x7083741aa0cd, 0x7c83d41ca0d5, 0x7f83841be0d7, 0x7f83e41ee0d7, 0x7e02000f907b03d01d00d8, 0x3fc1de0df, 0x8083fc1f20e1, 0x6bd41cc0e4, 0xdeb6c2c1cc0e4, 0x1ce0e5, 0x7c83c41d20e5, 0x3d41d20e5, 0x1d60e5, 0x1e60e5, 0x11083f81f80e5, 0x7f83e41ee0e7, 0x22107f03f01e40ea, 0x8083fc1f20f1, 0xdb383f81f80f2, 0x37ae119, 0x37ae141, 0x37ae161, 0x37ae171, 0x438199, 0x45a199, 0x4621ad, 0x43a1b7, 0x4421bd, 0x4381c9, 0x4401c9, 0x45a1c9, 0x4601c9, 0x4421cd, 0x4521cd, 0x45a1cd, 0x4601cd, 0x4421d5, 0x4421dd, 0x4501e1, 0x4381f1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4421f5, 0x4441f9, 0x4501f9, 0x4581f9, 0x9704b0248, 0xa844b8248, 0xa804b8258, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3539a41, 0x37ada41, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x3671af5, 0x36cdaf5, 0x3781af5, 0x36c9b0b, 0x6f5b727b39, 0x37adb67, 0x37adbc1, 0x2210e403c81ca0d806002881100860380130090040, 0x8843e00ff07903c41d80ea0648288142070, 0x4420fc07603941440a104302000e006102600f005a019]
def ts : List Step := [⟨0x4420fc076028814208604001c00c806102600f005a019,31,0x51006d0151023005ac080013600c201cc03a8160017601e40b1009d013805b005f8017003200740b0815f01a0056c0ac80cf01f603780420081⟩, ⟨0x3b81cc07e03b01c00cd050827011604c,7,0x46c079006d00d6037c07d80e0⟩, ⟨0x6b23536221075828410c04c,2,0x3980d3⟩, ⟨0x4420d5062828814208603e81b40c202d,58,0x738151023e021809a80b400fc009c062013b00ca018803300a00176032002f80710200027408c011b023800a00b0815f01f60380050808502c0038809b00e601c2032c0b7000c019a052c0a3007202940210040816f02c403bc004816d008000fc02700a2014800f406800c7⟩, ⟨0xd85e90342622107903a81c80d8060028813209304402000fa06402080f0040018,14,0xa000e3027a01180050047009e0130012802302740320080009d⟩, ⟨0xd9c89741f008003e810406a020,5,0x220274027c06400a1⟩, ⟨0x342614007c03b01d00d805e02d01480a1049821810007d03080f005a018,25,0x13e01ac002801600c400940130010803a004600a006f00e000b0056c075804302ba05800b100ef0218002c0878009⟩, ⟨0x22106a828814208603e81b40c202d,66,0x900144001001f80a88066010002bc06280bc02d204e80b980f1020c04c4089012702e203940370170026c039806a802802cc05840af80fb01bc038007a8084010205280a0815d00b005800ad8159019e03ac07080e4019605b8039000c019a052c0a3016f02c403bc004816d008000fc02700a20148031c01e80d0⟩, ⟨0x110828814208603e81b40c202d,44,0x23200200b8806300fa01bc03c80f202e805bc065816e00b005740b0016200e403bc0758009001805b4066814b028c00a00b0815f01a0056c0ac80cf01f6037807000c7014801380420081014400fc01e8040⟩, ⟨0x1ca0c9050826410c07d03c01b40c202d,18,0x528121016603740a1807202ea010001e80de026602100408102014405840af80d4⟩, ⟨0x72835014208603e81b40c2018,53,0xa902a001d80aa006a022c035c08980c502d204e80118048021e041c02480f00246002c0ab0038007205d80ae000800b0057403e006302c001e40b100ef01d60024006000e01aa03ec06f0029018e01380420081014405840af80d402b605640678102⟩, ⟨0x35ea17007c83d81ca0d806482b41520a103e81b409a029,19,0x47409500db02a805100a80151026e02b801a007601f6037805100c9018c03a80778122⟩, ⟨0x35ebac8d4de79c2e00f907b03941b00c905081f40da02c,24,0x1e203d80a0810f028603cc06b80dd006e01d40bc01070062055801c003901bc031c07500ef02b805740b00122⟩, ⟨0x3941a80a104301f40da061,37,0xaf029c00f80ba804002f204880308129027805800620168019201dc03d007800f2005c00c801c003a05dc0ad808402b2057c04080cf01a8040809780fb01ea031805200a2⟩, ⟨0x1ac706a028410c07d03681840b202d,29,0x14e015e05d40598104001003b409c00090176027c050007c0032018c03e809d00f2058407d80f50142031c05200d30080027001f817a⟩, ⟨0x6a028410c07d03681840b202d,17,0x30001e00f001d80c400f601e000c801d00b6002407d00ee01a0057c0bd80be⟩, ⟨0x508218100058,4,0x1f004100410081⟩, ⟨0x7203501460a104301840b202c,14,0x61807b0216006400e81010012041c07680fc006c04100818039⟩, ⟨0x35014208603e81b40c2054,38,0x53810e02a404dc058014e00ee031005781240038007405e805f00ce002404f016001de04b404e00c900f401e003c80fb01ea031806380a40108057c068017e02f805e80be80a2⟩, ⟨0x1a80a104301f40da061,47,0x2c005e009e013a03140b3812e02d204e80240021009201600b0010f00880588018800b01de03ac0ab00090018003803e001902fe05980ad816102b2057c06780d002fc00e40be017a01aa03ec01480c7009c02100be80a2⟩, ⟨0x1b0b12403fc1f20f107283601700b705081f40da060,9,0x153029e045c0518130012c045007d80f5⟩, ⟨0x35014208603e81b40aa018,54,0xa200dd02a2002005780640048027c0c080bd00ea021c020003d007e011801c804700980098012802301260254029816102b6057c09d016202b203b807580890114022c04a000d0012003000700fb01bc00a407a80a1018e0290027008402fa02880698180⟩, ⟨0xf8072828410c07d03c01b40c0019,31,0xa806100a5008000b001c800f0098009801180ea00aa04e807600f702d2025406280c4013e035407d80de00520284051004e017e05840af80d4⟩, ⟨0xf907883941c20a104301f40e006d0300120072019,26,0x9805002260364058818100980378042017d0144053c09a014e016a02580b0815f01a803ec09800a4018e03dc07500ec⟩, ⟨0x4441f808003fc1f20e807283841b00b804402180ac048,6,0xb0007f00be045406c8102⟩, ⟨0x1f20f207883941c20a104301f40e006d0300158090019,38,0xb50023007a04e801c80cc011c06140c200ea01d803dc06f0029009c02100be80a202b605640678102029e04d00a700c7028805440aa0150016a02580b0815f01a803ec09800a4⟩, ⟨0xf1072835014208603e81c00da055,37,0x11d01b604a802f812902c000780b10094030c05500a2013402a005440a700b50260025807d80de018e02900420018002c02fc081016102be03500c1801a02fa02880c10180⟩, ⟨0x72835014208603e81c00da055,43,0x1d401e810d0086043001c804c00be0044013002302c003a802a0162027404b007600f702c802e805300b9011002f40c38029018e013800b016102be03500ad8159019e04080c1801a02fa02880c10180⟩, ⟨0x13283301800980430200098029,4,0x6401440350044⟩, ⟨0x13283201800980430200090029,4,0x6401800280044⟩, ⟨0x12e03e41e40ea07403941c20c005c028410c0800300130090029,13,0xdd031406240a201100226043c04800ea01d80378042017d⟩, ⟨0xa804b80f9075039414208604001e00d40600260120078019,22,0x11813a00a6022c0c580d100bc0040083803102b0023c014817d017e05840af80d402b605640678102⟩, ⟨0x3941a80a104301f40da055,29,0x230274014c04580eb01d8012c0750157031800e403b00400310060c0ad8159019e040801480a1009c034c0c0001a002c06080be80a2⟩, ⟨0x1c80e006002180c0040,8,0x2c202480af805600b605800b10094⟩, ⟨0x3fc1f20e4070030014208603e81b40c0019,24,0x560348026808702b200fc01680310072003c024804c0046063807d8029009c05f4051013a011605680ae0089⟩, ⟨0x3801a80a104301f40da055,41,0xad0070037005d809e007e04780928095010e024802f801e02c204100af80c101f203e007d018f02c0057009c00c402c40224045009401f6037806380840300005805f801a030405f4051018d⟩, ⟨0x37afa3f13283fc1f20f207403901c20d8064830017009804302000ac05501c00a4040019,18,0x738155023c04a00948111025a01fc0b10160000e0160003003202720110087812c⟩, ⟨0x6f5b6160e405482180aa019,2,0xd812e⟩, ⟨0x6c2f47e25c07e03e41c80e106c030013008604001e00c005602a8120040019,16,0x270015c0c88032032401780c50044020e00c40480156011c005405f80ea⟩, ⟨0x3e41a80a104301f40da055,68,0x8402c80a6814e00820118027804c016a00800090025004602cc0ae0128003e016002f815d0270000809d01600140032000f0162017602dc04e809c0006010001f810c0072064c07d80290142031c052004e0108034c0c000050030005805f801a030405f4051018d01ee03b008200fc02b6056407e816602c2057c07f0190⟩, ⟨0x1a80a104301f40da055,24,0x4c00e409d003f02d2015404d80c5032805840af80ea01fc03b007b8190031a00680c100d5005205f40510180⟩, ⟨0x14007203841a80a103e81b40c0054,18,0x1c803f004c027002c007902b6057c0ac80ea01fc03f407600f7005202880b0007a⟩, ⟨0xe006a02180c0054,6,0xaf80d000f2023004a007b⟩, ⟨0xd405082180fa06d,37,0x1840176031003480400028017001c8023004c058c02c007902b6057c0ac80ea032c03f807e800c01d803dc0cb813a02c005a003d007b00f006540c00029018e01380be80a2⟩, ⟨0x35ea140072838414208603e81b40c0041,24,0x30802ec06200690080005002e00390046009801480c7009c05f4051016102be035007b800c01d403b00b20163⟩, ⟨0x6ce44ba0ff07283841aa0d0060026010c07d03681800b2040,25,0x12b015802440a8814c010604980a401470176014403a0040007a043001c808402c2057c06a005802b605640678102⟩, ⟨0x35ea0f407283841aa0c0054829011808603e81b408002d,13,0x70020a049808e00ab00a2010001e80a402b605640678102⟩, ⟨0x1b0bd7ae8fc4b80e5070835416a0ad05081c00b2040,23,0x310085005202a803fc0a800a8010602ac05d80fb010804bc0990133020403dc0b20163020e055807500ec⟩, ⟨0x1af50a003941c20a104301f40da060,45,0x35008a04fc0360149024c047003a005100ec067001c019b022402340878044020e02400ab019a02b8016802c01990192058c07d80e0018c02900be80a2033004cc0b0815f01a8056c0ac80cf020403dc07500ec⟩, ⟨0xa003941c20a104301f40da060,41,0xaa005c02dc021802b03060100008800f0028043001c815a004600980ae005802ba05800b1019d01bc00a4027008402fa02880cc013302b60564067810202cc05840af80d401ee003007500ec⟩, ⟨0xdeb6a6c1fe0e507083601aa0a103e81b40c002d,24,0x12204ac0a600b6028e05440378070024c047005e00b800ea010001e80fb01c002900b3016102be05880b28169⟩, ⟨0x6f584b80f407603a01ca0e106a83401700ad04c02180e0059,25,0x6800be031407f80b1015002f005c00d5010804bc0990133020405980b0815f01a805800b1016502d2041c0ab00ea⟩, ⟨0x3941c20a104301f40da060,46,0x380105024c047003a807603400448046805d021e041c0480156007000e40cf816202b805940660059019405780b4813a033c035407d80e0018c0290042017d014406600b0815f01a8056c0ac80cf020403dc07500ec⟩, ⟨0x37ac10007283541800a104c02180f0048,12,0x1b0031403000cc02d2035407d80de02b605640678102⟩, ⟨0xa0030010004101e00a4040019,2,0x78023⟩, ⟨0x1ca0e105082180fa06d,37,0xe90210050c09380d80180046802a8050034604e80d101070062007404c00970134026403381a1001803b007a00f701f60378014804e010805f40510198020405840af80d4⟩, ⟨0x1ca0e006a83001420860350164080019,26,0x7400ce019a05140a1014301b6048808d00ef00a001540b10017003a0580029805801f60378042013202b605640678102⟩, ⟨0x1bd70a003941800a104301f40da019,42,0xc080460110060c04980890000007c001000300800110086003900620044009004b0008012400a004c0346009401181a5000200a405080c7009c02100be80a203300564067810202c2057c06a01a4⟩, ⟨0x12e89201ca0b7050826410c07d0368180082039,41,0x109029c00bc0578043006600900b9009f03020220049809501f600a407a80a1018e0290042017d014406600ac80cf020405840af80d4034805680ae015d02c00588077804c008001c801e8039⟩, ⟨0x7201ca0cd05082180f206102c8104072018,11,0x374004002400cc0378014808402c2057c06a0009⟩]
def os : List (Nat × Nat) := [(365,0x4420fc076028814208604001c00c806102600f005a019), (366,0x3b81cc07e03b01c00cd050827011604c), (367,0x6b23536221075828410c04c), (368,0x4420d5062828814208603e81b40c202d), (369,0xd85e90342622107903a81c80d8060028813209304402000fa06402080f0040018), (370,0xd9c89741f008003e810406a020), (371,0x342614007c03b01d00d805e02d01480a1049821810007d03080f005a018), (372,0x22106a828814208603e81b40c202d), (373,0x110828814208603e81b40c202d), (374,0x1ca0c9050826410c07d03c01b40c202d), (375,0x72835014208603e81b40c2018), (376,0x35ea17007c83d81ca0d806482b41520a103e81b409a029), (377,0x35ebac8d4de79c2e00f907b03941b00c905081f40da02c), (378,0x3941a80a104301f40da061), (379,0x1ac706a028410c07d03681840b202d), (380,0x6a028410c07d03681840b202d), (381,0x508218100058), (382,0x7203501460a104301840b202c), (383,0x35014208603e81b40c2054), (384,0x1a80a104301f40da061), (385,0x1b0b12403fc1f20f107283601700b705081f40da060), (386,0x35014208603e81b40aa018), (387,0xf8072828410c07d03c01b40c0019), (388,0xf907883941c20a104301f40e006d0300120072019), (389,0x4441f808003fc1f20e807283841b00b804402180ac048), (390,0x1f20f207883941c20a104301f40e006d0300158090019), (391,0xf1072835014208603e81c00da055), (392,0x72835014208603e81c00da055), (393,0x13283301800980430200098029), (394,0x13283201800980430200090029), (395,0x12e03e41e40ea07403941c20c005c028410c0800300130090029), (396,0xa804b80f9075039414208604001e00d40600260120078019), (397,0x3941a80a104301f40da055), (398,0x1c80e006002180c0040), (399,0x3fc1f20e4070030014208603e81b40c0019), (400,0x3801a80a104301f40da055), (401,0x37afa3f13283fc1f20f207403901c20d8064830017009804302000ac05501c00a4040019), (402,0x6f5b6160e405482180aa019), (403,0x6c2f47e25c07e03e41c80e106c030013008604001e00c005602a8120040019), (404,0x3e41a80a104301f40da055), (405,0x1a80a104301f40da055), (406,0x14007203841a80a103e81b40c0054), (407,0xe006a02180c0054), (408,0xd405082180fa06d), (409,0x35ea140072838414208603e81b40c0041), (410,0x6ce44ba0ff07283841aa0d0060026010c07d03681800b2040), (411,0x35ea0f407283841aa0c0054829011808603e81b408002d), (412,0x1b0bd7ae8fc4b80e5070835416a0ad05081c00b2040), (413,0x1af50a003941c20a104301f40da060), (414,0xa003941c20a104301f40da060), (415,0xdeb6a6c1fe0e507083601aa0a103e81b40c002d), (416,0x6f584b80f407603a01ca0e106a83401700ad04c02180e0059), (417,0x3941c20a104301f40da060), (418,0x37ac10007283541800a104c02180f0048), (419,0xa0030010004101e00a4040019), (420,0x1ca0e105082180fa06d), (421,0x1ca0e006a83001420860350164080019), (422,0x1bd70a003941800a104301f40da019), (423,0x12e89201ca0b7050826410c07d0368180082039), (424,0x7201ca0cd05082180f206102c8104072018)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 365 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x3a81d34e7a7283889c2cdee6f13769b94dc267431a9840bac5cb2e216f0b5c5ad2d61690a024f726892f89724b825092588fc4511f28f307863bd1de0eec7743b91d48e9c7263901c70df06e23511a80c0c60230017e0b6454228e13508b041820a0a083d01aa0a3 else (if page<2 then 0x66ab351996cc565f32f5978cb965a2f29750b9e5c9ae31714b7e5beadf16f6b775bb2d6d660b08581ac095e6af0577ab8557eabc55caadd45c9f24f0a7813be9de4c7a63530e9844b5a5a92c495a4aba4e924c92448ca4412108cc45ca2b512686f4359ee8f6c752 else 0x7d8be55eccf657b13d85ec0f597ac3d59ea0f4b79ebcd5e5ef2e791bc4de1ef0e784bc21e02eff77dbb75dacebc75dbae9d5aea57503919c7ae3c71ab7f5bf8def6f736d9b62db06d7b6a9b50d9f6ceb671b2cd946a53525a90d3c6943469a22d09683b3a99d2cd9)) else (if page<4 then 0x993cc8263f31e98b4c52627312988cc3e6112cc964cb1a5852a9940ca024fd27d93e49c24c926392147f23dd1e38eec75a3ab1888b3c52a27b13989a44ce25f12c893c41606b030817408a04101a80cc05602700e7ff3fadfd4fe77f33f91f9efce7e0bf01f7afb5 else (if page<5 then 0xb7edb82db96b5b4e592abef5d3ae8d6e6b4d59bacc5656b29593ac8d63eb1d588abbd5a6acd563aadd4aea2d515a8a544ea25504a7a53ba9cd4dca6dd3529a34d0a3fd1f28e3464a28513288d443a1ed0ea7f73f79e7cf0e7833bf9da4e1a6c534e9a4cd2267132b else 0x18fac7c63d2f977cabe45f1af897c3be15f02f7f7bebdedef2f777b8bdbdedaf6b7a9bd25e8ef3779abccde32f15789bc45e1ef0d772bb25d52e8d745ba25d0ae75739b9b5cd6e33710))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 42, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6092 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 362) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6092 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6092) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg362 : ∀ k : Fin 3, 6334 ≤ seedRef (362+k.val) ∧ seedRef (362+k.val) < 6395 ∧ seedMask (362+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (362+k.val)-6334) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 362 ≤ i) (hi : i < 365) : 6334 ≤ seedRef (i) ∧ seedRef (i) < 6395 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-6334) := by
  have h := origin5Pg362 ⟨i-362,by omega⟩
  rw [show 362+(i-362)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6334 ≤ i) (hi : i < 6395) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh5) (i-6334) := by
  simpa only [show 6334+(i-6334)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt5 (i-6334) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6395, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State5) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs362 : i < 362
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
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
theorem osLen : os.length = 60 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh6) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 60, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<60) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<60) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State6]
  by_cases h : i<6395
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6395 < 60 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6395) hj
    change Sat f (wantedMask (i-6395))
    rw [q]
    exact outGood f good _ hj
