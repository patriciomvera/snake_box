import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x49802800c004, 0x10e004, 0x1a806402a005, 0x2a806402a005, 0x1680a404a005, 0x2a813408a005, 0x8b02580ac03600f005c024006, 0xad810c006, 0x8c026007002000c8058028008, 0x8c02600b002000c8058028008, 0x8c02600b003800c8058028008, 0x8c02600b00380100064028008, 0x9402a00d003801800a4048008, 0xae811400a, 0xa601b00b8050026812808800c, 0xa603300b8050026812808800c, 0xa603300d805c026812808800c, 0xa603300d805c028013409400c, 0x9702b80dc03001780a804c00e, 0x9702b80dc03e01800bc05400e, 0xa701b80bc050027812808c00e, 0x8a02500a803400e006002a012, 0xb08124012, 0x9a02d00e803c01c00d4048014, 0xaa03500e805c02c01540a4014, 0x5a81d406a015, 0xcc03601700a004c8258110018, 0x492018, 0x3c80e4052019, 0x3c80e406a019, 0x3c8104072019, 0x3c81640aa019, 0x3c81640ae019, 0xb3013801c, 0xb3813c01e, 0xa0030010004101e00e0060020, 0xb48144022, 0x5681b405a025, 0x3380bc052027, 0x1c80dc052027, 0x3380dc05e027, 0xb60150028, 0x3c80e406a029, 0x3c80e406e029, 0x3c8104072029, 0x5681b405a02b, 0x4ba02c, 0x2080f406a02d, 0x5681b407a02d, 0x3881b409a02d, 0x5e82b415602d, 0xd703b817c0b005782a811c02e, 0x4be02e, 0x3881bc0ce02f, 0xb803c00e206e03601a00a0030, 0xb803c010007103601a00a0030, 0xb803c010007103701a00a0030, 0xb803c010007103701b00d0030, 0xba03d00f807503901900a8034, 0xda03d01780b805a8290128034, 0x4ca034, 0x3c8104072035, 0x3c81d40aa035, 0xdb03d817c0b805b829812c036, 0xbc03e010007903b01a00b0038, 0xbc03e010007903b01d00d0038, 0x4081e40ea039, 0xba817403a, 0xe0030417c0bc05c02c0140040, 0xe004001820be05c02c0140040, 0xe004001820be05e02c0140040, 0x4081c40c2041, 0x4081e40e2041, 0xa203100c8054026012008a042, 0xbc8184042, 0xa703380dc05e028013c094046, 0xab03580ec05e02c015c0a4046, 0x33815c09e047, 0xe403601a00c90630310110048, 0xe503a81b40ce065830811404a, 0xe603b01a00cd065031011804c, 0xe603b01b80d0066831011804c, 0x4fa04c, 0xe703b81bc0d0067831811c04e, 0xbf819c04e, 0x4fe04e, 0x3881bc0ce04f, 0xb0038010006102f01700b0050, 0xc101a8054, 0x3c81640ae055, 0x3c81840b2055, 0xeb03781b00d7069031812c056, 0x3c81840b2057, 0x3c81dc0ce057, 0xf003841bc0dc06c0340140060, 0xf004001c20de06c0340140060, 0x4081e40e2061, 0xa401c2061, 0xc581cc066, 0xc681d406a, 0xc881e4072, 0x5b827c12e087, 0x5b82bc14e087, 0x74832418e089, 0xd603b01780b005682a814808c, 0x5a8274132095, 0x5b827c132097, 0x492098, 0x6082e416a099, 0x708364192099, 0x6082f415a09d, 0x70837419a09d, 0x7f82fc15e09f, 0x7f82fc16e09f, 0x7f837c19e09f, 0x4b20a8, 0x7483941920a9, 0x4ba0ac, 0x6082f416a0ad, 0x7e82f416a0ad, 0x4be0ae, 0x6082fc16e0af, 0x7f82fc16e0af, 0x7f830417e0af, 0x7f83bc19e0af, 0x4ca0b4, 0x7f830417e0b7, 0x6b833c1920c7, 0x7483641920c7, 0x7483641a20c9, 0x7083641aa0c9, 0x7083641ae0c9, 0x7883a41ca0c9, 0x7c83a41ca0c9, 0x4fa0cc, 0x7083741aa0cd, 0x4fe0ce, 0x7f83841be0cf, 0x7f83841be0d7, 0x5420f0, 0x408115, 0x42c117, 0x37ae119, 0x408129, 0x410129, 0x414129, 0x41c129, 0x37ae129, 0x37ae12f, 0x37ae135, 0x37ae141, 0x40c145, 0x430145, 0x37ae14d, 0x40414f, 0x37ae14f, 0x37ae155, 0x37ae157, 0x418161, 0x420161, 0x37ae161, 0x418171, 0x41c171, 0x37ae171, 0x40c175, 0x420179, 0x37ae179, 0x444199, 0x4341ab, 0x43c1ad, 0x4341af, 0x43c1b5, 0x4341b7, 0x4381c1, 0x4401c1, 0x4481c1, 0x4501c1, 0x4581c1, 0x45c1c1, 0x4441c9, 0x4601c9, 0x4341cb, 0x4381cd, 0x43c1cd, 0x4601cd, 0x4341cf, 0x4601cf, 0x4341d3, 0x4341d7, 0x4381e1, 0x4401e1, 0x4501e1, 0x4601e1, 0x40a203, 0x412207, 0x41a20b, 0x42220f, 0x432217, 0x43a21b, 0x44221f, 0x44a223, 0x452227, 0x45a22b, 0x46222f, 0x15009f84f826412f09744b0248, 0x522258, 0x35b9ac7, 0x3615af5, 0x37adbc1, 0xe005, 0x46005, 0x86005, 0x86007, 0x114012005, 0x64012005, 0xa4012005, 0x112009, 0xb401a005, 0x1e009, 0x4200f, 0xa200f, 0xa2009, 0xa2021, 0x142021, 0xb601d, 0xb601f, 0xb6013, 0xb600b, 0xb603b, 0x184042019, 0x184082021, 0xc405a029, 0x1c406202d, 0x1c40a204f, 0x1c40a204d, 0x1c40c2051, 0xba05b, 0xbe05b, 0xb6053, 0xb604b, 0xce043, 0xce023, 0x1ca065, 0x1dc0de067, 0x1bc0ce047, 0x1bc0ce027, 0xfa05b, 0xfe05b, 0xe605b, 0xd605b, 0x324112087, 0x324132089, 0x11e08b, 0x19608b, 0x2b413a08d, 0x33415a08d, 0x27c11e087, 0x2bc11e087, 0x33c11e087, 0x33c13e08f, 0x33c15e08f, 0x13e09d, 0x13a093, 0x13a08b, 0x17609d, 0x13e093, 0x13e08b, 0x30414209f, 0x38414209f, 0x30414209d, 0x304142099, 0x384142099, 0x3841820a1, 0x3041620ad, 0x34419e0c9, 0x34419a0c9, 0x3841a20c9, 0x1ce0e5, 0x1d60e5, 0x1e60e5, 0x1ca0c3, 0x1ca0a3, 0x3b41d20e5, 0x3d41d20e5, 0x3a41ca0c5, 0x3a41ca0a5, 0x1fe0fd, 0x1fa0bb, 0x1fe0bb, 0x3fc1ee0df, 0x3fc1de0bf, 0x12e017, 0x14e027, 0x172039, 0x17a03d, 0x17e03f, 0x18e047, 0x192049, 0x1b2059, 0x1b605b, 0x1d2069, 0x1de06f, 0x202081, 0x6e436c6323, 0x6f041fc07e, 0x198e1618aec56e004, 0x69c34862eb, 0x35edacb, 0x6bdb592305, 0xd656a7419804c, 0x6b2b4e22f3, 0x66f331e2cf, 0x66f331e2cd, 0x679b3722d3, 0xcf466e45b22d3, 0x67a33762d3, 0xd0b66ec5b22d3, 0x685b37a2d3, 0x34259e7, 0xd0a679c15c02e, 0x34299e9, 0xd0b67a415c02e, 0x347da13, 0x3481a15, 0x3485a17, 0x69bb4822eb, 0x3539a71, 0x6a734de2f3, 0x358da9b, 0x6b235362ff, 0x3591a9d, 0x6b2b53a2ff, 0xd646a6c19804c, 0x35e9ac9, 0xd7b6b241ac056, 0x6bd358e305, 0x3611add, 0x3645af7, 0x3669b09, 0x6cdb612315, 0x366db0b, 0x6d9366e31b, 0xdb26cd4636317, 0xdb36cdc636317, 0x6e4b6ca323, 0x1b92db18c8c1e0070, 0x6e536ce323, 0x1b94db28c8c1e0070, 0x37adb9107f03e00fc078, 0xde06e4c1f0078, 0x10d031814c096047022010e006, 0x8901a00b00500238118088, 0x8981a00b00500238118088, 0x8a81a00b00500238118088, 0x8b81a00b00500238118088, 0x10d037817c0a004f825811c01e, 0x117037817c0a004f825811c01e, 0x81808802400a0030010005, 0x6f5c08802400a0030010005, 0x8080e406a0330190084022, 0xd20684c168034, 0xd216854168034, 0x1b9307e03e00f8078, 0x37adb9107f03f00fc07c, 0x3781b9107e03e00f8078, 0xd20684c16c036, 0x1a6ed1f8bac180040, 0x1a70d208bac180040, 0x5a4043, 0xc58628043, 0xa804b8258, 0x6e4c1f806c02d814009a044, 0x21a061028813e086, 0x12c07002000c105f02e01600a0, 0x2580e004001820be05a82c015a0a0, 0x1aa07f82b81560a2, 0x6bd464631b07e03801b4060, 0x198c049022810c05b, 0x66e859e2cd, 0x6630130018, 0x1bd7cc603841420500180038018005, 0x12c04a00d00300148098048008, 0x9601620af, 0x116043, 0xdb16c240d4064, 0xcdd663403c01c, 0x6cdc17605b, 0x372a05b, 0x6c8c0c805b, 0x1b64cc68c6c0ce05b, 0x1d207903501a60c2, 0x337005b, 0xc586282f2, 0x6f5b72605b, 0x37ada9a166816c084022, 0x1bc0db28c8c1f00f007001840b6009, 0x2c00e003c81840b6009, 0x5801c0079030816c0a0020, 0x6a685d605b, 0xbf829c0ce033816c0a000e, 0xd7a6b7731830407e83b01a00cf066832418808c03c81840b204c, 0x37ae0c403301900b6054026012004802200a0030010005, 0xd370b645a605b, 0xde06e4b591a6ecf3e6e82e00e9072832417006102d80d8052027, 0x1b6407282ec0b6004, 0xcdd0078038004, 0xdebef0366c0e907283240c205b, 0x1b35cf466ec2c012807e03e01ca0a803401840b602d]
def ts : List Step := [⟨0x1a9c17585802500fc07c0394150068030816c05a004,35,0x4140110021026e04e00988016001a04f4003800002fe05c006a004a028e05140a18140032e0654000811801c0038407100e3028804c80a3015202a003380a4018e⟩, ⟨0x6f5f66ba4007e03e01e00e5070031013a06803301840b604801c80b4052005,53,0x15032201a4018805a02f605a001b8057003800a803000eb02d402300ad8158018205580b3806201e4045407100ec01da03d80c1806401f0045c03180f9022c028005180d301b204f809c818701ae039c0020181027605000a1802401a4046407080e0⟩, ⟨0x1a6ed09e6305d60f405f02c015a0a404e81e4072029,17,0xc7015602b801d804400d2043803b016e02f605a0016001c005405140a10125⟩, ⟨0x1bd7d6403fc1d20e506482740c205b,93,0xc902c002c0089804400dc04340a6016e0062011c01b003801d605640b5019a00f404040bf013f004c03d40cc80fa02f203f808381060252047008d811d00ea03d803200f8022e018406680a302a406000a800ce0290063807c80f20284060409d814002860384070012502da009c006017d0008039c06b8029032405140a3804a01a6046009f0139004803480cc00430240039008f00a001260528017017201160210039808500e804b008c8187⟩, ⟨0x6e4b6c7ac8d4de9bb3ce32318d8bac4b017007803981920be05c027c11c0880340184052027,36,0x19402c40b0804501fe044c085814c02dc05f80188047025c04fc01b0038004c03d403100eb02ac05640ac007502a405400670148028404f80a1814501ce00b80b9008b⟩, ⟨0x6f5f66c0e907283240c205b,96,0x24200fc0b180ac018c02b40220111021c01d80b7017b02d000b000e002a02d40670032810001f405e4038810a021200880bd0021033605b40920027024a06040be800c0276001007380d7028000a40a181420324051409f01470272012801200d301a406600c00150019c05200c700430240047809801960146028004980f2022a046008c812c010a00b803a817201160210039807401c0038407200f601ee061c03200f8022e018c07c8116029405340678154⟩, ⟨0xd37684f37598c07f83a41ca0c903c816c072029,63,0x33003c00860110019807f807202bc05840b180800102040000d017400d40088053817a019403200630021016202bc056819a008801f8088810e01f601d80b7017b003605a001e016d00580070015002b024a046008c811b023a01d40b9008b010801cc03a014500860480072014201a2065407000e1⟩, ⟨0x6cd81fe0e907283240c205b,107,0x6403e8165019800e802480520068010402a801b006200d4079805600b4039401b803800ae063405280a1013c029004b80c4018603080490091012000300cf000401ae03640ca813b028004f80148143027206480a28024028e0614078806001d603a00b6018802e201880ac812f02ac054c0c0015202a003380a4018e0086048008f012901e4045408c812c0238046c042802e02e4022c04200e001c2039007600ed01ec061c03180f9022c0184066807300e805280a680cf02a803400ac0189033a019007c0117⟩, ⟨0x35e9a9bcc604a41fa0f007603801920c405681e40e206803381840b602d,27,0x64007f81120298063c01880db006e015c0c680a1013c026806180c10122023c07600ed02920534067014f029003a00758060⟩, ⟨0x6cd85d60e907283240c205b,108,0xd4006801100a7025405e80640057004202bc04f819a00880310088810e01f601dc0510079027e05b80bd8168032605b4013002c003800a8015812502fa00300d0000401ae065409d8142028004f80148143027206480a28024028e0614078806001d603a00ae016b031001880ac812f02ac054c0c0015202a003380a4018e01e4045408c812c0234047008d811d010a00b803a81720116021007000e101d803b407b00f7030e018c07c811600c20334039807402940534067815401a005600c4819d00c803e008b819f⟩, ⟨0x366c0e907283240c205b,28,0x19c05400a40180031404bc06980d202d600840ca011f0210010c0d0819f02b006240ce80f201c0039007b00f701f2019007c0117⟩, ⟨0xde06d975eda161918bcc5a60f807803241880a8034019c0c205b,64,0x168032c0270162020801fc07f8113031e053807d8135029605280bd817e028e06040a08192027804e8014817d0062009401a80f500b804a807280df01b600dc01c0057031a01800ae818b025201d407000e101d803b40c3813300c20334074002e02e4022c03980eb02b6060c049809b0140028c0c48158⟩, ⟨0xe907283240c205b,106,0x5880ca00880584082007b00ec03fc089818f00d803ec0b78135029605ec0bf0143028e06040a0814000fa064809e013a019800a4029017d0068015400d8031004a00d402b00f501cc039406f80db006e00e00c6818c00c005a808f01300346051009901360048012805180a00136024c07880f001d603a00c4804300c4056c0ac018202ae05540d10061022a046008c812c02380214066802e00ea05c8045808400e601d007000e101c803d807b818700c603e408b015a0306019007c0117026605440c200f2⟩, ⟨0x6bdb592156076038419e0cd064831016009904702300f207602f0148098046,20,0x98016402c014e010e01fc028804e017002cc06580c802c4057c036810f01f604a409a0114⟩, ⟨0xd7b6a7742d9e9cc609602f01700ab03fc1f00f007603841920c404001e40e206803381780a4050,46,0x6300b9016c014c028807f010e053802c0020003e010000e803c019805ec03581a501fe05f80820089026a01480a0803400a8015401880f4006a03cc02b012d006e00e003a80e8005c05c8045814b026604d00a50114⟩, ⟨0x1af6d6483b81d80e106f033c19a0c9062023811807902c8138098019,13,0xc6017202d8029805100fe021c0a700580040007c09a0114⟩, ⟨0x19ba182073c2300ff07603841bc0d0066831015e09804702300b60580260080032008,21,0x12302c801c008600090044000c0bd00580042021c0378051016c032c06300ba0172065407000e1⟩, ⟨0x6bdb5939ba0ab04601fe0ec070833c19a0c906202bc13008c03c819c0b604e0260080032008,15,0x13002e814e00fe04a002981a8034e01f008200ed01dc04d008a0089⟩, ⟨0x1bd7d64e85b3d39ba12c03fc1e00ec070833c19a0c9062026010007903881a00ce06402d8138098024010006401c008,46,0x4680c5000c026001401230092008000f801200100598005802d0004007401c803c006a03300a08078035201ac09480e202a20610074008e0128027405180f001a203640ca80e001c200b8029005501fe01d40b9008b⟩, ⟨0xcdd033c11e05b,11,0x840bd0106004405e4081810201f8060407080e0⟩, ⟨0x35edac90ab03b01c20cf06683241880b004c823811807903381780a404c,14,0x2e814e034a01fc094004e016603200af8129022803ec087806d⟩, ⟨0xdebeb274e19e9cdd09601fe0f0076038419e0cd064831010007903881a00ce06402d8138098024010006401c008,32,0x6000e40118035003c05040b7817e022206b00d500ed01dc05440c200e8005c025804e80a3028804c8021812001c8050c0a000ff00ea05c804581ab⟩, ⟨0x37afa9dd3867a737425807f83e01e00ec070832418808003c81c40d0067032016c048008,50,0x11802f007a00f0066007802de05f808881ac02f6006c0d681ab01fe015002a813500a403a407500de01b8069803a80ed01dc03a001701720116025804e80a3014c05100990043024003900c080e101c0050c0a0014a029604cc0a88184⟩, ⟨0xd7b6b273742a012c055823010007f83b01c20cf06683241880c103c819c0c005b0270130040008,35,0x2c806581760180048802f81a70254002c001001d00fa00f006600780352065408a011000a40224035817b035806ac08880ff00ea05c807700ed030203840700055⟩, ⟨0x685b3d227e13e096049017009704001fe0f0076030415c0a40510280118071034019c0a000e,25,0x6802ee02a405400c7018c02b80568176024e004c0168076006c01f401a80cc028201e0074002e022201d40b9008b⟩, ⟨0xe083b81d20de068033c1920b0050023811804e,8,0xce014c0b000b90192031805800ad⟩, ⟨0x35edac9d2167a73742580b8055826812e08c04001fe0f007603a41c20cf06683241880c105202880f207103381800b604e0260100048008,53,0xb8019601440b2008700440160091817a007c00280108017000401b8093012502d201180ba81760362069c03d807c0360037806d81af00aa04b00a20140032a04d008a011000a40224035817b035806ac08880ff00ea05c804580ee01da060407080e0⟩, ⟨0x3b01c20de06a83341920c405002300c004c,8,0x18e02f805b805e00a202080438114⟩, ⟨0x21a07283781b00d706a031812c056,6,0x2d8186017802ec08b8118⟩, ⟨0xdb2eb273d39ba07f83a41ca0cf066832410206702d8130048008,91,0x2f4063005f0368020c0a7004d0250005009180db0014002c02100180006007c02c01b300ac03a40d9017b035806ac04481190234047008e80ec01da03b8077808e0128025404d809c013a028c0c481320302065407000e1026804500970111022005bc024016a02b0021407b015b0306050c0a00136009403c008c013302a206100790043024003900bc014d023c069003180f9022c019007c0117025603fc03a8172011602100398074⟩, ⟨0x1b65d4ee7a73740ff074839419206702d8130048008,72,0x9e03f402800b7016a031c06300be017a017c0450083029c0134025805601d201500da80ff026a01d40b9008b01da03bc04d814b022804b8088016f009006b80c4807300e8047008d012c02d4056004280f602b602100c18143028004d802500f0023004cc0a8818401e4010c09000e402f005340a5011e0348018c07c811600c803e008b812b⟩, ⟨0xdb2ea773d39ba07f83a41ca0c9033816c048008,89,0xaa0066031801900bd008c01780d88082010e01ec0d5808900b0050402a00ff000a00d402b012d002205cc01b003101d406d8088011102de012009701ae0258046808e007501d803bc0b5008501ec03a00ad81830132028c0c48158028804c809b004a01e00460021812001c8050c0a000d9032a0380070802e02e4022c042007300e8052c099813402a20610079011402f005340a5011e0348018c07c811600c803e008b812b⟩, ⟨0x1bd7d7b6a774e19e9cdd09601fe0f807803b01c20c906201e40e206803381800b6009,52,0x26a003c07f8160019202fc088805f02de01b4024012e035602240bd81a602f8063c06b00d501ba036806c007501d803b407700ef01d0026404d809d014602980a201320086048007201810286050006c819501c0038401701720116052c0998114⟩, ⟨0x1acad4e853019806c02e012808800c,2,0x80135⟩, ⟨0x5300e206c02d813408800c,4,0x1c03a807600ef⟩, ⟨0x35eda9dd3867a737426412c05e02e015607f83e01e00ec07083341920c403c81c40d8068033816c0a004c,36,0xd606b00d580cc022200d002a005502de00d402b0048006c069807680ee01d000b80a2013200860480072018101c203800a181400294052c09980ff00ea05c80458052⟩, ⟨0x35edac9d3869073742a012c05582300ff076038419e0cd0648310102079038819c0c005b0270130040008,7,0x5bc0d78048025c010c09000e4⟩]
def os : List (Nat × Nat) := [(408,0x1a9c17585802500fc07c0394150068030816c05a004), (409,0x6f5f66ba4007e03e01e00e5070031013a06803301840b604801c80b4052005), (410,0x1a6ed09e6305d60f405f02c015a0a404e81e4072029), (411,0x1bd7d6403fc1d20e506482740c205b), (412,0x6e4b6c7ac8d4de9bb3ce32318d8bac4b017007803981920be05c027c11c0880340184052027), (413,0x6f5f66c0e907283240c205b), (414,0xd37684f37598c07f83a41ca0c903c816c072029), (415,0x6cd81fe0e907283240c205b), (416,0x35e9a9bcc604a41fa0f007603801920c405681e40e206803381840b602d), (417,0x6cd85d60e907283240c205b), (418,0x366c0e907283240c205b), (419,0xde06d975eda161918bcc5a60f807803241880a8034019c0c205b), (420,0xe907283240c205b), (421,0x6bdb592156076038419e0cd064831016009904702300f207602f0148098046), (422,0xd7b6a7742d9e9cc609602f01700ab03fc1f00f007603841920c404001e40e206803381780a4050), (423,0x1af6d6483b81d80e106f033c19a0c9062023811807902c8138098019), (424,0x19ba182073c2300ff07603841bc0d0066831015e09804702300b60580260080032008), (425,0x6bdb5939ba0ab04601fe0ec070833c19a0c906202bc13008c03c819c0b604e0260080032008), (426,0x1bd7d64e85b3d39ba12c03fc1e00ec070833c19a0c9062026010007903881a00ce06402d8138098024010006401c008), (427,0xcdd033c11e05b), (428,0x35edac90ab03b01c20cf06683241880b004c823811807903381780a404c), (429,0xdebeb274e19e9cdd09601fe0f0076038419e0cd064831010007903881a00ce06402d8138098024010006401c008), (430,0x37afa9dd3867a737425807f83e01e00ec070832418808003c81c40d0067032016c048008), (431,0xd7b6b273742a012c055823010007f83b01c20cf06683241880c103c819c0c005b0270130040008), (432,0x685b3d227e13e096049017009704001fe0f0076030415c0a40510280118071034019c0a000e), (433,0xe083b81d20de068033c1920b0050023811804e), (434,0x35edac9d2167a73742580b8055826812e08c04001fe0f007603a41c20cf06683241880c105202880f207103381800b604e0260100048008), (435,0x3b01c20de06a83341920c405002300c004c), (436,0x21a07283781b00d706a031812c056), (437,0xdb2eb273d39ba07f83a41ca0cf066832410206702d8130048008), (438,0x1b65d4ee7a73740ff074839419206702d8130048008), (439,0xdb2ea773d39ba07f83a41ca0c9033816c048008), (440,0x1bd7d7b6a774e19e9cdd09601fe0f807803b01c20c906201e40e206803381800b6009), (441,0x1acad4e853019806c02e012808800c), (442,0x5300e206c02d813408800c), (443,0x35eda9dd3867a737426412c05e02e015607f83e01e00ec07083341920c403c81c40d8068033816c0a004c), (444,0x35edac9d3869073742a012c05582300ff076038419e0cd0648310102079038819c0c005b0270130040008)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 408 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x1d18e2470637e1bd0dd06c43601af8d7869e3471a20cdc6523271920c846202f01778bb45ce2cc1618b04552284131894c47a1fb0fc87c03da1ea0f1878032c1710b585842b610308104001be0dd06d83681960a504f827813a09c03f01d40dc06503081800ae049 else (if page<2 then 0x3ef1e64f0e77e3bd9de8ef27783b81dbcedc7623ad1c80e347183889c2cde66eb3721b18d4e65e32d98f0c6c5cf2ce961cab45472a094fca044ff27b13b89d64e926112c49544a9253123891448823e11988ac443221105c82a4052008ff47f83fa1e98f3876e3b5 else 0x558aabd55ca965452a19502a8053e29ed4eaa74538a9894c2a6052fa9794baa46520a8c945aa264fc26b13529994cba6513269694b325952a094949d24d126691848a24491e48e546823351988cb465229113a892435a0c502080c4032010ffa7fc3fc1fd8fe87e4)) else (if page<5 then (if page<4 then 0x72ab94dca4e50726b92dc38e1a70c3851c0ae04701b7c9bd6dea6f13785bc0ddf6ef376dbb0dc96e3b6fdb7cda16d03679b38d986c6b629b10d816bfb5f9ae0d6a6b2b591aa2d466a13505a7cd3b68c343d652b18589ac49622b10587ac3961ab0b5852c25610ab3 else 0x86cc3621ad0d4869c34219f0c586140ce0390098044005fdefb77d7bd95ec0f5e7adbd69eaaf547a8bd41e9ef4b7a43c21e0aef07763ba1d9eece766bb31d82ec075fbaf9d7aeb6759bac1d44e9974c3a5dd2ae9374939d9ceae7373939c5ce0e5b72d3961caee56) else (if page<6 then 0x94349ca4d726993449964bf2569284936495242920c90246122d9114886435211908483e4052018eb46ca35b1778b945962c91638b1452625f12c894449a2491228904472235111887c43a217108883441620910087fc3fa1f70fa87c43de1e10e887243821bb0dc else 0x9b7cdba6db36c9b54da26c935e9ad4d5e6ad3559aa4cf662130d9844bce5af2d39694b4655b29b))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 3390 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 3390 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 3390 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 17, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 3390 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 209) : 0 ≤ seedRef (i) ∧ seedRef (i) < 3390 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (i)-0) := by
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
    · have h := origin0Pg192 ⟨i-192,by omega⟩
      rw [show 192+(i-192)=i by omega] at h
      exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 3390) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg209 : ∀ k : Fin 64, 3390 ≤ seedRef (209+k.val) ∧ seedRef (209+k.val) < 3790 ∧ seedMask (209+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (209+k.val)-3390) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg273 : ∀ k : Fin 11, 3390 ≤ seedRef (273+k.val) ∧ seedRef (273+k.val) < 3790 ∧ seedMask (273+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (273+k.val)-3390) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 209 ≤ i) (hi : i < 284) : 3390 ≤ seedRef (i) ∧ seedRef (i) < 3790 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-3390) := by
  by_cases hh273 : i<273
  · have h := origin1Pg209 ⟨i-209,by omega⟩
    rw [show 209+(i-209)=i by omega] at h
    exact h
  · have h := origin1Pg273 ⟨i-273,by omega⟩
    rw [show 273+(i-273)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 3390 ≤ i) (hi : i < 3790) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (i-3390) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 3390+(i-3390)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt1 (i-3390) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg284 : ∀ k : Fin 27, 3790 ≤ seedRef (284+k.val) ∧ seedRef (284+k.val) < 4190 ∧ seedMask (284+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (284+k.val)-3790) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 284 ≤ i) (hi : i < 311) : 3790 ≤ seedRef (i) ∧ seedRef (i) < 4190 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-3790) := by
  have h := origin2Pg284 ⟨i-284,by omega⟩
  rw [show 284+(i-284)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 3790 ≤ i) (hi : i < 4190) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (i-3790) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 3790+(i-3790)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt2 (i-3790) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg311 : ∀ k : Fin 49, 4190 ≤ seedRef (311+k.val) ∧ seedRef (311+k.val) < 4590 ∧ seedMask (311+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (311+k.val)-4190) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 311 ≤ i) (hi : i < 360) : 4190 ≤ seedRef (i) ∧ seedRef (i) < 4590 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-4190) := by
  have h := origin3Pg311 ⟨i-311,by omega⟩
  rw [show 311+(i-311)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4190 ≤ i) (hi : i < 4590) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (i-4190) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 4190+(i-4190)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt3 (i-4190) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg360 : ∀ k : Fin 30, 4590 ≤ seedRef (360+k.val) ∧ seedRef (360+k.val) < 4839 ∧ seedMask (360+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (360+k.val)-4590) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 360 ≤ i) (hi : i < 390) : 4590 ≤ seedRef (i) ∧ seedRef (i) < 4839 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-4590) := by
  have h := origin4Pg360 ⟨i-360,by omega⟩
  rw [show 360+(i-360)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4590 ≤ i) (hi : i < 4839) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (i-4590) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 4590+(i-4590)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt4 (i-4590) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg390 : ∀ k : Fin 18, 4839 ≤ seedRef (390+k.val) ∧ seedRef (390+k.val) < 4976 ∧ seedMask (390+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (390+k.val)-4839) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 390 ≤ i) (hi : i < 408) : 4839 ≤ seedRef (i) ∧ seedRef (i) < 4976 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-4839) := by
  have h := origin5Pg390 ⟨i-390,by omega⟩
  rw [show 390+(i-390)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4839 ≤ i) (hi : i < 4976) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (i-4839) := by
  simpa only [show 4839+(i-4839)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt5 (i-4839) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4976, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State5) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs311 : i < 311
  · by_cases hs209 : i < 209
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs284 : i < 284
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
  · by_cases hs360 : i < 360
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs390 : i < 390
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
theorem osLen : os.length = 37 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 37, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State6]
  by_cases h : i<4976
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4976 < 37 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4976) hj
    change Sat f (wantedMask (i-4976))
    rw [q]
    exact outGood f good _ hj
