import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x82408802400a0030010006, 0x6f5c08802400a0030010006, 0x1a806402a006, 0x13405a01d007803801a80b4032006, 0x1a80b404a006, 0x7c01e007, 0x1b806402e007, 0x1b80a404e007, 0x6f5c0a00300100038018008, 0xdeb813c09a030010007c018008, 0xd1f04601f20b9054807c028008, 0xdeb897009e04d016808003e008, 0x26010c009, 0x8400b803c010007402800c, 0x96030410206c02080b404800c, 0x8c028c13003801b807803200d, 0x13405a00d, 0x6f5c0fe06101b807c02c00e, 0x460130035014807c03200f, 0x46013008601c008002c014, 0x6f5c1800b402080f006e035012008002e014, 0x46013003701a807c032014, 0x46013005701c0080032014, 0x6f5c0b8035016808003a014, 0x2c806402e015, 0x1a8074032015, 0x2c8154032015, 0xf403a015, 0x12a015, 0x46013005501c0080032016, 0x1b807c032017, 0x12e017, 0x26010c018, 0x13405a01d0070035016809003a019, 0x37ae05c01a80b403a019, 0x46013007902a80e003a019, 0xdeb6c281f20e106c828c040019, 0x218042019, 0x4a015006801a80b4052019, 0x1c80d4052019, 0x2080e4052019, 0x1b67d858300146079039010405a019, 0x2080e406a019, 0xa0030010c08003f810406a019, 0xd85828c100079034016006e019, 0x2300980308154070019, 0x4901180308154070019, 0x2c8154092019, 0x3c8164092019, 0x2c815c0aa019, 0x3c81640aa019, 0x3c81840b2019, 0x35e9ac706b03500b2019, 0x21803c01c, 0x663413801c, 0x37ae098043017007803801b80d404001d, 0x1e80d405a01d, 0x2080f405a01d, 0x4900c0030010407a01d, 0x13a01d, 0x663413c01e, 0x6f5c1800ad05401fc0d004101c00b4052020, 0xa002000fe04101e00e006e020, 0xa003000fe07902080e006e020, 0x1b0bd1f830014607f03c80e006e020, 0x50018007f02080f0070020, 0x4a41fc0c005180f0070020, 0xd6383e41b20c00518104070020, 0x46013008602b8124070020, 0x46013008602c0154070020, 0xd8504601a80980430160070020, 0x1a80b4052025, 0x4a014603801a80b4052026, 0x6f5c0ec06e034019c08c026, 0x3380dc052027, 0xc00540218080028, 0xdb302a010c028, 0xd4d02a0146028, 0x6a01e20c90548298148028, 0x6798150028, 0x4b2028, 0xc405a029, 0x36140f107082d41520a303c80dc05a029, 0x36160a805180e005a029, 0x4a01500a301c00dc060029, 0x960062029, 0x6a682800c004000dc06a029, 0x6f5c0f206c032811006a029, 0x6f582300a304c016006e029, 0x6f5c1300860308124070029, 0x28c0d2029, 0x5c82a4112029, 0x7482e4152029, 0x960152029, 0xb4056021806802c, 0xc8056021809002c, 0xf907903c41d80ea07403401780ad05502900e002c, 0x96014602c, 0x684815802c, 0x6a6815802c, 0x4ba02c, 0x97006202d, 0x2080f406a02d, 0x6a682800c005a020007002d, 0x3881b409a02d, 0x34241ae05f028c13e02e, 0x97015e02f, 0x1f00a905181e006c034, 0x1a4005b02d006c034, 0x1f20b90548218080034, 0xc005a0218080034, 0xc805a0218090034, 0xdb302d010c034, 0xd20684c168034, 0x68f8168034, 0x6a68168034, 0x4ca034, 0x1a9cd1f850018008604001fc070035, 0x2300980430160082035, 0x23009804301e40b0035, 0x23009804301e40c2035, 0x16c0a905182600b0036, 0x100068030016c0a905182600fc036, 0xd20684c16c036, 0x68f816c036, 0x6a6816c036, 0x3617a1208003e41e20d806482a41460700300104070037, 0x50018007f0308104070037, 0x2300980430160070037, 0x1ac70bc03c41d80e105e028c1000790340180070037, 0x6a682800c003f8184070037, 0x23009804301e40b0037, 0x3f81e40ee037, 0x16e037, 0xd8589201800a30400180082038, 0x23009804301840ae038, 0x23009804301e40ae038, 0x1b0bcf302a0146038, 0x172039, 0x17a03d, 0x1a9c0640300090040, 0x4900fd06082f40c0040, 0x26412e09200c0040, 0xf806002180f0040, 0xdb3030010c040, 0x7002000c105e02dc140040, 0x7002000c105f02f0140040, 0xd4e68fc180040, 0x6a68180040, 0x1b9307c02040c2041, 0x1b0b05182040e2041, 0x1b9307c02040e2041, 0x36160e607202040f2041, 0x1bd605c826010c041, 0x6082fc172041, 0x960182041, 0x974182041, 0x3a81740aa045, 0x18a045, 0x18e047, 0xd4e68fc190048, 0x6a68190048, 0x4001d80e106e036019c0cd05002300c004c, 0xd646a6c19804c, 0x6b1819804c, 0x7c02000f1074033416004d, 0xa804c8258124033015c04e, 0xd646a6c19c04e, 0x6b1819c04e, 0x6c2819c04e, 0x77833c18e04f, 0x12405c010007103701b00d0050, 0x7081840b2051, 0x359022906402b41520a004702200e2051, 0x1b67cf308b42000fd07083601a00a305001800ac054, 0x35e9ac707083640ac054, 0x1a3f07e8350146054, 0xd7a6b1c1a8054, 0x6c281a8054, 0x1aa055, 0xd7a6b1c1ac056, 0x6c281ac056, 0x600218100058, 0x7081840ba059, 0x7082040c2059, 0x1b2059, 0x1ba05d, 0x22d08003841b80d80680248114060, 0x33cc22d08003f41c20d806b8340124060, 0x10007403841ae0cf06482a4140060, 0x4001fa0f407603841b80d806802f0140060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0x1b6711684001c20d806a8340146060, 0xd8588b42000d806a8340146060, 0x25c12402e416e060, 0x25c12403e4172060, 0x26412e0920180060, 0xcf307802000e106b83541a0060, 0x36160e607202040f2061, 0x6a682300c1054828c0f2061, 0x9601c2061, 0x9741c2061, 0xd85828c0cc064, 0x1b0b05181e40e2069, 0x1b0b12e028c0f2069, 0x1d2069, 0x1da06d, 0x1de06f, 0x8003c81e20ea07403841aa0cd0648280110070, 0xf804001e20ec074038415a070, 0x1ad07c83c81e20ec07503a01a0070, 0x7c02000f107603a01a0070, 0x6d9c3e010007603a01a0070, 0x7c02000f107703a01a0070, 0x7c02000f107703b01a0070, 0x542070, 0x1b6704081e40e4071, 0x1b0b05182040f2071, 0xa801e2071, 0xfe073, 0x1ea075, 0x1b9307c01f80f8078, 0xd1f83e0146078, 0x1b0b07c03981c8078, 0x1b0b07303900fc07c, 0x1fa07d, 0xd1f83f414607e, 0xd8583f414607e, 0x6c2b3ce07f, 0x6082dc152086, 0x1bd607c82e4152086, 0x1bd607c82e416a086, 0x38c0e6067032018e086, 0x3724086, 0x146087, 0x8a41a00b00500238118088, 0x9603500e80548298148088, 0x11a089, 0x324152089, 0x14608b, 0x6b01d80bc05802b414608c, 0xd603b01780b005682a814808c, 0x22106602b013808d, 0x1c80e203a01c80d806a032415a08d, 0x33415a08d, 0x97417a08d, 0x8741bc0be050027c12c08e, 0x8c41bc0be050027c12c08e, 0x2fc13e08f, 0x3dc0fe077839813e08f, 0x146093, 0x22107a03901b80d806a8330190094, 0x7501e80dc06c03541a4094, 0x19405a0270130095, 0xeb07481ec0f206f035c18c096, 0x7581ec0de06c035c1a4096, 0x2fc13e097, 0x7b835c1a6097, 0xdc03f417a0b905b02b4150098, 0x6e01f00b905b02d0150098, 0x6e01f00c005c82d8168098, 0x492098, 0x663413c09c, 0x6b01fa0ec05802b414609d, 0x3580fd07882b414609d, 0x7e82f415a09d, 0x6082fc15e09f, 0x70837c1ae09f, 0xf004001c20de06e03601a00a0, 0x12e87802000e106e03601a00a0, 0x66341c20a1, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x9703580fd078830415a0a3, 0x7e03c41c20a3, 0x1ca0a3, 0x1ce0a3, 0x1d60a3, 0x1e60a3, 0xdeb03f81f00a3, 0x33180a3, 0x34820a3, 0x35ea0a3, 0x6d9b6160a3, 0x4b20a8, 0x15007c02000fd078832415a0a9, 0x3c41620a9, 0x5c82dc16a0a9, 0x6082e416a0a9, 0x7c82e416a0a9, 0x7c82e416e0a9, 0x25c07483041720a9, 0x7c83041720a9, 0x7201d00d806803241880a9, 0x3900f106c032418c0a9, 0x7883a41920a9, 0x7c83c41d20a9, 0x4ba0ac, 0x3c41620ad, 0x7e82f416a0ad, 0x7e830417a0ad, 0x15007c01f20f107603a01c20ad, 0x7e83c41da0ad, 0x37c0fe06002fc16c0ae, 0x3dc0fe077839819c0ae, 0x7883bc19e0af, 0xf804001e20ee07603a01a00b0, 0x4ca0b4, 0x6082e416e0b5, 0x7e83d41aa0b5, 0x3ec0fe07b83981ac0b6, 0x3ec0fe07c03dc1cc0b6, 0x7c83041720b7, 0x13289701820b9, 0x8b02000fd07a03b01b80bc, 0x6a83341920c5, 0x7a83541a60c5, 0x7c83c41d20c9, 0xa803e010007e83c41d00cd, 0x3c41c20d1, 0x7481a80d3, 0x7481ac0d3, 0x7c83841b20d5, 0x7e83841ba0d5, 0x7e83e41ea0d5, 0x7e02000f907b03d01d00d8, 0xa803e010007883b81d00e1, 0x4041e20e1, 0xdeb6c2c1cc0e4, 0x3f41ea0ed, 0x1fe0fd, 0x42a119, 0x37ae119, 0x410129, 0x422129, 0x428129, 0x37ae129, 0x37ae12d, 0x412135, 0x37ae135, 0x37ae141, 0x37ae171, 0x37ae179, 0x442195, 0x4581a9, 0x4421ad, 0x4581ad, 0x4581af, 0x4581b9, 0x4621b9, 0x4581bf, 0x4401c1, 0x4581c1, 0x4421c5, 0x4521c7, 0x4521c9, 0x4421d3, 0x4421d5, 0x43a1d7, 0x4381e1, 0x4401e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x4581ef, 0x4581f1, 0x4581f7, 0x4581f9, 0x9704b0248, 0xa844b8248, 0x542259, 0x34259e7, 0x347da13, 0x3535a3f, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x37adb67, 0x3f81f00b4054028c0f0019, 0x788384146099, 0xc0054028c080038, 0x3c41c20c005c82dc1500a3]
def ts : List Step := [⟨0xd8583e01800a303e010405a019,7,0x37001480e0023a038408a8116⟩, ⟨0x7883841800b905b828c08202d,44,0x2de047c05e00a1016a00c0044012b01bc03600618041017205d404b809500cc01d80bb006700e605dc0bc017a030205040a480fb01d403880830025004005f8075808a024205380ab0119024806000a60114⟩, ⟨0x3c41c20c005c82dc146041,22,0x1580de00d600cc05b0095018601900c100ea01c40418010017e01d602140ab0119024806000a60114⟩, ⟨0x1e20e106002e416e0a3,45,0x17401da047c09480ef02de0568095808c0178030c01800b902ea02d003c0077011005d80bc006e011e024c04a0183029c04640908124030005040a480fb022004440bc817b0238053008a0106004005f8075808a⟩, ⟨0x37ae22d078838414607903000d405a01d,13,0xbb017402e401100770282052407800fb004005f8075814e⟩, ⟨0xf107082e416e0a3,45,0xb4018c05d40bc00b000e201cc0390185004600d8084816c02b605880b08091011a04ac044014e013605c803080c902fa046408f0136027403980c201410292047008d810f0234053008a0106004005f8075808a⟩, ⟨0x33cc12805b02a0146038,8,0x2f001f40bd005400aa0224027811e⟩, ⟨0x11604001fa0ec06e035416a0ad,3,0x4f009b812d⟩, ⟨0x3e01e20e106a82e41500a3,31,0x4100c4015e028a03080a08149019204c00958172023c041807280e302ec02e4040007b02ea061c0a9011b030c02280a70119029804500bf00eb⟩, ⟨0x1f00f107082e41500a3,23,0x2c401900df031205e0040017700f605d80ba8187029c054808c811c0236053008a002002fc03ac0450186⟩, ⟨0x6b1c1e20e106a02e41500a3,54,0x78810301e8057c0b2816302b605b40b5816a0180043009f803c01400078017801d016000d00a08149021e04680bc817b0238009401000c9025804c00958172023c041808a018a02ec02e4040007b02ea022408d8186011405380a5017a022c04540bf00eb⟩, ⟨0x358e0f107082e41500a3,33,0x10302bc04f00608145028c062c05c808000f605d40a70089023a05280bd0141029204540758116023602280c300c9026004ac0b9011e020c05f808a018a⟩, ⟨0xf907883b01c20d806a82f0146060,8,0x17c05140a301410292043c08d0114⟩, ⟨0xf107082e41500a3,52,0x13a003401080380000003c01a8006003c006800e80b2031a011c0970072012001600740024013205f00a6815402a005480a8814f00a8014c02a804d00fa05dc0bc018c031404c0095817200c2032408f0114020c0030012802002fc03ac0450186⟩, ⟨0x37afb0a06a030016c0b404c021807002d,16,0x280010033000600e6025003e801a003a05e002300b202f40094010014e⟩, ⟨0xd4d05001800b403f80e005a020,4,0x8201980398094⟩, ⟨0xa003000fe04101c00d405a020,2,0x208066⟩, ⟨0x1f20b905b02a414609803f815406a02d,29,0x9d004200880008004001e00d4003000a00f8024c0c8817902f604700060126024605540ab001d00340114012814e01ce022801000eb⟩, ⟨0x4001f20f106a02e416c0a905182600f8060,33,0x7e00860258043006f00d801c40368192005e01140588178032003840c78064018a045408b011c023604180128020011404980a7015601ce03ac09a8123⟩, ⟨0x2000fd07c83c41a80b905b02a4146098,21,0x8201c205e003e00b2016202c0017019302ac05380738126022a045808e00e2020c0080075808a⟩, ⟨0xd4d05001800b603f81e4070020,3,0xfc04a007d⟩, ⟨0x23009804301e40aa038,4,0x6401140128020⟩, ⟨0x36160f107083501720a3,67,0xf8033000e0020011c04700cf0148018c09580d50280047c06d817401da013809480ef02de05680398135014202b80910030006602e40ca808302ea05e003e0176016202c00cb008801c004740708141022a044008881160238043c08d00e2020c009401000eb011405380a98156023206500c7018602fc05240a60114⟩, ⟨0xf107083501720a3,48,0x28404000b40166027205a40b50170018002f008600e50078037805a801e003e01f405c8196006200740168178008c02c80bd0197029c04640ca0141029203ec08b00ea021e0468071014c02280094010017e01d602280c3018e⟩, ⟨0x10e87c03dc0f107083781820b9051827c12c041,15,0x3e80a400f7024a05d004d009c0136052408b010f0234053008a018e⟩, ⟨0x6a6845821d09a03c41c20de06082e414609f04b018003a006,25,0x13c01ba04c0001803802560190047008d033201cc09a812202920418010017e01d602280c70145033004500b7016f⟩, ⟨0x35340f807883841ae0b905181e00c0017,40,0x8200e8047819a021800f001a8006003c007c0830025004005540ab00de01c403a805d80f001f605a405f81490172020003e81860114053808c814c02fc03ac0a281980228043c08d0141⟩, ⟨0x6a682800f805c82a410c07f03c0074032015,8,0x82023c091007300360064012808a⟩, ⟨0x1ac607c03c41c20d705c828c0f0060,59,0x2a005e8009002003f0052014b0280035002e00db00a001940b9817200c604ac0848036006a067000e001303360454083000c004a00800c7015601bc0388075015c02de02ec07800fb02d402fc0a480b9010001f40bc01860114053808c814c02fc03ac0a281980228043c08d0141⟩, ⟨0xd8503e01e20e105c828c0f0060,48,0x1b603500ba014b01da03f409480ef0038028400b0044028602d40ce816602ce05a80b7815a017e02ec0a0814901e003ec0880111021e04680128020031c05140cc00b9010001f40bc017a030c02280a70119029804500bf00eb⟩, ⟨0x1bd7d4d03e01720a904301fc0f006102c80dc032015,11,0x4400280350004067000c0073024402080ab008a⟩, ⟨0x6c281f00f107082e4146078,47,0x56c0b50113021a01880860017007800d400a819f00e6048805a80b70104021c065019e01bc05040a480ea021e04680710025004006380a2819802ac05d80bb80b9010001f40bc017a030c02280a70119029804500bf00eb⟩, ⟨0x36140f807883841720a3,67,0x42c0348105007801a8029000b0264018c09580a40290047c09e8174024e02a40768165009c02f409480ef02d605bc0b7015e02ba056805080bf017602d401800330110068005c808002ec01f40bb817802f405040a480f001f604400888116021e04680060025004005f8075808a030c06380a28198029c04640a60114⟩, ⟨0x35340f807883841720a3,60,0x196012802b8048019e018c06a011f01b602780ba012701da0594027012901de05ac0b7815a014202fc05d8073006002e406401220100065403e8141029203c007d81100222043c08d0025004005f8075808a030c06380a2819802a405380ab011902980384071011401c0068408b0115⟩, ⟨0x1bd7d85eb2353625c12404001cc0e4070835c1820b9054828010c07f03c818009a04801b80b4040008,19,0x29c00480bd006a01bc01c8066007c0260047013b024402280ab006500b801400b90010⟩, ⟨0x25c07c03c41c20b9051818006e02d,63,0x40010007013c011c024012700e80230062803f03460040051814000b801400b9817202f205ec083000c004a06380a9015601c2038805a016f017603c007d816502d602fc0a480af02f00688044011c016605140cc010f0234050401800800114053808c814c022800800bf00eb01c0068408b0115⟩, ⟨0x1b0b11487c02e00f107403841b00c405682a414608e04401e409a02d,27,0x340055806801b203300568127026803480a08149021e04680bd811c020c05f8090011d01b8038408b00e2022a05940980114⟩, ⟨0x7c03c41c20b9051818006e02d,85,0xaa014c035c06c00da00a003a4040805c025203380d2813e014603fc08000f501dc040407c810b027803c8049012e013804300828135020e06200848130025606900880112023005ec0830120031c055c0ac00b402b805780b1016f027205c005d80f001f606180b3016a02c805ac0b40169017e052405781780344022007001a1022c04540bf008a029c04640a600eb023802cc0a281980228043c08d0141⟩, ⟨0x3e01e20e105c828c0c0037,67,0x12402500cb00ae0178091009e013e0100093812802ec017c0310130019e034006a80d600b8036c02800cd02e6018403201a6006002100400106004a00800c700e101c404740b780bb01e003ec0b2816b017e052405781780344022007001a1022c04540bf008a029c04640a600eb023802cc0a281980228043c08d0141⟩, ⟨0x1f00f107082e4146060,71,0x3b007980fa007600f001a800b00c404ac0a4011f014605d009e80a701da049c05e812901de0280018007900f601f00d3816502d605a80b7816e02b402fc05d8141029203c007d81100222046c087811a02f205ec006002500400618090018e028a02d005781780344022007001a1022c04540bf008a029c04640a6011401d604700598198⟩, ⟨0xf807883841720a3,16,0x5801e406680c7006603280d400e00342045408b002002fc03ac0c3018e⟩, ⟨0x1bd704c02180b805002680d405a029,10,0x9003500100088008005100180094010014e⟩, ⟨0x9701e20e105c828c0fe037,55,0xdc045803600c00420069813000c406a805180d102ec02300370093010401fc0a081490220044808b8118021e04680bc817b02380450012802002400660093012a0246055806d817300b601640280172016e02b0040008a029c039c0c700eb018804180bf01a9⟩, ⟨0x4b80f107082e4146037,24,0xac05e0039017a01c603900d580b8010004500450126024605380ab00e701d6063806201a900a005c8083017e⟩, ⟨0x25c07883841720a3,25,0x75017001b003d007900f806b006201410292046c0bc817b023804180bf008a030c0498091815601ce06a4075818e⟩, ⟨0x7883841720a3,62,0x9980a2014a04c407e00f8009c040802e80fa021803f409c0174020e03f80a38134025e03d8085015902ce05c40b8016f02dc05800ad013c02da05a805d8130021c032809581ad02880518091812a024c06a40a28198024006380c301410292045407800fb0220044408b010f0234053008a017e⟩, ⟨0xfd06002d015a0a805180d0052019,12,0x7a038c014017c00e401b8038002501d6018408f005a⟩, ⟨0x7e83001680ad054028c052019,12,0xcc01080bf8026004e06bc02d014c004a03ac030811e⟩, ⟨0x3f41800b405682a0146019,22,0xc8802a01c20558038817a02f805d40bc004b0098013c02681b0022a045808d80e2004a03ac030811e⟩, ⟨0xa003000fe04101a80b4040019,2,0xc8802a⟩]
def os : List (Nat × Nat) := [(385,0xd8583e01800a303e010405a019), (386,0x7883841800b905b828c08202d), (387,0x3c41c20c005c82dc146041), (388,0x1e20e106002e416e0a3), (389,0x37ae22d078838414607903000d405a01d), (390,0xf107082e416e0a3), (391,0x33cc12805b02a0146038), (392,0x11604001fa0ec06e035416a0ad), (393,0x3e01e20e106a82e41500a3), (394,0x1f00f107082e41500a3), (395,0x6b1c1e20e106a02e41500a3), (396,0x358e0f107082e41500a3), (397,0xf907883b01c20d806a82f0146060), (398,0xf107082e41500a3), (399,0x37afb0a06a030016c0b404c021807002d), (400,0xd4d05001800b403f80e005a020), (401,0xa003000fe04101c00d405a020), (402,0x1f20b905b02a414609803f815406a02d), (403,0x4001f20f106a02e416c0a905182600f8060), (404,0x2000fd07c83c41a80b905b02a4146098), (405,0xd4d05001800b603f81e4070020), (406,0x23009804301e40aa038), (407,0x36160f107083501720a3), (408,0xf107083501720a3), (409,0x10e87c03dc0f107083781820b9051827c12c041), (410,0x6a6845821d09a03c41c20de06082e414609f04b018003a006), (411,0x35340f807883841ae0b905181e00c0017), (412,0x6a682800f805c82a410c07f03c0074032015), (413,0x1ac607c03c41c20d705c828c0f0060), (414,0xd8503e01e20e105c828c0f0060), (415,0x1bd7d4d03e01720a904301fc0f006102c80dc032015), (416,0x6c281f00f107082e4146078), (417,0x36140f807883841720a3), (418,0x35340f807883841720a3), (419,0x1bd7d85eb2353625c12404001cc0e4070835c1820b9054828010c07f03c818009a04801b80b4040008), (420,0x25c07c03c41c20b9051818006e02d), (421,0x1b0b11487c02e00f107403841b00c405682a414608e04401e409a02d), (422,0x7c03c41c20b9051818006e02d), (423,0x3e01e20e105c828c0c0037), (424,0x1f00f107082e4146060), (425,0xf807883841720a3), (426,0x1bd704c02180b805002680d405a029), (427,0x9701e20e105c828c0fe037), (428,0x4b80f107082e4146037), (429,0x25c07883841720a3), (430,0x7883841720a3), (431,0xfd06002d015a0a805180d0052019), (432,0x7e83001680ad054028c052019), (433,0x3f41800b405682a0146019), (434,0xa003000fe04101a80b4040019)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 385 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x24c125c8ec44221a10688144071ff8fec7ca3cc1e18eec7723ab1d38e2070e3811ba0dc46cc3501a48d1466e3311870c1c60a2a1135093845822b10808304061fb0e586ec36a1b40d905dc2b013f09784481de0e005e82cc13809503781800ac031015807400c001 else (if page<2 then 0x45922c51608af456a29d14888b44522090f286f43721b50d682740ba0290108034001f74f5673c38d9c20e086f737a1bccdca6d23641b0cd5a6ab3519a80c4e61d3089830c106012f6178cbb25d62e91738b965ad2cd15b4ad055329a92c89604ad256128c940499 else 0x6c435f5ad6d5b6ac3451a12cfa67933a99accd4667b2f9978cbb65b327590cc6e62930fd84cc25611b07d7a2baa5d42d3d582abf54f2a014f4a3e51ea8d945aa1b508a8254029e14ef272137698f4c3a5e92f295d49fa4912028ea474a3611928c746222dd16a8b4)) else (if page<5 then (if page<4 then 0x920c80e3fb1f48ecc71a3891a98d246563251918bec5ca2e31658a6c50223b10085e40d6053025811c07dfdcfe97f43f99fb4fc17da3ea9f46f967c6bdb1ed2f687ab3d49ea2f507a63c65dc8ec875e3a5dd24e86711b7f5bf8ddc6ebb69db3ed9c6cdb649b22d8a else 0xa8c53829a1497a44516e8ad454a2750fa87b428a0fd056823410a06501a7fb3f89fbcfae7c53d79ea4f367993c69dfcefa77b3bb9dcced26a53519a84d3a69b34c9a54d2669134799fcce666b33498f4c166092f9976cb4a59f2ce95e49c24d5268933497e4a5245) else (if page<6 then 0xc066022f9f7cabe05efef7d7bdbdcdedef6b7abbd25e8ef37795bc55e12ee9773bb95dc2edf759baa5d3ae71732b955c9ee49721b8c5c5ee056fcb7cdbc2da36c9b5ad92ac57626b0bd82ac11607b02d7debeb5e4ae5563eb0757eab4d57aab5558aa7d536a8d532 else 0x180e))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 61, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6092 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 381) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6092 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6092) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg381 : ∀ k : Fin 4, 6092 ≤ seedRef (381+k.val) ∧ seedRef (381+k.val) < 6159 ∧ seedMask (381+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (381+k.val)-6092) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 381 ≤ i) (hi : i < 385) : 6092 ≤ seedRef (i) ∧ seedRef (i) < 6159 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-6092) := by
  have h := origin1Pg381 ⟨i-381,by omega⟩
  rw [show 381+(i-381)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 6092 ≤ i) (hi : i < 6159) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh1) (i-6092) := by
  simpa only [show 6092+(i-6092)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt1 (i-6092) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6159, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State1) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs381 : i < 381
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
theorem osLen : os.length = 50 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh2) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 50, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh2]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State2]
  by_cases h : i<6159
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6159 < 50 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6159) hj
    change Sat f (wantedMask (i-6159))
    rw [q]
    exact outGood f good _ hj
