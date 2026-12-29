import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x6f5c08802400a0030010006, 0xb401a006, 0x13401a006, 0x42a04e017007801e006, 0xe806402a006, 0x1a806402a006, 0x2a806402a006, 0x9402a006, 0x1680a404a006, 0x1a80b404a006, 0x3280b404a006, 0x2a813408a006, 0x32813408a006, 0x32815408a006, 0x10e007, 0xdeb81c40c202d0100038018008, 0x6f5c0a00300100038018008, 0xdebed9f3cc26412c09201c008003901840b00500168070018008, 0x6f5c0a002f010007c018008, 0xdeb813c09a030010007c018008, 0x37ae0e004001840b8050018007c018008, 0x6f5c0c204f0178080018008, 0xcc6046013005801c0080028008, 0x198c12e046013006002c0080028008, 0x679823009803c8154070008, 0x32009, 0x1bd712401f40c0055010007402800c, 0xdeb828413e07d030807402800c, 0x9601b007803001680a804800c, 0xa603300d805c028013408800c, 0x13c03e00f, 0x9501bc05600f, 0x37817c09e00f, 0x460130038010006402c014, 0x460130058010006402c014, 0x46013005801c0080032014, 0x2300d904b8080032014, 0x46013007903080a4032014, 0x6f5c0fa04d016808003a014, 0x37ae07d03080b403a014, 0x663023009802b80e0040014, 0x12a015, 0x46013005501c0080032016, 0x23010007083701a00bc04e826011806001c0080032016, 0x6f5c0a0030016807c032017, 0x2b807c032017, 0x46013005801a80a403a019, 0x37ae05c01a80b403a019, 0xb0038010006102a814003a019, 0x37ae0a804c01a00aa03801680a4040019, 0x37ae0a804c01e40d005801680a4040019, 0x46013005802a80e0040019, 0x6798042019, 0x4a015006801a80b4052019, 0x1c80d4052019, 0x1c80dc052019, 0x3c80e4052019, 0x68f82500b405401a005a019, 0x4901180308154070019, 0x25c1240180072019, 0x25c1240380072019, 0x5801c0080030815409a019, 0x3081640aa019, 0x3c81640aa019, 0x3081640ae019, 0x3c81840b2019, 0x679803c01c, 0x679813801c, 0x3e01d, 0x17407a01d, 0x30817409a01d, 0x5801c0080030817809a01d, 0x1a9d06a03300ba01d, 0x13a01d, 0xcf3028813c01e, 0xb003800c205e02e01600a0020, 0xb0038010006102f01700a0020, 0x4a00d003801800a404c024, 0x4a015006801800a404c024, 0x2500a803400dc052024, 0x2500a803400e0052024, 0x3380bc052027, 0x14e027, 0xcf302e010e028, 0x6798150028, 0x4b2028, 0xc405a029, 0x1a4062029, 0x960152029, 0x684815802c, 0x4ba02c, 0x1c406202d, 0x5c010007103701a009a02d, 0x3881b409a02d, 0x3881b40ca02d, 0x5e82b414a02d, 0x684815c02e, 0x3f81c40de02f, 0x68f8168034, 0x4ca034, 0x68f816c036, 0x679849012805402880ce038, 0x19e605102840f2039, 0x172039, 0xc80600218090040, 0x35ea0e10640284090040, 0x1a3f0640300090040, 0x1a9c0640300090040, 0x6bd41e20e906001840b2040, 0x6bd41900c005081e40b2040, 0x26412e09200c0040, 0x6a68180040, 0x18a045, 0x3e210007603841b80cd04f82300c004c, 0x4001d80e106e036019a0c405002300c004c, 0x4001d80e507083601aa0cd05002300c004c, 0x353a25808003c41d80e806703100e004c, 0xa804c8258124023c10e04c, 0x3d01e40ec06e03541a00cd062025011804c, 0x11083b01a00ce066831011804c, 0x8b41d80dc066831011804c, 0xe603b01b80d0066832811804c, 0x11083b01b80d0067033411804c, 0x7301e20dc066831015a04c, 0x8b41d80dc067033418804c, 0x6a7419804c, 0x1c40a204d, 0x3e81840ba04d, 0x12405c01e208003881b80d004d, 0x96419a04d, 0x97019a04d, 0xa8419a04d, 0x3c41d80e7070034019e0a9046021c0e004e, 0xd4e87c02000f1074039c0e004e, 0x2000ee07083701b00d7067828010e04e, 0xd4e87381fe0f106b834010e04e, 0xa804c8258124033015c04e, 0x6a7419c04e, 0x1c40a204f, 0x3f81c40de04f, 0x96419e04f, 0x12405c010007103701b00d0050, 0x1c40c2051, 0x1a2051, 0x35ebac70fc04001d00d805c01e00ac054, 0x6b241a8054, 0x6b241ac056, 0x1b2059, 0x1ba05d, 0x1fc0de05f, 0x100070836019a0b004e8238110060, 0x22d08003841b80d80680248114060, 0x33cc22d08003f41c20d806b8340124060, 0x2000f907403841aa0cd05c02d4140060, 0x4001f20f407403841b80d806802e0140060, 0xdb387c42000f907903a01c20d806802e0140060, 0x4001fa0f407603841b80d806802f0140060, 0xf004001c20de06c0340140060, 0x6bd41c0060, 0xd7a82040e2061, 0x6f5c4620e0068028011c061, 0x9601c2061, 0x6bd40cc064, 0x6bd41c8064, 0x6bd41cc065, 0x6bd41cc066, 0x3f81c40de067, 0x1ce067, 0x1d2069, 0x7881c40de06d, 0x1da06d, 0x1de06f, 0x4001e20e706802e016a0ad0548298110070, 0xf804001e20e506802b4152070, 0xf804001fe0f10738340152070, 0x10007e83c41d00d506682d415a070, 0x7c02000f1077033415a070, 0x12c07c02000f10740334160070, 0xd8589904b02480f804001e40f10740340160070, 0x7c02000f107603a01a0070, 0x7c02000f107703a01a0070, 0x542070, 0xd7a83e0102071, 0xa801e2071, 0x1b6707e03c80f8072, 0x35ea073, 0x6d9c1f0078, 0x6bd40fc07c, 0x6bd41fe07c, 0x8b41ce0cf0530258110087, 0x2a4112087, 0x31c112087, 0x970112087, 0x116087, 0x27c11e087, 0x33c11e087, 0x126087, 0x4620e706782a412c087, 0x146087, 0x5782a414e087, 0x5b82a414e087, 0x6f81fc0c005f82a414e087, 0x7382a414e087, 0x7382dc14e087, 0x12c02e0152087, 0x73833c18e087, 0x2480f803f41f20f107083701b00ad0500238118088, 0x8b41a00b00500238118088, 0x8c41a00b00500238118088, 0xd403a01700b00548298148088, 0x9603500e80548298148088, 0x2000f907403601aa0b505682a414c088, 0x142089, 0x1a2089, 0x8b41b80bc050027412808c, 0x8c41b80bc050027412808c, 0x2b413a08d, 0x33413a08d, 0x33415a08d, 0x8a01bc0be050027c12c08e, 0x19405a0270130095, 0x492098, 0x679813c09c, 0x2f414209d, 0x37414209d, 0x5e82d415a09d, 0x24807e838017a09d, 0x6e835419a09d, 0x70837419a09d, 0x7083741aa09d, 0x70837c19e09f, 0xf004001c20de06e03601a00a0, 0x67981c20a1, 0x4420f207503981c80a2, 0x679b31a0a2, 0x8881e80ec07403941880a4, 0x8b01e80ec07403941880a4, 0x5a82b41520a5, 0x124039416a0a5, 0x9741da0a5, 0x10e83e41e20e7067831816e0a6, 0x4b20a8, 0x7c82e416a0a9, 0x8841e20e506a833416a0a9, 0x6bd45401f008003c419a0a9, 0xd7a83c41d20a9, 0x4ba0ac, 0x7e82f416a0ad, 0x11083b01d00e506a831016a0ad, 0x8881fa0e8072831016a0ad, 0x11604001fa0ec06e035416a0ad, 0x7883b419a0ad, 0x7883b41ca0ad, 0x7e83c41da0ad, 0x7883bc19e0af, 0x7f83c41de0af, 0xf804001e20ee07603a01a00b0, 0xdb389201e20b1, 0x4ca0b4, 0xd7a87e02000f907403601700b5, 0x7c83d41aa0b5, 0x7c83d41ca0b5, 0x7e83e41ea0b5, 0x7f83e41ee0b7, 0x7e02000f907b03a01aa0b8, 0x11403f41f20f107603701aa0bc, 0x8b02000fd07a03b01b80bc, 0x26412e09201c00c0, 0x72835419a0c5, 0x72819c0cb, 0x3c41a20cd, 0x7083741aa0cd, 0x7e83741aa0cd, 0x7e83841ba0cd, 0x7e83c41da0cd, 0x3c41a20cf, 0x7883bc1ce0cf, 0x7f83c41de0cf, 0x3c41c20d1, 0x7083641ae0d5, 0x7c83841b20d5, 0x7e83841ba0d5, 0x7e83d41ca0d5, 0x7f83841be0d7, 0x6bd41cc0e4, 0x7e83c41da0e5, 0xd7a83e41e20e9, 0x35ea0eb, 0xdb383f81f80f2, 0x35ea0f3, 0x6bd41fc0fc, 0x37ae119, 0x37ae129, 0x42812b, 0x37ae12d, 0x37ae14d, 0x37ae161, 0x37ae171, 0x462195, 0x4621a9, 0x43a1bf, 0x4601cb, 0x4421cd, 0x4461cd, 0x4601cd, 0x43a1cf, 0x45a1e1, 0x4381f1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4501f9, 0xa844b8248, 0xa804b8258, 0x542259, 0x542265, 0x34259e7, 0x347da13, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0x3781af5, 0x37adbc1, 0x6bd7593a3e078821c0e2069, 0x6f5c0aa04d0120050010006, 0x353b9e615009904b02480788344018008, 0x1b0bd4ee8f81e20c8060021c0d2018, 0x353a0f80788344040019, 0x353a0cc030817c09e02000e805001e00c, 0x6f5c0d20650148050018006, 0x2a003480a404a006, 0x347c25809404001f20f107403941a00c4038019c052019, 0x2000f407883b01d00e50680310148070, 0x6a7742408f043818403200c, 0x1a9dd1f03c41900c004c821c0d2040, 0xd4ee8482000f907883a01c20d506803201700a004381c00c2019, 0x53019806c030815409a006, 0x1bd7cf307301e20cd05682840980350168064018006, 0x2580d403a01ce0b505682a4110087, 0x6f5f6cfa3e124021c0c204d01680a0032014, 0x6a7747c10007883401900c004c021c0d2019, 0xd7ae8f82020f104c021c0d2019, 0x353b9e615009201e20d1034806402a006, 0xd4ee8f854024808003e41e20e806c03541a20c0057821c068008]
def ts : List Step := [⟨0x6a7747c24808003c41a20c004381a4052019,51,0x408069810b018e016402d0065005e00d80ad8093009605300230091008402880a40013002005340a70057018c049009400a8011e03540a58060002a02240898034000401f40870146028a006404f011602b402d40a38143028204f809f800e⟩, ⟨0xd4ee8f81e20c8060021c0d2040,28,0xb404ec0ab805502b8056803e809e021c04580ac015901ba05480a500b5028e05080a0006f001c04f809f8144028c05140a18141⟩, ⟨0xd4ee8f854024808003c41a20c004380b4032014,37,0x15b012600bc025814c008c0244021014800260040004005602ae0510094008f023c052c03000150112044c01a013e000401f4087000e028c051400c809e022c050c0a0813f⟩, ⟨0x6a7747c2a012404001e20d1060021c05a019,23,0x15802a8013029201080318004000a05780a301450286050400c8034027c04fc0448113000401f4087000e⟩, ⟨0x353ba3e15004001e20d1060026010e019,41,0x93002c034c0028091018e0408031803a01e2042c01e013b00b201680af80ea018c048c06e80d5023c052c03000150112044c01a013e000401f4087000e028c051400c809e022c050c0a0813f⟩, ⟨0x353ba3e08003c41a20c004c021c0d0019,31,0x10802380130040003c02d808000b4027c09d00b502c00008044807d013c044c0870116001c04a00948146028a050c0a08019006804f809f80dd⟩, ⟨0x35eb9e6132096049010007883b81c00d5068030015a0800280134080030016807003200c,23,0x4d8080010901c403f405c00ba00fe0250020806c002800440210043024202e40a30145003204040a2009e⟩, ⟨0x35939e615089202000f107003401800680268100032006,26,0x4a80bb008e009c002016201560244040003d025004a40a30145027804f407b005b0002016809d008e013e02780a180b5⟩, ⟨0x6bd41e20e003f81c40de02d010007401e006,23,0x7000f800a008a0494051004c0006029804a8061011602a40930128028c051402d8001011c027c04f0044⟩, ⟨0x35922a108003c41c00d006682600d004c0100074032006,42,0x6e012a01f404c003b007800f6046808600a300bc02340b20110012202ec05c0030004e00100248121028802e40940129011c027c007809e016a00640a301450286000402d00fb01b403d809d00dd⟩, ⟨0x1a9dd090a842000f1070034018009804381a0080019,56,0x212048806f8087014004c409b01380266040007f00ba0122024804a008900c0010401f006c0080005000f001200220108021816501f601f40b18151001e027c047009e017205180a28019006804f808081440286050409e013d01ec016c05a800100b404e806e800e⟩, ⟨0x35eba3e12c04001e20e106a833414008703400e405a019,15,0x47804c80ba007200e0066005300ce04f809f8144024805180a280a1⟩, ⟨0x347c11808003841b80d0056827413006001c006402c006,9,0x6201c200140158021006804f809f80d8⟩, ⟨0x3593a3e12c04001e20ee070834019a0ad050027413008703400b4032016,28,0x1360400049811e004402e800300380122014c0b3806702d0039007d800e0242048c0a30145006804f809f810101ba05100a180a1⟩, ⟨0x1bd7cf3026010e05502680b4032016,10,0x298067001000a80a40006001c048c00c8034⟩, ⟨0x1a9dd1f09602000f1070834015a0a004c021c0d005001800b4038019,39,0x26808c011e020802e801c80380198014c033816801ca02440b5007d02d203f80448060003c00b00090010028804900918146028a050c0a080190068000400700a10086010809f013f⟩, ⟨0x1ac9d1f09602000f107083541a00cf06682b414009d04c021c0d004e02600b403e019,18,0x8a011c010c01cc08b8092005a05a00b3800e024605180a281430142036007d80e4⟩, ⟨0xdebe7982000e106682c013a098047021c0d006002a80e005a019,8,0x62015005f0096012600cc0918034⟩, ⟨0xd4ee8f84b010007883841a00ad050026010e07103400b4038019,46,0x7580ee020a04bc051807b023c003403800ba000000e401c00080198014c033816d000c02440b600c301c803ec044807d011401f80b58042008604f809f8124028c051400c810101ba05100a1814100b6000400700a1⟩, ⟨0x1bd7db3e8f84b010007e83b01b80cd056821c0d004c01c80b4032014,20,0x21401e0083007001ee02e8000003900700020066005300ce04f809f81240032000400700da⟩, ⟨0x1bd7db3e8f854210007e83c41c20cd050027c1300870340154032014,26,0x188054017c033804980ba006600600b78071022203680418123003200d009f013f00b4028409e00c201fa03d809d00dd⟩, ⟨0x1a9dd1f0a842000f1070835014009804381a003a019,33,0x1d0016017403f004800fa05c005c001a012204840a200b9024e05180a28143028200d005a800100b404e806e80a102780010007004a0088031809f013f⟩, ⟨0x1af5d1f021c0fe071034013405a025,17,0xb600b803c8053006201440150029800900140020007013e027e04a40a30145⟩, ⟨0x1af5d1f04001e20e106a834015a0a004381c40d006002680b403a019,36,0xbe03b004e00970230047805b005c014c046805100a3001801c00000172023203f405d80b8004c03040620121028802e40948146028a006401a013e027e0004002000e⟩, ⟨0x2a108003c41900c004c0120080019,44,0x2803800a300e401cc049801602ce043c06d00fb00fa05cc0b8800402dc02840348166000203d802d013a027802d400700ea018c048c0a301450286050400c8034027c04fc06e816102ba01ac034006a⟩, ⟨0x1af5d1f0a802000f106803341900c004c021c0980400168094032014,33,0xcf00da036805d0137002c03d807900f4017c019c03a813b00c4018c02a005300aa0024004000e01d403180918146028a006401a013e027e040406e8144⟩, ⟨0x6b242000ec066831014008c03c8164098019,8,0x21e01c8048809e007e01040a18093⟩, ⟨0x6a773cc25808003c41a00cd06202b414009804381c00d004c01c0090032014,27,0x14002a00be019e030c09b80740162047805d0176002c03a80630124024605180a280190068040406e81440286050407d80da⟩, ⟨0x353ba3e15009602000f1068033415a0a004c021c0d004c0168090032014,47,0x53c05280e901e002fc0678137026604d003a00b1023c01d402900ba00c601900270038006c00dc02b00cc00a6019c0bb80c6027c04fc08f81210248040406e8144016e01c00000146028a050c0a08001001c006407d80da⟩, ⟨0x353ba3e12c04001e20cd05802b414208703801a00980390168090032014,52,0x1f203a405c00bd0036009002180de0206038009c8078026a04d809b813400a401d0058804e023c00e402b00ba0198014c0330067018c047c090814401720490091803400e000000a301450002003800c80fb01b4035004f00e8027c04fc0a18141⟩, ⟨0x353ba3e15009602000f1066830015a09804381a00980400168090032014,41,0x1b0170010c06f011001c001e009b80b1012201b001d001602f20278074017801d4031809080b9024600d009f013f020203740a20161016e01c00000146028a050c0a08001001c006407d80da⟩, ⟨0x1a9dd1f0a802000f1066830015a09804381a00980400168090032014,46,0xa80105017403b4074802500c4021004f015501d0033c04600c300ee04b809b813401e803d405f00f100aa05e806d00fb018c04f809f811f0242048c08080dd0288058405b8070000005180a28143028200040070019⟩, ⟨0x6bd758f98c12e07e02000e807003001520980148080032014,18,0x790090012602e8081003a00500058012810b007802780a20123028c051400c80dd⟩, ⟨0x1a9dd1f08c445a22811086f82000f1070834019a0c406002a4140098044021c0c204c01680a4032014,45,0xee01a20324074806200ce036c062802e0046009004980e701cc01f00890111017002f0013804301bc03640678151018c047c09080b9024605180a28034027c04fc08080dd0288000400700f502860504099012b⟩, ⟨0x8003c419a0c8060026009804802000b4032014,56,0x240046c04c009d0124024c0140017007605f4034817c027204c80960136027004dc099813401e803d40788055018004ec07b017b00e000000ba814000de031007500c6024205100918146028a050c0a08019006804f809f80dd02c20574035806a02e800040070068⟩, ⟨0x6a774242a012e09202000f10680334140087020006402a00c,19,0x4e006800f402a203c403700c0027604040a201430282018c00280d900860010007013e⟩, ⟨0xd4ee84854024808003c41a00cd05a828010e04c020006402a00c,29,0x115021a0480058007901f404e0098012d01ac035c07080fb01ec05fc0908144028602dc01480d901c6010c002013e012200180070141⟩, ⟨0xd7ae7985401f008003c41d80d00668300130068030810005a019,12,0x6402e802a006c023c03d00598144028c051401a00b7⟩, ⟨0xdb3e8f843a128078839c19e0a8050821c0d0024,12,0x17403c0065806600c801400278054018c04f809f80cd⟩, ⟨0x4001e20cd064030013004c024010005a019,51,0x2300ab008401ea060808e010c025601e003d0138026e04cc09a018101f603d8085809e01d003500c000e301b2010c048806200c600100030005000e05f809f013f028804900a301450286050406e816102ba01ac03500b702e800040070068⟩, ⟨0x6b2747c2580f883c419a0ad054821c032015,14,0x8e015601e602440310006000a003809a012b027002f807a8143⟩, ⟨0xd64e8f83e2100078834019a0c8054826010e04d024010005a019,34,0x90011b01300274034809201260278014001602ae061003380cc00b0031007500c6024205100918146028a050c00c8034027c04fc06e808101ec02080990137⟩, ⟨0xd6488841d80e805a82b409a02400a0030010006,10,0x5180f8001801c00488000029005180a28143⟩, ⟨0x1ac9d1f07c42000f1068033419009804381c00d004d024010005a019,35,0x48008380af021002440030186023c02e8032003800ce013c0280008007201500c28139026c04d009f013f024205100920146028a050c00c8001001c03ec07b0082⟩, ⟨0x2000f10668320180098024010005a019,29,0x3800a0002005d0054023c03d0059818701f603d80410183001c04f809f8144024805180a28143028205840ae806b00d001a805b8174⟩, ⟨0x3617af5cf309203e0100078834015007003400b4032006,16,0x23c02e8059003800c60140004003500a803c40908124028c05140808144⟩, ⟨0xd7a87c02000f106802e016a0ad0548298110070,3,0x47005600ad⟩, ⟨0x3e010007c83c41980c806002a413004802000e4052019,35,0x2440a9806902a8042c03700f603140320031006300c800d801b8067027e00380938146028a037403e80be015402cc07a8143028205840ae806b00d001a805b8174⟩, ⟨0x3e010007c83c41900c0054829813004802000e0068019,27,0x2440a980690074042c03700f6031403c80310063027e048c0a3014501ba05840ae806a016e05d005f006801ea050c0a0806b⟩, ⟨0xf804001f20f1064030013004802000b4052019,45,0xff00c00480028811d0144028c0060000000a0630029004d031604840a20124028c051400c800100fa062005980b401ea062406e813e027e05080a0006f028605040b0815d00d601a805b817400ac00200070068⟩, ⟨0xd7ae8481e20ef0768190052027,9,0xff00c00480028811d0144028c0908144⟩, ⟨0x7c02000f1064030013004802000b4052019,43,0x10800200130000021400600a4031c013401c00ba031a002002b0144024805180a280190068000403e8188016602d007a818901ba04f809f800e028405000378143028205840ae806b00d001a805b8174⟩, ⟨0x3e01000788320180098024010005a019,30,0x570120023803f405680f6027601540c780b301ea06240a1014000de003809f013f024205100a1814101ba05840ae806b00d001a805b8174⟩, ⟨0xd7a89744b01a807883b4152087,8,0x194047006900fc01de02f807a80f6⟩, ⟨0xd7ae8f84b01a8074039c15a0a9043813405a019,14,0x50018002803100a202ac029c0a301450032000400700be⟩, ⟨0x1bd7cf30a804b024806602b809a03000c8054018006,8,0x26022002100630008001400c8034⟩]
def os : List (Nat × Nat) := [(348,0x6a7747c24808003c41a20c004381a4052019), (349,0xd4ee8f81e20c8060021c0d2040), (350,0xd4ee8f854024808003c41a20c004380b4032014), (351,0x6a7747c2a012404001e20d1060021c05a019), (352,0x353ba3e15004001e20d1060026010e019), (353,0x353ba3e08003c41a20c004c021c0d0019), (354,0x35eb9e6132096049010007883b81c00d5068030015a0800280134080030016807003200c), (355,0x35939e615089202000f107003401800680268100032006), (356,0x6bd41e20e003f81c40de02d010007401e006), (357,0x35922a108003c41c00d006682600d004c0100074032006), (358,0x1a9dd090a842000f1070034018009804381a0080019), (359,0x35eba3e12c04001e20e106a833414008703400e405a019), (360,0x347c11808003841b80d0056827413006001c006402c006), (361,0x3593a3e12c04001e20ee070834019a0ad050027413008703400b4032016), (362,0x1bd7cf3026010e05502680b4032016), (363,0x1a9dd1f09602000f1070834015a0a004c021c0d005001800b4038019), (364,0x1ac9d1f09602000f107083541a00cf06682b414009d04c021c0d004e02600b403e019), (365,0xdebe7982000e106682c013a098047021c0d006002a80e005a019), (366,0xd4ee8f84b010007883841a00ad050026010e07103400b4038019), (367,0x1bd7db3e8f84b010007e83b01b80cd056821c0d004c01c80b4032014), (368,0x1bd7db3e8f854210007e83c41c20cd050027c1300870340154032014), (369,0x1a9dd1f0a842000f1070835014009804381a003a019), (370,0x1af5d1f021c0fe071034013405a025), (371,0x1af5d1f04001e20e106a834015a0a004381c40d006002680b403a019), (372,0x2a108003c41900c004c0120080019), (373,0x1af5d1f0a802000f106803341900c004c021c0980400168094032014), (374,0x6b242000ec066831014008c03c8164098019), (375,0x6a773cc25808003c41a00cd06202b414009804381c00d004c01c0090032014), (376,0x353ba3e15009602000f1068033415a0a004c021c0d004c0168090032014), (377,0x353ba3e12c04001e20cd05802b414208703801a00980390168090032014), (378,0x353ba3e15009602000f1066830015a09804381a00980400168090032014), (379,0x1a9dd1f0a802000f1066830015a09804381a00980400168090032014), (380,0x6bd758f98c12e07e02000e807003001520980148080032014), (381,0x1a9dd1f08c445a22811086f82000f1070834019a0c406002a4140098044021c0c204c01680a4032014), (382,0x8003c419a0c8060026009804802000b4032014), (383,0x6a774242a012e09202000f10680334140087020006402a00c), (384,0xd4ee84854024808003c41a00cd05a828010e04c020006402a00c), (385,0xd7ae7985401f008003c41d80d00668300130068030810005a019), (386,0xdb3e8f843a128078839c19e0a8050821c0d0024), (387,0x4001e20cd064030013004c024010005a019), (388,0x6b2747c2580f883c419a0ad054821c032015), (389,0xd64e8f83e2100078834019a0c8054826010e04d024010005a019), (390,0xd6488841d80e805a82b409a02400a0030010006), (391,0x1ac9d1f07c42000f1068033419009804381c00d004d024010005a019), (392,0x2000f10668320180098024010005a019), (393,0x3617af5cf309203e0100078834015007003400b4032006), (394,0xd7a87c02000f106802e016a0ad0548298110070), (395,0x3e010007c83c41980c806002a413004802000e4052019), (396,0x3e010007c83c41900c0054829813004802000e0068019), (397,0xf804001f20f1064030013004802000b4052019), (398,0xd7ae8481e20ef0768190052027), (399,0x7c02000f1064030013004802000b4052019), (400,0x3e01000788320180098024010005a019), (401,0xd7a89744b01a807883b4152087), (402,0xd7ae8f84b01a8074039c15a0a9043813405a019), (403,0x1bd7cf30a804b024806602b809a03000c8054018006)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 348 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1e90f447963b11d48e7c70436d1b38d906c03571a20ce867232618e0c6c4b625911d88e44701e20f007683a01ce0e586f837a1b50cd863025c11008304041c20dc061030015c0a8051828814009b049824008c04502200d0066030011808003e01e00d004c022006 else (if page<2 then 0x5f0af6d79abc85dcaeb9754ba15cfae6970eb795b6adad6d2aa2500267131698a4bfa5f92fa97c4a5a5192328c84442218fd87d23bc1da8eaa75138f1c48e1c6cb31197d4be45ee2e8969cb0a52b2951494a464ec273916089644922010f886a41520a101c7b63d5 else 0x83ec1f20e500f8063ff1f98fbe7de3e99f2cf827c03d4de9cf3d79cbcd1e58f127783b95dbeec0750ba59d12e7c7333955c48e156fd3765b6ada86d2b685b32d856c135fda7ed3b69833f99cccca660b26d8f0c6b6303141896c47615307d82cc11601b005800bea)) else (if page<4 then 0xa23510a869431a17509e84b422a0f50628194059f24f867ad3b09d54e8e7293899c3cd6e6a33449954c7660530097fcbfa5ef2f29784b9252922a8ea46fe3631af8ce466e3051788a8452e29312f89744a621d0fc87ac3ca1e10ef87743a21650ac855428a10107f else (if page<5 then 0xbec5f5af9b7ccbe55f16f777acbd5deaaf537a8bd3de52ed1767bb25d8eec373eb895bdadad6bdb45d8e2c6162bb0c580abf95f5af35756b735b1ac2d5f6af7579abad59eac155eaad555aaa154eaa6d532a81500a6852ea969492a43d1d68e7470a34d1828a544b else 0xc74e3a31cf8e6c72636f1b18d2c67e31b17b8bbc5d62e71718b6c5ae2d315b8a1c4e5fb2fcb7e4bf0df82fbf7de))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 7, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6125 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 327) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6125 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6125) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg327 : ∀ k : Fin 2, 6226 ≤ seedRef (327+k.val) ∧ seedRef (327+k.val) < 6310 ∧ seedMask (327+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (327+k.val)-6226) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 327 ≤ i) (hi : i < 329) : 6226 ≤ seedRef (i) ∧ seedRef (i) < 6310 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-6226) := by
  have h := origin3Pg327 ⟨i-327,by omega⟩
  rw [show 327+(i-327)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6226 ≤ i) (hi : i < 6310) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (i-6226) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 6226+(i-6226)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt3 (i-6226) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg329 : ∀ k : Fin 19, 6310 ≤ seedRef (329+k.val) ∧ seedRef (329+k.val) < 6378 ∧ seedMask (329+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (329+k.val)-6310) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 329 ≤ i) (hi : i < 348) : 6310 ≤ seedRef (i) ∧ seedRef (i) < 6378 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-6310) := by
  have h := origin4Pg329 ⟨i-329,by omega⟩
  rw [show 329+(i-329)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6310 ≤ i) (hi : i < 6378) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (i-6310) := by
  simpa only [show 6310+(i-6310)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt4 (i-6310) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6378, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State4) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs327 : i < 327
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs329 : i < 329
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin4Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 56 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh5) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 56, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<56) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<56) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State5]
  by_cases h : i<6378
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6378 < 56 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6378) hj
    change Sat f (wantedMask (i-6378))
    rw [q]
    exact outGood f good _ hj
