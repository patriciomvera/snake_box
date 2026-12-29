import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x6f5c08802400a0030010006, 0xdeb811006a02d00c8030010006, 0xdebeb1846010007883a01b00d006482b41520700120050010006, 0x6f5c0ca0440148050018006, 0xb401a006, 0x11401a006, 0x13401a006, 0xe806402a006, 0x1a806402a006, 0x11402a006, 0x1b0a08c036419209901c007c032006, 0x198c08c02600b00350148080032006, 0x37af9e604c01600a00380180080032006, 0x19e608c02600b003f01c0080032006, 0x37afa9a12e02d00fa0380168090032006, 0xdebea6813004901c00c0032006, 0xd4d046013005801c00dc040006, 0xd4d66304b80e004c02000f207203501a00c204001800a4048006, 0x1680a404a006, 0x1a80a404a006, 0x3280a404a006, 0x4900e006000a404a006, 0x11404a006, 0x4b015806c01e00b4052006, 0x32812408a006, 0x29006702c0134092006, 0x29006802c0134092006, 0x53019806c030815409a006, 0x10e007, 0x6f5c0a00300100038018008, 0xdebe84811e0870280080018008, 0x6f5f5e99e60e403c41d00d8068032415208804381580a80480180090032008, 0x1bd7d6367983900e806c03541a00c9054822010e0480180090032008, 0x37afb0ad4d03c41b20c905682a413208701c0090032008, 0x6f5f615a9a07c03641a00c906002e01520990438090032008, 0x52009, 0x37ae055028013c088030012008003200c, 0x9603040d804101a80b404800c, 0x353412c05601ac04800c, 0x6200d, 0x6f5c0bc03e010007c02c00e, 0xcf3050018008002080e005a00f, 0xa200f, 0x4600b0038010006402c014, 0x460130038010006402c014, 0x46013005801c0080032014, 0x46013006102480e0032014, 0x4c806402e015, 0x5200d006102c012402e015, 0x12a015, 0x46013005801c0080032016, 0x2b807c032017, 0x1bd7d4d01700a003501800b4032017, 0x12e017, 0xa0030010004101e00a4040019, 0x6f5f6140f007403801b00c906082a413006102680c0040019, 0x37afb0a07403801b00d7064830415206102680c0040019, 0x6f5f6140f007403801b00d5064830415209803080c0040019, 0x2f012804001e40ce05801800a4048019, 0x1af5cf303e01c00870308140052019, 0xbc02000f20740340160052019, 0x3617a9a0bc05001f00e606001a80d006602c00e005a019, 0xbc02000f2068032816006a019, 0x2300980308154070019, 0x12e05e01000790328154070019, 0x6f5f617a9a12c83c01d00e606002e0070019, 0xdebebd02000f907903c01d40e807283801a80c10548184080019, 0x308164092019, 0x5801c00800308170092019, 0xdebebd02000f907903c01d40e806a03241700a903081640a8019, 0x3081640aa019, 0x3081640ae019, 0x3c81840b2019, 0x3593a3e07c03c41a00a004c821c0d2019, 0x67984b80f106882a410e019, 0x920132019, 0x6a6803c01c, 0x679813801c, 0x2080f405a01d, 0x17407a01d, 0x3534248070030007a01d, 0x5801c006102b815409e01d, 0xcf3028813c01e, 0x17c07e01f, 0x1bd703281600a004901c00c0052020, 0x347c2480a003801800b40400104052020, 0x37afa9a07003001300800348140052020, 0x25c12405001c00c0040010405a020, 0x6a682800c004000f0070020, 0x50018008002080f8070020, 0xd4d04601680980438160070020, 0xd4d04601ca0a504c0160070020, 0xb0038010006102c015c09e020, 0xb0038010006102f01600a0020, 0x6a680c2021, 0x4a00d003801800a404c024, 0x29012803381840b004901c00c0052024, 0x2e012807802000e206702800e0052024, 0x14a025, 0xd4d68484b21b40798304170025, 0x3380bc052027, 0x14e027, 0x6798170028, 0x15005c0100071033814005e029, 0x1a4062029, 0x6f5f5340c0040010406a029, 0x2900790308124088029, 0x3c81a4092029, 0x2c4092029, 0x7482a414e029, 0x8841d80ae056829011802c, 0xd4d09904420fc07303901780b805a829014402c, 0xd4d03f41cc0e406082d414402c, 0x6a6815802c, 0x6a682800c003e818407002d, 0x3881b409a02d, 0x97015a02d, 0x684815c02e, 0x6a6815c02e, 0x6202f, 0x82031, 0xa2031, 0xa800e2031, 0x788344152031, 0x6848158031, 0x25c0bc01fc0f205f02c0150070034, 0x1b407a02f01700b505682a4128034, 0x6a68168034, 0x4ca034, 0x6a6816c036, 0x3c81dc0ce037, 0x5e0100079032816008a038, 0x2f007903981a00b0038, 0x5e010007903b01a00b0038, 0x2f008003c81cc0b0038, 0x353425911485001d00c005c02d4100038, 0x172039, 0x1a12066823408203d, 0x17a03d, 0x35340a9053821c08203f, 0x1fc0ee03f, 0x17e03f, 0x19e6cc609702300e004c01600ae040, 0x3520ff07883a01a00c105c021c0e0040, 0x6a6838010005e02e0140040, 0x4900e507002a414a040, 0x6a68180040, 0x4081c40c2041, 0xf807802040c2041, 0x1b0b07802040c2041, 0x1b0b07c0380102041, 0x924182041, 0x974182041, 0x994182041, 0x29006802c0140092044, 0x1fc0da06602a0130090045, 0x18a045, 0x29006802c0140092046, 0x18e047, 0xd6307201d00d8044021c09c048, 0x6a68190048, 0x1840a2049, 0x192049, 0x358c0e806c03241600a004e821c09c04c, 0x36140d806482c015a0a004381580a804c, 0x1ac608003c41d00d006402e015a0a9050021c0e004c, 0x11683b01c80d006683201600ad050022010e04c, 0x36140d806a832418c0b0056828010e04c, 0x3b01b80d006683101600a0047023011004c, 0x1d80e806c033819a0c9062023011004c, 0x6b1819804c, 0x1840a204d, 0x6b1819c04e, 0x6c2819c04e, 0x1840a204f, 0x1b0acf305801b20c904c82000c2050, 0x1b0b07802000d6050, 0x4081840b2051, 0x1c40c2051, 0x1ac806703300c2051, 0x1af4d6387201d00d0064821c0ac054, 0x1b0a06c83240ac054, 0x6c281a8054, 0x6c281ac056, 0x3f81e40ee057, 0x5801c008003081780b8058, 0x4081840ba059, 0x1b2059, 0x1ba05d, 0x36159e6047821c0c205f, 0x3534060, 0xdeb83a01c00d8068032418c0a20500238110061, 0xdeb87241c00d0051028011c061, 0x6f5c4620e0068028011c061, 0xd7a83c0152061, 0xd8503e4192061, 0xfc07c03901a80cc064, 0x1f00e607201e00cc064, 0x1b0b07c01e00cc064, 0x1b0b07303900cc064, 0x36160f803f01f00f0064, 0x162064, 0x1d40da065, 0x3e81e40ea065, 0x1ca065, 0x36cdb3707503980d4066, 0x6bd41cc066, 0x1d2069, 0x1da06d, 0x4001e20ec07403401700a90530290110070, 0x24808003f41e20e807283401700b50548298110070, 0x4421f00db04001f80f106803041700b7053028812c070, 0x2000f107283601a00c905c02b4152070, 0xf804001e20e506802b4152070, 0x780380152070, 0xf803fc1e20ec0740340160070, 0x23008003f81f80f207883a0160070, 0x11803fc1f20f10728340170070, 0x36ca10107c83c8182070, 0x3e00f107583a01a0070, 0x7c02000f107603a01a0070, 0x7c02000f107703a01a0070, 0xd483f81f80f207883a01a0070, 0x1b0b07c0380102071, 0xa801e2071, 0x1b6708083c8182078, 0x1b0b07c03981c8078, 0x1f2079, 0x1b0b07303900fc07c, 0x202081, 0x152086, 0x1a00c605802981400960470230110087, 0x1a906802c015a0a004f0238110087, 0x74036019e0c90580280118087, 0x27c11e087, 0x29c11e087, 0x2bc11e087, 0x33c11e087, 0x3dc0fe077839811e087, 0x45a0f807403801a80d00648310130087, 0x8741f00e605f02e016e0a6050027c132087, 0x37ae0f005c02a4132087, 0x3b01a00cd05e02c015c0ad0538290140087, 0x6a01d00b805782a4148087, 0x5782a414e087, 0x5b82a414e087, 0x31c14e087, 0x37ae0f006402e0152087, 0x1f20f106482e0152087, 0x37ae1a907802e0152087, 0x12c02e0152087, 0x67832418e087, 0x6b832418e087, 0xd483c81e20ea06c0354192087, 0xd403a01700b00548298148088, 0x7201d00d00648318188088, 0x7201d00d80680324188088, 0x11803a01c80d0066032418c088, 0x152089, 0x8841b80bc050027412808c, 0x11e08d, 0x33415a08d, 0x28413a095, 0xa8035010007c83a01ca0d506482e0152098, 0x492098, 0x6a68142099, 0xd403a016a0b00548298148099, 0x6c8354192099, 0x6c835c192099, 0x679813c09c, 0x6082f415a09d, 0x6a681820a1, 0x2a011603c81e20e807303901a00a2, 0x4600f207503981c80a2, 0x22107e83981c80a2, 0x22107f83981c80a2, 0x679b31a0a2, 0x1520a3, 0x6a01e20c905c02a414c0a4, 0x13208841e80bc05c02d816a0a4, 0x9903680f305e02e016a0a4, 0x5a82b41520a5, 0x7282b41520a5, 0x150039416a0a5, 0x3b41ca0a5, 0x6a01d00b805a82b41520a6, 0x8841e20e506a833416a0a9, 0xf907983c41700a9, 0x7483941920a9, 0x7883a41920a9, 0x19e612e03c41a20a9, 0x7883a41ca0a9, 0x7c83a41ca0a9, 0x7c83c41d20a9, 0x4ba0ac, 0x6082f416a0ad, 0x7883b419a0ad, 0x7883b41ca0ad, 0x1e20b1, 0x8002020fe07e03e01c00c0, 0x26412e09201c00c0, 0x8083e41e20c1, 0x7283341920c5, 0x3b41ca0c5, 0x3d41ca0c5, 0x3c41a20c9, 0x7883b41ca0cd, 0x6bd41cc0e4, 0x1d60e5, 0x7e83c41da0e5, 0x1e60e5, 0x11803f81f80e5, 0x46010107c83c81e20ea, 0x23007f03f01e40ea, 0x8083f41f20f1, 0x8083fc1f20f1, 0x1fe0f3, 0x4041fa0f5, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae161, 0x37ae171, 0x37ae179, 0x4381a9, 0x4401a9, 0x4441a9, 0x4581a9, 0x4621a9, 0x4501b5, 0x4581b5, 0x43a1b7, 0x4621c1, 0x4401c9, 0x4601c9, 0x4601ef, 0x4401f1, 0x4461f1, 0x4601f1, 0x450201, 0x9744b2249, 0x4ca249, 0x542259, 0x34259e7, 0x347da13, 0x3535a3f, 0x3615ac7, 0x35e9ac9, 0x366db0b, 0x36c9b0b, 0x35340e1, 0x6a682800c003f810407002d, 0x37afa9a08003c41d80e8068028011c070, 0x36160e607201a4092029, 0x1f00e607202040c2041, 0xd4d09202800f807303901800ac, 0x1bd7d4d04001e40f107403981c80d0051028011c070, 0x4ba10007883a01a00b8054829814008e, 0x36160f80730390102061, 0x1b0b0a403e01cc0e40308124070029, 0x37afa9a05601c80e00580260124070030014809c04800c, 0x1bd7d8583e01cc0e404001a00b003801a80b4052006, 0x6f5f617a9a073039010007903401600a0038, 0x3e01cc0e403501a4092029, 0x37afa9a12c83c41ca0d406683241520a0, 0x35342480a00300158080, 0x23008083c41ca0c1, 0xdebea681e20e505c02a411e050, 0x6a68490140060020007002f, 0xd4d09202800e806803001700af0548280100038, 0xd4d09203500e807283001700a904001a0070024, 0xd4d0398170018, 0x361617007c03c0100078032018405a029, 0x46010007903c41d00e607203401600a2, 0x1bd7d4d02d00fc07c033019008203001680a404800c, 0x1bd7d4d03981700a8, 0x35340f107403401700ad0548298080034, 0x1bd7d4d0398170039, 0x6f5f5340f007303901920b8, 0x36160e607201e40d2029, 0xd85ea682800e6072030010007903b81d4070029]
def ts : List Step := [⟨0x37afb0bd4d03c41d00e607203401700ad04001e4080024,20,0x2f600f803280c700be00e809f814602f401e40b6817e00cc05680ad815c009002f80bb017c⟩, ⟨0x1bd7d85ea681e20e807303901a00b805682000f2040,22,0x40808201ea031c0bd80140026060000e00e602f402140bf006602b4056c0ae0146009002f80bb017c⟩, ⟨0x6f5f617a9a07c03c41d00e607203401700ad,40,0x29003f803780f5024e0464040807000b4004003a004b0132026004b818102fe021401e017e009005a4071005e017c01980ad015b02b805d809f0141028c040808a801c01cc05e80be012a⟩, ⟨0x37afa9a07c03c41d00e607203001700ad,39,0x4ac06c0112022604600a5814802ac053007f00870232022c03f808001140164034803602ca024802f00be02c201980ad015b02b805d80a08102022a05f009500e002b203e8073017a⟩, ⟨0x37afa9a11884001a00c105c02b410e040,12,0x21a043807500900182053c0ad015b02b802f80b0810f⟩, ⟨0xdebea681cc0e406482e015a081,54,0x4700b5004202ec0b400020010004c0bd801b01ec02a808080ee0250034009e00dd01b805e00aa81520308059407280be02c2008c0330176027c050c081001c022804540ad015b02b805f009500e002b203e80ae81820262043c0c1812101f003980bd017d⟩, ⟨0x37afb0ad4d03a01b00d0064828814008804382000b0050,17,0x5c016e027c07e00c0017e02f402e815a02b6057002f00be02c20510051015d⟩, ⟨0xdebec2b5340f106c03241820ad0548164060019,12,0x7002dc0520047008c017805f016101cc04a8090810f⟩, ⟨0x36140e806c03241600ad050021c0c2051,7,0x3a408280ad015402b8055815d⟩, ⟨0xdebec2b5340f106c03241820ad0548200032008,21,0xbf003c03f001380b7030e011c0c3018802b6057002f00be02c20398081011502540484098810f⟩, ⟨0x1bd7d856a681e20c906082e015a0a904c8200070019,29,0x12801e403d009380aa02f601fc055801300c402bc0108097009602f80a2001c01cc04a8090813102ba043c0c4802300cc05680ad815c⟩, ⟨0x6f5f5340e607203241700ad,30,0x260007006602d40168032007e062805d8189030a060c0c1005e017c008c033015a02b605700bb013e003805f007c00e6024205e8098817d⟩, ⟨0x37afa9a0e483701a00bc051028013a094,6,0x8201030180054005f0161⟩, ⟨0x1bd7d85ea681f00e807303901a00c905802b014408804380e0052019,67,0x39c07d80ed011202b005500b4031800440178035017800a005c804c009a023005c007d0114001c01880e4002e000c08780cb0194020c0200065015c02ac015003d018e05b002f816d010a00f001d017e010c01200b480e200bc02f80b0813f028205100a3011402b404cc093007c02b60570013000402800048038801c⟩, ⟨0x6f5f5340e607203241800b8,41,0xa3015c02ac0268022021200740270108005200d80b281660124017805f0023028201f0009000400e200700ae818d031604c409080f8025405f40be0115020403980bd017600cc05680ad815c⟩, ⟨0x6f5f615a9a07403601a00c905482800a00300120064018008,19,0x9005b009c0040040004f80c0003c05680ad815c00bc02f80b080e602040454051015d⟩, ⟨0x37afb0ad4d03a01b00d006482a41400300120064018008,13,0xc001da027c05680ae031e02f80b080e602040454051015d⟩, ⟨0x1bd7d856a681d00d906803241440a004c822010e0380120064018008,24,0x1fe03ec04e00ad0180000002880ea000e02dc05b005200980430085800a02b4056c0ae00be02c204f80a2001c⟩, ⟨0x37afa9a07303901920b8,38,0x260007006602d40168032007e064405d8190021e06380c68004002401f0038818b0262048407c012a02fa017805f002300cc05680ad815c02ec04f80810115003803980bd017c⟩, ⟨0xdebea681cc039,2,0xbe0088⟩, ⟨0x6f5f617a9a07c83981c80b8,43,0x3680b3809200f601e00300109018e00780170018002c0014004809a02c8058002f013f027c05080c9802300cc05680ad815c022a00700508043014002f80bb00e002b203e808f812501ee0648073017a⟩, ⟨0x1bd7d4d04001f20e607202e015a099,31,0x780030167014a01780118066022a007005080a0017c03800ac811f024a05740ca01090244055c025817601f403dc0c900e602f405680ad815c⟩, ⟨0xdebea681f20e607203001700ad,36,0x23a022c03f80de00b201a409d813a01ca065409101570096003c03c009200bc02f80a0819300cc05680ad815c02ec007005000e002b203e808f812501ee0648073017a⟩, ⟨0xdebea6813004901c00a4032006,10,0x180068006400b8007805e027c050802180be⟩, ⟨0x6f5f5340f907303901700ad,16,0x25a06540cb00f7032e02800c9001c01cc05e80bb006602b4056c0ae0193⟩, ⟨0x37afa9a07c83981c80b8,36,0x1b604440aa80c1003c00100388198024a047c02f01610046045405080be01c00564084812202ae012c0cb80a0003801980c9817601f403dc0c900e602f405680ad815c⟩, ⟨0xdebea681f00e60720300092019,17,0x4c00a6013c02c805d00b001100b2809200bc05840a081440326028402180be⟩, ⟨0x2900f807303900c80580268124052006,4,0x18a01ac00c801a⟩, ⟨0xdebea681d00e607202e015a030,55,0x1a8062809c00c002a003180bd017804400a6805d008802980728128020a0294055019b00a801780b0813f0288040808a80a100d8010c0700159021204880ab804b032e007007d00f701cc05e80ae816a0284064c033015a02b6057005f019a033202800c90176⟩, ⟨0x6f5f58da9a06802b415204901c00c4052019,31,0xd401580e7020a002404f00aa01e8026804e801a00ea00780340077004e056c0ae005e027c05080118102014201b002180be0212065c00e00e6⟩, ⟨0x37afa9a07303901700ad,47,0x39c01a801e00560014004809e020a026804e80aa00da033c0cd819c00a8067402f013e00460408050806c0086042409101570096065c00e017601f403dc073017a02ba05a80cc80a0032405080c9806602b4056c0ae00be⟩, ⟨0x1bd7d4d03981c80b8,38,0xb5805f010805b8062819b004c018002a0004002401f0038819e0332038002180a101ee02800c9005e017c04fc0a00142028c064c033015a02b605700bb001c02b203e8073017a⟩, ⟨0x37afa9a07c83c01ca0c105c02a4102019,17,0x42020e024c072815901f404d009b0124018402f806b016101e203dc07c80e6⟩, ⟨0x6f5f5340f907803981700a4,42,0x22810701c2033403380b0034001d8020815f001803cc061803f016401e807c80f701e20358061005e017c058409f0145032601980ad015b02b805d800e015901f4039809a013601c604900cf817a⟩, ⟨0x37afa9a07c83981700ad,33,0x13802c603040910157009604240b901970142028009480f801c0068408d00be02c2064c033015a02b605700bb001c02b203e80730134026c04900cf817a⟩, ⟨0x37afa9a07c83c01cc0b8,48,0x2f2026c03980610002009404a800e00fe0104048811b0186065c01f81080164068407b80f101ac02f80b0813f027c05000a2819302ec008c0ac80fa019804900cf812600f80048033015a02b60570002007103440070073017a⟩, ⟨0x1bd7d4d03e41cc0b8,34,0x9a8163027204e006c80c1021205c80cb80a10140048807c00e0034604980d10124017c05840c9806602b4056c0ae01760038056407d00e602f404d009b019f⟩, ⟨0xd4d09202800f8078030007002f,4,0x12805cc04900be⟩, ⟨0xdebec2b5340f007403601920c606082c015a0a904c0150060019,8,0x14e00dc05b005e017c0584073010f⟩, ⟨0x37afa9a07c03c01ca0b805682a4070019,39,0x19c06300df034c069407b007601fc03cc08d0141028a019808100c9019803e4084003f027c048007b80bb00900030078801c00f4056407d00e6016403580b0805e02b4056c0ae00be⟩, ⟨0xd4d097049014007c03c018002d,6,0x4a00570124017805f0161⟩, ⟨0x1bd7d856a681e00e806c03241820a904c0150060019,5,0x39016c017805f0161⟩, ⟨0x1bd7d4d03e01e00e505c02a4070019,33,0x17701be06a40d40071024c069c02400bb0240003001f8108016401e807b80f101ac017805f0161027c05040a2806602b4056c0ae001c02b203e807300cc⟩, ⟨0x1bd7d4d03981a00c005c02b413208e,48,0x1e0045c0740147029004f408501370116023403f808a01ae0164034805802aa0394060816300bc02f80b0814100cc05680ad815c0204032406600e002b203e80730123023404a40d501a402f4064c0cf810902b0012c0bb0092⟩, ⟨0xec07402e01600ad054829011e02c,8,0x29003f803700eb01d804100730102⟩, ⟨0x6f5f5340e606802e015a099,26,0xb881ab0182058c0d6007402ae012c08480be02c2032406600e002b203e80730123023404a40d501a402f405d80c9819f⟩, ⟨0x1bd7d4d03e01ca0c906002e015a0a904c0140070019,35,0x5d40a5805602a2039400f80d4008e02ec006003b00bc008c08100e002b203e809180a2026206a801f813e017c0054084006602b4056c0ae001c01cc058403c0092⟩, ⟨0x6a682300f807883941a00ad054826010207002a0144082038,15,0x478055015300b402d80ae80d501620258072805e02c2039805580be⟩, ⟨0xdebea681f00e506483001700ad0548260070019,46,0x9800ef00fc03f40a50106029802ec0798174009a021c006807500a0022802a805900d205cc02c01af035c024802f0161028201980ad015b02b8007009a013601c0056407d00e60246046809881aa021000fc09f00be⟩, ⟨0x37afa9a07883b01d00e5068030411c070,6,0xb880c102c602f80b0810f⟩, ⟨0x37afa9a07303241700ad,25,0x1710296034407f00eb036206c00d681310204032406600e002b203e80730123023404a40d501a402f405d80c9819f⟩, ⟨0x1bd7d4d03981700ad,20,0x94055c0d6804b032e02800d9006602b4056c0ae00fa003803980d501a4033e05e80bb0193⟩, ⟨0x6f5f615a9a07c03a01a00c906002e0152099018009003200c,9,0x220320008c033015a02b605700730109⟩, ⟨0xdebea681f00e806803241800b805482640d406401c00c005a019,23,0x310043003a0090032004b01b402c401c804900be02c204fc0a08146002401980ad015b02b8001000e00e6⟩, ⟨0xdebea681e20e506803241820b8054828011c040,20,0x22c03d804780ff026e047009781350362030006080be02c2040808a80e002b203e80730123⟩, ⟨0xdebea684b20f1072833819a0c9054826411804c,8,0x21602a40b78132025c04080918109⟩, ⟨0x37afa9a0730324170099,44,0xc8017c067004902bc02cc0db80ab00ec05c807600ed020806d804b81b50096042405f013f01f40330091807c024404980d501a4033e05d80c98026000805000090071036601980ad015b02b80070073017a⟩, ⟨0x37afa9acc6030015809801c00a4032006,20,0x6802e8058802c00160020040012c02e0017805f0161027c0504093007100f8056c0ae0108⟩, ⟨0x6f5f5340f807283401920b8054828013005001c00c0048019,24,0x3e011c05d80c0001800ec0b9005e02c2008c033015a02b6057008101150038039809181aa014400fc09f00be⟩, ⟨0xd4d04601e20e506803041700a904c0160070019,30,0x6980d202e205500a7014b0292051c0a400fe01ea00d4040805b00b400c8008005e017c040808a801c01920330070015901f403980918108⟩]
def os : List (Nat × Nat) := [(384,0x37afb0bd4d03c41d00e607203401700ad04001e4080024), (385,0x1bd7d85ea681e20e807303901a00b805682000f2040), (386,0x6f5f617a9a07c03c41d00e607203401700ad), (387,0x37afa9a07c03c41d00e607203001700ad), (388,0x37afa9a11884001a00c105c02b410e040), (389,0xdebea681cc0e406482e015a081), (390,0x37afb0ad4d03a01b00d0064828814008804382000b0050), (391,0xdebec2b5340f106c03241820ad0548164060019), (392,0x36140e806c03241600ad050021c0c2051), (393,0xdebec2b5340f106c03241820ad0548200032008), (394,0x1bd7d856a681e20c906082e015a0a904c8200070019), (395,0x6f5f5340e607203241700ad), (396,0x37afa9a0e483701a00bc051028013a094), (397,0x1bd7d85ea681f00e807303901a00c905802b014408804380e0052019), (398,0x6f5f5340e607203241800b8), (399,0x6f5f615a9a07403601a00c905482800a00300120064018008), (400,0x37afb0ad4d03a01b00d006482a41400300120064018008), (401,0x1bd7d856a681d00d906803241440a004c822010e0380120064018008), (402,0x37afa9a07303901920b8), (403,0xdebea681cc039), (404,0x6f5f617a9a07c83981c80b8), (405,0x1bd7d4d04001f20e607202e015a099), (406,0xdebea681f20e607203001700ad), (407,0xdebea6813004901c00a4032006), (408,0x6f5f5340f907303901700ad), (409,0x37afa9a07c83981c80b8), (410,0xdebea681f00e60720300092019), (411,0x2900f807303900c80580268124052006), (412,0xdebea681d00e607202e015a030), (413,0x6f5f58da9a06802b415204901c00c4052019), (414,0x37afa9a07303901700ad), (415,0x1bd7d4d03981c80b8), (416,0x37afa9a07c83c01ca0c105c02a4102019), (417,0x6f5f5340f907803981700a4), (418,0x37afa9a07c83981700ad), (419,0x37afa9a07c83c01cc0b8), (420,0x1bd7d4d03e41cc0b8), (421,0xd4d09202800f8078030007002f), (422,0xdebec2b5340f007403601920c606082c015a0a904c0150060019), (423,0x37afa9a07c03c01ca0b805682a4070019), (424,0xd4d097049014007c03c018002d), (425,0x1bd7d856a681e00e806c03241820a904c0150060019), (426,0x1bd7d4d03e01e00e505c02a4070019), (427,0x1bd7d4d03981a00c005c02b413208e), (428,0xec07402e01600ad054829011e02c), (429,0x6f5f5340e606802e015a099), (430,0x1bd7d4d03e01ca0c906002e015a0a904c0140070019), (431,0x6a682300f807883941a00ad054826010207002a0144082038), (432,0xdebea681f00e506483001700ad0548260070019), (433,0x37afa9a07883b01d00e5068030411c070), (434,0x37afa9a07303241700ad), (435,0x1bd7d4d03981700ad), (436,0x6f5f615a9a07c03a01a00c906002e0152099018009003200c), (437,0xdebea681f00e806803241800b805482640d406401c00c005a019), (438,0xdebea681e20e506803241820b8054828011c040), (439,0xdebea684b20f1072833819a0c9054826411804c), (440,0x37afa9a0730324170099), (441,0x37afa9acc6030015809801c00a4032006), (442,0x6f5f5340f807283401920b8054828013005001c00c0048019), (443,0xd4d04601e20e506803041700a904c0160070019)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 384 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x22b912486e43321790487ea3f41f98fc46142f41790b505a42aa15389944ae248123890844e1f30f2870c37019c0b805582aa1510a8050823010c070036c1b40cf05c82b41500a5050828013e09c04702180fc07d03d81e80e4066032814009e04e01f00a402e00c else (if page<2 then 0x49ba4351ba8d2468233118a8c444f2269132853415a010fba7d43e91f2cf347513a49cbcdd26d43641a40cc464031498a0bac5ce2e116dcb1a5832b895c0aca5632a69518a8853b28c94089e44e9273936c9a24c425b12a094648f245922491047f23e11c48be459 else 0x71837e1ae2d6e6b23535a82d3f69bb485a2cd09675b3919c0cd76613291946ca262030e180ec066012fd57d8bd75e5af096fcb685a92d2d66ab3358dac39602b0057f2ba9586ac255baaa152ca87519a859416a09502a7f53ea9ea4e1a6d13669af4c9a6052e2938)) else (if page<4 then 0x8aec52a241112888c4021ff0fe87ec3d21dd0ed873437e1890ba85bc28a14309d84dc2660fb05d826c0fe03d005800bfc5fd8fc47d83e45f20f8d7c53dd5ee2f6a7b33d2de82f3f7963c95e42ef3768ba81d30e947483a31cf8e79734397dcbae4771e38e1c66e32 else (if page<5 then 0xad45656afb577ab8d5c2abb557a9ed4e2a6d535a9753969854a4a51d2568fd46fa374ff67b93da9e44f127713b49d9cec27593a99ccce426b33569a94d1e68d33599a4cba6313159874c36619305978cada54b29a94cc9da4df26292e486e36119a8c5c5c22c7160 else 0xd43ea1b50ba7cd3be9cf49ba2acfbe7873b79ccce5653f291946ca1e4e326191cc88642f213907c7c63df1ed8d1c386182e87729b945c92e47720b8fdc7ae31715b89dc3adf96f9b7c5bdad6b6b1b51da36d1768ab37d9bacd966bb35593ac7b627afed7c6bbd5b3))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5934 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5934 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5934 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5934 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5934 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 33, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5934 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 353) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5934 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5934) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg353 : ∀ k : Fin 1, 5934 ≤ seedRef (353+k.val) ∧ seedRef (353+k.val) < 5983 ∧ seedMask (353+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (353+k.val)-5934) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 353 ≤ i) (hi : i < 354) : 5934 ≤ seedRef (i) ∧ seedRef (i) < 5983 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-5934) := by
  have h := origin1Pg353 ⟨i-353,by omega⟩
  rw [show 353+(i-353)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5934 ≤ i) (hi : i < 5983) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (i-5934) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 5934+(i-5934)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt1 (i-5934) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg354 : ∀ k : Fin 1, 6198 ≤ seedRef (354+k.val) ∧ seedRef (354+k.val) < 6255 ∧ seedMask (354+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (354+k.val)-6198) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 354 ≤ i) (hi : i < 355) : 6198 ≤ seedRef (i) ∧ seedRef (i) < 6255 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (i)-6198) := by
  have h := origin6Pg354 ⟨i-354,by omega⟩
  rw [show 354+(i-354)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6198 ≤ i) (hi : i < 6255) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (i-6198) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 6198+(i-6198)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt6 (i-6198) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg355 : ∀ k : Fin 1, 6255 ≤ seedRef (355+k.val) ∧ seedRef (355+k.val) < 6326 ∧ seedMask (355+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (355+k.val)-6255) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 355 ≤ i) (hi : i < 356) : 6255 ≤ seedRef (i) ∧ seedRef (i) < 6326 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (i)-6255) := by
  have h := origin7Pg355 ⟨i-355,by omega⟩
  rw [show 355+(i-355)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6255 ≤ i) (hi : i < 6326) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (i-6255) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 6255+(i-6255)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt7 (i-6255) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg356 : ∀ k : Fin 1, 6326 ≤ seedRef (356+k.val) ∧ seedRef (356+k.val) < 6386 ∧ seedMask (356+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (356+k.val)-6326) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 356 ≤ i) (hi : i < 357) : 6326 ≤ seedRef (i) ∧ seedRef (i) < 6386 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (i)-6326) := by
  have h := origin8Pg356 ⟨i-356,by omega⟩
  rw [show 356+(i-356)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6326 ≤ i) (hi : i < 6386) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (i-6326) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 6326+(i-6326)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt8 (i-6326) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg357 : ∀ k : Fin 8, 6386 ≤ seedRef (357+k.val) ∧ seedRef (357+k.val) < 6445 ∧ seedMask (357+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (357+k.val)-6386) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 357 ≤ i) (hi : i < 365) : 6386 ≤ seedRef (i) ∧ seedRef (i) < 6445 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (i)-6386) := by
  have h := origin9Pg357 ⟨i-357,by omega⟩
  rw [show 357+(i-357)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 6386 ≤ i) (hi : i < 6445) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9) (i-6386) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 6386+(i-6386)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt9 (i-6386) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg365 : ∀ k : Fin 6, 6445 ≤ seedRef (365+k.val) ∧ seedRef (365+k.val) < 6494 ∧ seedMask (365+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10) (seedRef (365+k.val)-6445) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 365 ≤ i) (hi : i < 371) : 6445 ≤ seedRef (i) ∧ seedRef (i) < 6494 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10) (seedRef (i)-6445) := by
  have h := origin10Pg365 ⟨i-365,by omega⟩
  rw [show 365+(i-365)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 6445 ≤ i) (hi : i < 6494) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10) (i-6445) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  simpa only [show 6445+(i-6445)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt10 (i-6445) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg371 : ∀ k : Fin 2, 6549 ≤ seedRef (371+k.val) ∧ seedRef (371+k.val) < 6610 ∧ seedMask (371+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh12) (seedRef (371+k.val)-6549) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 371 ≤ i) (hi : i < 373) : 6549 ≤ seedRef (i) ∧ seedRef (i) < 6610 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh12) (seedRef (i)-6549) := by
  have h := origin12Pg371 ⟨i-371,by omega⟩
  rw [show 371+(i-371)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 6549 ≤ i) (hi : i < 6610) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh12) (i-6549) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  simpa only [show 6549+(i-6549)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt12 (i-6549) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg373 : ∀ k : Fin 3, 6610 ≤ seedRef (373+k.val) ∧ seedRef (373+k.val) < 6668 ∧ seedMask (373+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh13) (seedRef (373+k.val)-6610) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 373 ≤ i) (hi : i < 376) : 6610 ≤ seedRef (i) ∧ seedRef (i) < 6668 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh13) (seedRef (i)-6610) := by
  have h := origin13Pg373 ⟨i-373,by omega⟩
  rw [show 373+(i-373)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 6610 ≤ i) (hi : i < 6668) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh13) (i-6610) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  simpa only [show 6610+(i-6610)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt13 (i-6610) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg376 : ∀ k : Fin 1, 6668 ≤ seedRef (376+k.val) ∧ seedRef (376+k.val) < 6725 ∧ seedMask (376+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh14) (seedRef (376+k.val)-6668) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 376 ≤ i) (hi : i < 377) : 6668 ≤ seedRef (i) ∧ seedRef (i) < 6725 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh14) (seedRef (i)-6668) := by
  have h := origin14Pg376 ⟨i-376,by omega⟩
  rw [show 376+(i-376)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 6668 ≤ i) (hi : i < 6725) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh14) (i-6668) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  simpa only [show 6668+(i-6668)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt14 (i-6668) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg377 : ∀ k : Fin 7, 6725 ≤ seedRef (377+k.val) ∧ seedRef (377+k.val) < 6792 ∧ seedMask (377+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh15) (seedRef (377+k.val)-6725) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 377 ≤ i) (hi : i < 384) : 6725 ≤ seedRef (i) ∧ seedRef (i) < 6792 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh15) (seedRef (i)-6725) := by
  have h := origin15Pg377 ⟨i-377,by omega⟩
  rw [show 377+(i-377)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 6725 ≤ i) (hi : i < 6792) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh15) (i-6725) := by
  simpa only [show 6725+(i-6725)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt15 (i-6725) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6792, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State15) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs357 : i < 357
  · by_cases hs354 : i < 354
    · by_cases hs353 : i < 353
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
    · by_cases hs355 : i < 355
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs356 : i < 356
        · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin7Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin8Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
  · by_cases hs373 : i < 373
    · by_cases hs365 : i < 365
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs371 : i < 371
        · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin10Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin12Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
    · by_cases hs376 : i < 376
      · obtain ⟨lo,hi,eq⟩ := origin13Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin13Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs377 : i < 377
        · obtain ⟨lo,hi,eq⟩ := origin14Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin14Lift (seedRef i) lo hi, ← eq] at v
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
theorem osLen : os.length = 60 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh16) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 60, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh16]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State16]
  by_cases h : i<6792
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6792 < 60 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6792) hj
    change Sat f (wantedMask (i-6792))
    rw [q]
    exact outGood f good _ hj
