import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0xe005, 0x82408802400e8064010005, 0xdeb813c09a030010007c010005, 0x6f5c09e04d0178080010005, 0x4a01500790148098010005, 0x9401a005, 0xb401a005, 0x13401a005, 0x6f5c0a002d014808001c005, 0x37ae06502680a4028005, 0xe806402a005, 0xcf304a015006801a8090032005, 0x46005, 0x1680a404a005, 0x1a80a404a005, 0x3280a404a005, 0x11404a005, 0xa802500a803400a404c005, 0xa802500a803400e0052005, 0x5200ca0580280124052005, 0x6f5f3cc0a804c0154088005, 0x290068026812408c005, 0x2900680308154092005, 0x1ac8d4d85201c20d1034019c092005, 0x35e9a9b0a6035019806c02e014009a005, 0x41004e017007801e006, 0x41804e017007801e006, 0x24c06601b00b804e006, 0x34018c0b0053028012c08e046022010e006, 0x116831814c096047022010e006, 0xe806b83401920a604c823810e006, 0x6c033c1920c4053025810e006, 0x6f5c0a00300100038018008, 0x6f5c0a002f010007c018008, 0x6f5c0c204f0178080018008, 0xdebe84811e0870280080018008, 0x9402a00d00300148098048008, 0x4a015006801b80a4048008, 0x4a015006801c00a4048008, 0x9402a00d003801800a404c008, 0x2500a705281a0052008, 0x5200d00500248118088008, 0x5200d00610248118088008, 0x5200d006502c0134092008, 0x290110048014009, 0x337400b, 0x8640b803c010007402800c, 0x6f5c0b803c010007402800c, 0xd0904b015806c01800a804800c, 0x1e00d, 0x6f5c0bc03e010007c02c00e, 0xa703380fe07102b813c08c00e, 0x13c03e00f, 0x4200f, 0xcdd04a015006801c00b405200f, 0x13c05e00f, 0x1ac8d4d8a804c8258124033809800f, 0xd646a6c2980dd06282340d800f, 0x11e00f, 0x3374013, 0x12a015, 0x4c80e4032017, 0xcf306601b00b805a821c044018, 0x4e00f004001c80d8068018, 0x1a9c0600260080018, 0xe607203841b00d606803381700b0051028013a09904702200c0018, 0x8003841b80d806802e014009904a02200c0018, 0x25d08003c41d00e106c03241700a004c821c0e0018, 0x1b00c605c029814009904b023810e018, 0x1b00d706482e014c0a004c823810e018, 0x7403601920b804c823c10e018, 0x11883601700b5050026410e018, 0x8b41ae0d505c026410e018, 0x492018, 0x1a9c06000e8042019, 0x6798042019, 0x4a015006801a80b4052019, 0x1c80dc052019, 0x3c80e4052019, 0xbc02000f20760340160052019, 0x4c8164072019, 0xb0038010007f030815c0a0019, 0x3c81840b2019, 0x920132019, 0x679803c01c, 0x679813801c, 0x7882c408001d, 0x5801c0080030817809a01d, 0x5801c006102b815409e01d, 0x27c04001f80d805c01e, 0xcf3028813c01e, 0x3f80fc05e01f, 0x3f817c09e01f, 0x679813801f, 0x13e01f, 0xb0038010007f030816009e020, 0xb0038010006102f01540a0020, 0xb003800fe079030815c0a0020, 0xb0038010006102f01600a0020, 0xb0038010006102f01700a0020, 0xa2021, 0x67980c2021, 0x14a025, 0x6f5c0ec06e034019c08c026, 0x3380bc052027, 0x1c80dc052027, 0x3380dc052027, 0xcdd05200d00670268124052027, 0x19c08e027, 0x1dc0ce027, 0x14e027, 0x6798150028, 0x960062029, 0xdeb81b80d006702b811806e029, 0xc90588180080029, 0x290067030815c092029, 0x348194092029, 0x34819c092029, 0x2c4092029, 0x15005c010007f038819c0a0029, 0x4a805c02b, 0x27807c02000f406802c, 0x1ac8d4d83b01a00bc05802b41480a0043813809802c, 0xd0908c41a00c9050023811802c, 0x684815802c, 0x684816202c, 0x4ba02c, 0x5c010007103701a009a02d, 0x3881b409a02d, 0x6c2c1fc0fc07801a00c202d, 0x3881b40ca02d, 0x97015a02d, 0x43a0fe078039819c0be057829811c02e, 0x684815c02e, 0xa804c8258124033819802e, 0x3f81c40de02f, 0xb802000e206e03601a00a0030, 0xda03d01780b805a8290128034, 0x68f8168034, 0x4ca034, 0x99016a035, 0x68f816c036, 0x9240b2039, 0x172039, 0x1a9cd1f830008003a, 0x6a7348203a, 0xfe03b, 0x84010007f03b01b80bc03e, 0x6f5c10007f03b01b80bc03e, 0x6b2018e0c00438138090040, 0x66ec180040, 0x6a68180040, 0x18a045, 0x53819c06e02f013c094046, 0x33815c09e047, 0x18e047, 0x1840a2049, 0x1c40a2049, 0x3081640ae049, 0x192049, 0x52809804b, 0x36817409a04b, 0x3841b00d506683241600a0046022010e04c, 0xa804c8258124023c10e04c, 0x22107f03f01e40d0066832011804c, 0x11083b01b80d0067033411804c, 0x7301d80dc066832818804c, 0xd646a6c19804c, 0x1c40a204d, 0xa8419a04d, 0xd646a6c19c04e, 0x1840a204f, 0x1c40a204f, 0x3f817c0ae04f, 0x3f81840be04f, 0x3f81c40de04f, 0xa8419e04f, 0x6e4f3cc16007f03f01c008003081600ae050, 0x5c01e007f03881b00d0050, 0x1c40c2051, 0x3591a9b12c02340c2051, 0xd7a6b1c1a8054, 0xd7a6b1c1ac056, 0x3f81dc0ce057, 0x1b2059, 0x1ba05d, 0x1fc0de05f, 0x1fc0ee05f, 0x11604001fc0f207883a01c20d806803241600a205002200e0060, 0x1b0b07e03800f8060, 0x2000e106c03341920c60580298140096047022010e060, 0x10007e03841bc0d005f02c015a09f04b0238110060, 0x4001c20d806803341600a004e8238110060, 0x7803b810007e03841bc0d806a0280138060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0xcf307802000e106c033417e060, 0x26412e0920180060, 0x1b0b07f03f01c0060, 0x1b0b08083e41e2060, 0x4081fc0e2061, 0x1bd7cf407241c00d0051028011c061, 0xdebe6e84620e0068028011c061, 0x9601c2061, 0x1b0b07f03f00cc064, 0x3f81c40de067, 0x1ce067, 0x7882040e206d, 0x1da06d, 0x6b23537a12047821c0e206f, 0x2000f1074038419a0ad0500238110070, 0x22c08003f81f80f20788340160070, 0x36ca10107c83c81c2070, 0x1b0b07f03f01e0070, 0x542070, 0x4081fc0f2071, 0x37260fe07e03e0102071, 0x8083c41d2071, 0xa801e2071, 0x36ca0fe07a835416a078, 0x1b9308083c41c2078, 0x1b9307f03f01f0078, 0xfe07d, 0x1fe07f, 0x202081, 0x11183841a00b00470230110087, 0x36018c0b8053028013209604a0238110087, 0xd806803181700b0053028013a09904b0238110087, 0x88818c0a604b0238110087, 0x35c1aa0c605c02d414c0a004c8238110087, 0x264112087, 0x324112087, 0x11883841a00b004c8238118087, 0x74036019e0c90580280118087, 0x27c11e087, 0x2bc11e087, 0x31c11e087, 0xa804c8258124033011e087, 0x33c11e087, 0x4f826412e087, 0x5b826412e087, 0x5b827c12e087, 0x43a0c6053027c132087, 0x4620de05f027c132087, 0x146087, 0x67832418e087, 0x6b832418e087, 0x1b80d005e02c014009d04a0238118088, 0x8701a00b00500238118088, 0x8801a00b00500238118088, 0x8c41a00b00500238118088, 0x11483c419a0b0056828011c088, 0x12e08c41a00cd056828011c088, 0xcc03601700a004c8258128088, 0x19806b83541700b5050026412c088, 0xcc03e41aa0b5050026412c088, 0x7201b00d00648318188088, 0x11803a01c80d0066032418c088, 0x7201d00d8068032418c088, 0x221070833416a0ad04f026412408a, 0x33cc08b, 0x2b413a08d, 0x33415a08d, 0x8741bc0be050027c12c08e, 0x8801bc0be050027c12c08e, 0x15088741bc0d0067833018c08e, 0x33cc093, 0x22107a03901b80d806a8330190094, 0x5a8274132095, 0x6a82d4132095, 0x6d81ec0b805b82c814c096, 0x6d81ec0be05c02dc14c096, 0x36c0f305c02dc14c096, 0x492098, 0x6798142099, 0x5c82dc16a099, 0x3900f9078832418c099, 0x6c835c192099, 0x708364192099, 0x6c835c1aa099, 0x679813c09c, 0x3b80fc06e835019809c, 0x3b80fc070037419809c, 0x13e09d, 0x5e82d415a09d, 0x37417a09d, 0x70837419a09d, 0x7083741aa09d, 0x5f82dc15e09f, 0x70837c19e09f, 0x70837c1ae09f, 0x67981c20a1, 0x4b20a8, 0x4ba0ac, 0x3c41620ad, 0x7883b419a0ad, 0xa804c825812403381980ae, 0x1620af, 0x23008003f81f80f207883a01a00b0, 0x6c81680b3, 0x7c83cc1d00d806803241700b7, 0x7c83dc1ae0b7, 0x8002020fe07e03e01c00c0, 0x9703900e806c03401920c4, 0x6a83341920c5, 0x1c407203501980c5, 0x3841a20c9, 0x3c41a20c9, 0x7c83641ae0c9, 0x7c83841b20c9, 0x7c83c41d20c9, 0x72819c0cb, 0x3841a20cd, 0x3bc0fe070037c1ac0ce, 0x3ec0fe07c03dc1cc0d6, 0x11083f81f80e5, 0x11803f81f80e5, 0x11803f81f80e7, 0x5420f0, 0x6bd41fc0fc, 0xdeb6c2c1fc0fc, 0x41a127, 0x37ae129, 0x43212b, 0x37ae12d, 0x41a139, 0x41213d, 0x43213d, 0x41013f, 0x43213f, 0x37ae149, 0x41814b, 0x42214b, 0x43014b, 0x37ae14d, 0x37ae14f, 0x37ae161, 0x37ae171, 0x37ae179, 0x438199, 0x440199, 0x444199, 0x450199, 0x45a199, 0x462199, 0x4581b3, 0x4421b5, 0x43a1b7, 0x4441b7, 0x4581b7, 0x4601c5, 0x4381c9, 0x4441c9, 0x4601c9, 0x4601cb, 0x4601cd, 0x4421dd, 0x45a1dd, 0x4601dd, 0x4601df, 0x4381e1, 0x4601e1, 0x4601f7, 0x460201, 0x9704b0248, 0xa844ba249, 0xa804b8258, 0x542265, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36c9b0b, 0x3725b0b, 0xfc06001fc080004, 0xfc06002180fe040, 0x1b93d1f03f81f80f307403601a00c905c00e4052019, 0x3c210007f03f01f20f107403601a00b0, 0xfc06002a40fe040, 0x1b0b07f03f015007901a80a4010005, 0x1f80c906002d00fe040, 0x8841fc0fc07c83c41d00c905c02dc16a0ad050026410e070, 0xdebebd33cc1c807403601a00c906002a013008702000b4040005, 0x1f80c906001fc0d2040, 0x347c0fe07e03c41920c0054026010e07002000e4040005, 0x358e1c907e03e41e20c905c02dc1600a604381fc0e202000c8030010006]
def ts : List Step := [⟨0x3f01e20c906002600fe040,58,0x5880c8016602d80630134026a02e00c101850308049809b0133000005400bd804a024a0018037002400e0023c046802501ba0138013000d00fc05b00888124030600b0006017a007600b404b014202800100037817e02e005c8048009202ea05dc09f80df02f205d80ba0097⟩, ⟨0xdebeb23537a1211183c01c20d005802b411008703f81c40d00500168080018008,7,0x29c083008001c202c80118151⟩, ⟨0xdebeb23537a12132096049022307803841a00b0044021c0fe0710340080018008,10,0x7081060146029c054018700fc04940b6013e⟩, ⟨0xdebebd33cc1c807083601920c005802a01300870388144080005,21,0x14016a02600510100020c025405380ac015005dc0ba0097013e039c092816c022204900990123⟩, ⟨0x1f80c906002600fe040,72,0x23003c406000e401c003d403b8038014e03300400082001002c8011818902c006200918135026401c805e808101aa04f80c300dd011a0138037008b004a0098012004c001a001803f004a02d8010008880de02f205080a8814002ec05d004b8070024800b0037817e02e005c8048009202ea05dc09f80df001805e801d802d012c039c0bd8183⟩, ⟨0x1a9bd0903f01e00c905802b413209604381fc0d005001680a404e006,37,0x84018803d40b4801c01f003a0075808501c004180340077019c029c0660080010402c80bb813f02a20500073811202e004f806a806e0264045805e808101be03780bb0174⟩, ⟨0x1f80f006483000fe040,49,0x1c01dc041804a80aa014e02b0054018b026403c003900bd011a0204034806e024a01f8008816e0024035409f00de000005e80a1014002ec05d004b812400de05f804f80e702f6060c089018a02e005c8048009202ea05dc09f80df⟩, ⟨0x1b93d1f04a01e20e1066832418c0b0054026411c0870340180048008,19,0x13806e0044017c03c0046808f00dc0094013002400e0049003780e7022405c00b90116⟩, ⟨0x3591a3e09403f01e20c906002d41600a804c821c0f80710340144080005,46,0x9080c10206036408e00f901d2028803d016902cc041809380fc00f801f80068066031a03b808b00950154029c05e80ac015002cc0bc817602e8025c0850104005801bc006003b005a025804f80e7022405c00b90133⟩, ⟨0x6e4c4b812807f03f01e20e1066832418c0b505802b41500a004c824811c08a04380a4010005,13,0x400dc037407901140206058407c00f901f8039c0998106⟩, ⟨0x1a9bd0909901f80f107083341920c606002d41600a804c821c0fe06802800b0010005,38,0x1e80260064017002d800500b402a8042802301d403b8075803a031e012802480c500f801f8049017502ee04fc0bc810a020805080a0017602e8037c07a006f022405c00658124⟩, ⟨0xd4de8f81f80f107083341920c606002d41600a804c821c0fe0710340140010005,32,0x1b20108023011e0218012c08c002301d4023c0c68026001a00180c80179028405000bb017401be01bc073811202e005c8099816f01b4032c0920116⟩, ⟨0xd0966e842013e09c04b025012607882a013207f03881b80d005e02000d005c02d015007801e005,26,0xb6808300a600c001f80cf01ae024c0368059003600940120036001a00000380124005801bc0b8000c007600b406d0031⟩, ⟨0xfc07083241800b003f81c4098040,79,0x2e401700a5001403e40248106024e031403c807c00fc064803c0149028e050c0a28141029805340a580a000a8026401b8034006a00c40568033016c02bc07b00f501d8025404d8191014e05100a7802c00de003001d802d012c027c073811202e005c8099808c02de03680c7018c0314060c0c0017b028405000bb0174012e05e8048009202ea05dc09f80df01bc032c092017e⟩, ⟨0xd4d89701f80f107083601920b805b82c014c0a0047021c10207f03881800400190078030010006,22,0x1c80fa018404a8097817d0258061409b00cf01b003800bb813f02f205380a0017602e8037c0738133⟩, ⟨0x7e038419c0c906002c00fe07102f015c08002c,72,0x28c01e40a4002f00b2028404a00880328044c037008d00ce026403880b7013400000a781510224023008b00230040001c0c7018a030606000bd814201bc02bc00180cc0012002802a0002015400b0006003b005a0258038004a0092031403f016f01b40630065812400de05f80b80172012002480ba8177027e064c0a0017a02ec05d004b80df⟩, ⟨0xfe07e03c41c20d7066032417c0b0056828013e099047021c0e2060,11,0x364080813b017e03cc08400e7026603bc07b0122⟩, ⟨0x9402a00d006701b80a4032008,5,0x27009a01a80380124⟩, ⟨0x1f80e106703241800b003f81c408002c,60,0x32a02b405b0196024002340cb80cc0012002802d0054010a000800180aa01e801c008900a900f8008c0250049018a01f80b780da01960490016006f02e0003001d802d012c06380c6018a030606000bf014201bc001c0c9817a028005d80ba009702f605c8048009202ea05dc09f80df⟩, ⟨0xf107083781b00cf066032418c0a004702200e2060,8,0x1b2030c081016802be042409980da⟩, ⟨0xfc07083241800b003f81c408002c,61,0x1310200047c09e016102bc03dc03d811c0218041408c0121033203d40cc002300940124062807c00fc00b0037800c007600b404b00e7022405c00b9013302de06380c1818002f605080a0017602e8025c048009202ea05dc09f80df01bc032c092017e022c0628003817a0152064c06d018c⟩, ⟨0x1ac8cf303601a00c005c02c014c09e04c825811c088043812008000f,7,0x25401a00e300b4046007a0112⟩, ⟨0x1a9b07f03f01e20e106482e016e0b5058028013209604402040e206c030014009a005,21,0x1801fe02e40ac00c2025405f4096013601b0038009f8179029c05000bb01740266045805480da⟩, ⟨0x7e03841920c005801fc0e2040,57,0x3c01c403440048095019802bc0668088033803c0046808f00dc00940130024010000340cd0193022c032c0a88070024800b0037800c007600b404b009f01ce04480b80172031c06300c50183030005f80bd8142028005d80ba009702f40240049017502ee04fc06f80de⟩, ⟨0x1bd707001fc0e2068030813405a01d,6,0x5d007f00ae05400a880c8⟩, ⟨0x3f81c40de036013807801e006,6,0xa0801a0036021c05780cd⟩, ⟨0xd6403601920c005c029814009904b023810e04e02000b804801e00e803c010005,10,0x4c00010088007c00c80950154025c000009f⟩, ⟨0xfc06c03241800b003f81c408002d,78,0x530130017202d40318060026e02b805801a000d0033004100d00110067c053819e00aa017808d819b000005400a8809f01ce0368064000800dc00900380124011e00980b101630194008c003018e030003780328133031803180ce811201e00234012800d028405000bb0174012e060c016006f02e005c8006017a007600b404b017e012002480ba8177027e037c0bd818a⟩, ⟨0x358f9e607f03f01c00d90648264100050,10,0x5b00b1022a02e009f817902a005000630176⟩, ⟨0xd4d83f01e20e0064828013208704001fc0d005802800a4040019,29,0x11401920374077004f015402ec02f806202e205cc048817502ee02480bc815201e804cc07b00b600a205400a000c602ec04fc06f8174⟩, ⟨0x3f01920c005801fc0e2040,57,0x1e004604d8037000501ba009c0130052011c068c05b0051009205b003f01a10344032003280c6033a063806f000002f205080a8014002ec05d004b817b00e00490016006f02fc00300bd003b005a02580c00183022406280b80172012002480ba8177027e037c099818c⟩, ⟨0x1f80c906001fc0e2040,32,0x4202cc032800600a80214039007d00ac04a40d2014002ec05d004b802c00de05f80b80172012002480ba8177027e037c006017a007600b404b018c⟩, ⟨0x1ac8cf303401800b00568298140096047022010e048020007c01e006,5,0x1c012a041401a005d⟩, ⟨0x4001c807f03f01e20e006483181800b805b82c014c099047021c0e0006,9,0xd3022004b80ae8114003a039c09980f0⟩, ⟨0x3f01920c003f81840a0040,79,0x54c07f8107016a0374090005800c2021409c80b6004403d807a8095034e016802a01a602d6059c06480ca00460020065806502e205cc048800002f2054007a002c001800ec0168096013e039c0c001120266023c037000600fc0498092816e02480630078008d00d2004400900d6034a060c0bd0142028005d80ba009700de05f80b80172012002480ba8177027e037c0bd818a⟩, ⟨0x6c2f47c25d07f03f01f20f1070832416e0b504e026411c0870380180072029,25,0xff023205940aa00c201a402f00c0817c008605f4063813602f203d0073811202e005c8099808f024c04940780116⟩, ⟨0xd1f03f81f80f107083241800b705a82a014c09904381c00c005002000e4040005,48,0x10c000c07a8095014e011007d8156007c0124045804e02fe03740d4811b0336008c0040177027e05e40a0017602e8025c016006f001800ec0168096013e039c089017002e404cc047800600fc0498092816e01ac04900780116⟩, ⟨0x33cc2a013209604521f60db03f81f00f107303901c20c905c02dc14c099047021c0c0018,20,0x240043c08c01280274010407a80fb008a011007a00e7022404cc093012502dc03c008b0049⟩, ⟨0x1f80c906001fc0a0040,72,0x20603b407501ab011605fc06e00d401a604400ad813d027805a80ab815302ac0550023803e0092012c0d50116017a06a006f017802f20428082002c001800ec016809603000448099808f00dc0498092816e02480630078008d00d2004400900d6034a060c0bd0142028005d80ba009700de05f80b80172012002480ba8177027e037c0bd818a⟩, ⟨0x37afac8d4de8481f80c905c02d415a09904b023c10e07c0100030010005,22,0x7e8154022c040c05e80a70218008800181180154021407500ee01d605d80ba010a0208039c0890170⟩, ⟨0x1c20d806802e016a0b0056828013a09904b0238110087,5,0x15501c203f4082810c⟩, ⟨0x3617a3e07e03c41920b705a82a014c099047021c0fe07003000e4010005,34,0xd5815b027a04f00b5015302ac011c01f008b009c05fc06e81a9035c045805e80de01be00300bc806f01ce04480b801720266023c093012502dc035809200f0⟩, ⟨0xfc06483000fe040,55,0x7004a80b4015606bc0d68064035803c00468126000c01a4037012500fc023c008816e002403580d28133031804480c501830300039c04f80de000005080a0017602e8025c0bd8124005801bc0bf017002e40240049017502ee04fc06f800c02f400ec0168096⟩, ⟨0x6bd3536148078835c1700b505802b414c0a004c825811c0870340184092005,12,0x14e005407d809b02ac039407f00b5002c05dc0ba00e6⟩, ⟨0x36160fe07e01a4092029,3,0x33003a8074⟩, ⟨0xd8583f81f806102b8124052005,7,0x4c066009e00e605280a0009c⟩, ⟨0x6a6c1fc0fc07883201700b505682a014009904b023810e06102480a4010005,37,0x11d02340224085800e01b603ec0120004005001b80d88178028401c003b00cb0248045c086815602b4059009d815401fc02d80d980e6016a00580d9014a028005d809f8174⟩, ⟨0x6c2c4b00fe07e03c00d0061,4,0xfc05b8040813e⟩, ⟨0xd4de8f81fc0fc06402e015a0a804c825811c0870308124010005,35,0x438095812d02ba0564037008d009003740120025001605fc007008a036805e40a10070022402d400b014a028002d80d9813f036a06c8037817002e404900bb0174⟩, ⟨0x6a6f47c0fe07e032015a0a804c825811c0870308124010005,20,0xd800a80660010001e009c013008f036c05080a5014000e004900d9006f02e005c80bb0174⟩, ⟨0x1b0b07f03f015004901c00a4010005,16,0x5201b004e80cc01ac00400078012004e00980a1014a028001c009201b2⟩, ⟨0x6a6f3740fe07e03841900b805b82b4140096047022010e06702480a404e005,18,0x8800a402b803e40708106014e005c0358177027e05280a00076036405d80ba006e⟩, ⟨0x2900fe07e03c81c20cd06402c015a0a6050025811c08804381a0092005,8,0x2a026c052001c01f2041809c0000⟩, ⟨0x2900a6050026412c08e04381a00ca04d02480e4010005,7,0x11004d805001700054015808f⟩]
def os : List (Nat × Nat) := [(390,0x3f01e20c906002600fe040), (391,0xdebeb23537a1211183c01c20d005802b411008703f81c40d00500168080018008), (392,0xdebeb23537a12132096049022307803841a00b0044021c0fe0710340080018008), (393,0xdebebd33cc1c807083601920c005802a01300870388144080005), (394,0x1f80c906002600fe040), (395,0x1a9bd0903f01e00c905802b413209604381fc0d005001680a404e006), (396,0x1f80f006483000fe040), (397,0x1b93d1f04a01e20e1066832418c0b0054026411c0870340180048008), (398,0x3591a3e09403f01e20c906002d41600a804c821c0f80710340144080005), (399,0x6e4c4b812807f03f01e20e1066832418c0b505802b41500a004c824811c08a04380a4010005), (400,0x1a9bd0909901f80f107083341920c606002d41600a804c821c0fe06802800b0010005), (401,0xd4de8f81f80f107083341920c606002d41600a804c821c0fe0710340140010005), (402,0xd0966e842013e09c04b025012607882a013207f03881b80d005e02000d005c02d015007801e005), (403,0xfc07083241800b003f81c4098040), (404,0xd4d89701f80f107083601920b805b82c014c0a0047021c10207f03881800400190078030010006), (405,0x7e038419c0c906002c00fe07102f015c08002c), (406,0xfe07e03c41c20d7066032417c0b0056828013e099047021c0e2060), (407,0x9402a00d006701b80a4032008), (408,0x1f80e106703241800b003f81c408002c), (409,0xf107083781b00cf066032418c0a004702200e2060), (410,0xfc07083241800b003f81c408002c), (411,0x1ac8cf303601a00c005c02c014c09e04c825811c088043812008000f), (412,0x1a9b07f03f01e20e106482e016e0b5058028013209604402040e206c030014009a005), (413,0x7e03841920c005801fc0e2040), (414,0x1bd707001fc0e2068030813405a01d), (415,0x3f81c40de036013807801e006), (416,0xd6403601920c005c029814009904b023810e04e02000b804801e00e803c010005), (417,0xfc06c03241800b003f81c408002d), (418,0x358f9e607f03f01c00d90648264100050), (419,0xd4d83f01e20e0064828013208704001fc0d005802800a4040019), (420,0x3f01920c005801fc0e2040), (421,0x1f80c906001fc0e2040), (422,0x1ac8cf303401800b00568298140096047022010e048020007c01e006), (423,0x4001c807f03f01e20e006483181800b805b82c014c099047021c0e0006), (424,0x3f01920c003f81840a0040), (425,0x6c2f47c25d07f03f01f20f1070832416e0b504e026411c0870380180072029), (426,0xd1f03f81f80f107083241800b705a82a014c09904381c00c005002000e4040005), (427,0x33cc2a013209604521f60db03f81f00f107303901c20c905c02dc14c099047021c0c0018), (428,0x1f80c906001fc0a0040), (429,0x37afac8d4de8481f80c905c02d415a09904b023c10e07c0100030010005), (430,0x1c20d806802e016a0b0056828013a09904b0238110087), (431,0x3617a3e07e03c41920b705a82a014c099047021c0fe07003000e4010005), (432,0xfc06483000fe040), (433,0x6bd3536148078835c1700b505802b414c0a004c825811c0870340184092005), (434,0x36160fe07e01a4092029), (435,0xd8583f81f806102b8124052005), (436,0x6a6c1fc0fc07883201700b505682a014009904b023810e06102480a4010005), (437,0x6c2c4b00fe07e03c00d0061), (438,0xd4de8f81fc0fc06402e015a0a804c825811c0870308124010005), (439,0x6a6f47c0fe07e032015a0a804c825811c0870308124010005), (440,0x1b0b07f03f015004901c00a4010005), (441,0x6a6f3740fe07e03841900b805b82b4140096047022010e06702480a404e005), (442,0x2900fe07e03c81c20cd06402c015a0a6050025811c08804381a0092005), (443,0x2900a6050026412c08e04381a00ca04d02480e4010005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 390 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x24511fc8b64381e88f147883be1d68e9073a3991c50da468231d1850c245f02b114b09e84f026d12e89584aa25010007e83d61e40c486182fa17a0b705802be1510a7051026c12807f83d81ba0d0064831818a0bf049821010207703981c40e004f0248120084029 else (if page<2 then 0x4cea5892c295e49f24d125091c47023591948c946122d10f686941d9f94fc67e03e51f10f867c13df9e9ce347123709b80db46d936c1a28d1268333a198ccb264d3259910c4261230397a8bbc5ad2c015c4ad65652af1548a4a4e526e93449984cb25c92c49604a0 else 0x805c009ff8fee7e43f1df8afba7cb3e31eecf31797bc45e0cf03778bb95dc8edf76ebb65d2ce727313969c88e3e70eb859bd4de96f436ddb5adac6c63605ae6d7267433958f0c6a633b07d7c2b815b92d9d60caf85652b21522a4a5172869430a054e6a6dd3669a1)) else (if page<5 then (if page<4 then 0x9c9ce4a72138f9c74dfa6f53799bb4d7e6bd33f9914c8663931998bcc3a61b30c9854c1a5ed2ef9764ba25b32d7969cb4a5a328093cc9ca4bf256928489244120d90248063f51f28e0c6062cb1608ae447e22f0d5858c28213f07f836c19e0b5059824411a03f00c else 0xc2ae10f03f812c08df4af4f79abc7de2af05781bbe5deee93740b9a5c76da76ccb52da7ad1b687b3fd9c2cdf62dacf55daae9569aac555aaa754daa1d502a7f538a96d4aea55528a8ad40a9e94b6a5a52c6917488a3ad19687b428a13d05680b3e89ebcee276b3ae) else (if page<6 then 0xdfaefd378bb7cdbaedcf485a41d1de8eb473a38d1ae8d3467a32d11e88343ba1ad0ce8373d39e4cf1e7773b99d9cdde6d735f9accd5668f313987cc2e6032fb956caae5532a7952ca8e4fb255911c72e37f1b18d6c6ae34b1718b4c5962bb15388bc4261fb0e9856 else 0x3811c06e02f0137f9bfb))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6728 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6728 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6728 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6728 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6728 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 58, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6728 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 378) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6728 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6728) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg378 : ∀ k : Fin 3, 7012 ≤ seedRef (378+k.val) ∧ seedRef (378+k.val) < 7072 ∧ seedMask (378+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (378+k.val)-7012) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 378 ≤ i) (hi : i < 381) : 7012 ≤ seedRef (i) ∧ seedRef (i) < 7072 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (i)-7012) := by
  have h := origin6Pg378 ⟨i-378,by omega⟩
  rw [show 378+(i-378)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 7012 ≤ i) (hi : i < 7072) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh6) (i-7012) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 7012+(i-7012)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt6 (i-7012) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg381 : ∀ k : Fin 1, 7072 ≤ seedRef (381+k.val) ∧ seedRef (381+k.val) < 7125 ∧ seedMask (381+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (381+k.val)-7072) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 381 ≤ i) (hi : i < 382) : 7072 ≤ seedRef (i) ∧ seedRef (i) < 7125 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (i)-7072) := by
  have h := origin7Pg381 ⟨i-381,by omega⟩
  rw [show 381+(i-381)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 7072 ≤ i) (hi : i < 7125) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh7) (i-7072) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 7072+(i-7072)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt7 (i-7072) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg382 : ∀ k : Fin 8, 7125 ≤ seedRef (382+k.val) ∧ seedRef (382+k.val) < 7177 ∧ seedMask (382+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (382+k.val)-7125) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 382 ≤ i) (hi : i < 390) : 7125 ≤ seedRef (i) ∧ seedRef (i) < 7177 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (i)-7125) := by
  have h := origin8Pg382 ⟨i-382,by omega⟩
  rw [show 382+(i-382)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 7125 ≤ i) (hi : i < 7177) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh8) (i-7125) := by
  simpa only [show 7125+(i-7125)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt8 (i-7125) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7177, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State8) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs381 : i < 381
  · by_cases hs378 : i < 378
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin6Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
  · by_cases hs382 : i < 382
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 54 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh9) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 54, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<54) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<54) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State9]
  by_cases h : i<7177
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7177 < 54 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7177) hj
    change Sat f (wantedMask (i-7177))
    rw [q]
    exact outGood f good _ hj
