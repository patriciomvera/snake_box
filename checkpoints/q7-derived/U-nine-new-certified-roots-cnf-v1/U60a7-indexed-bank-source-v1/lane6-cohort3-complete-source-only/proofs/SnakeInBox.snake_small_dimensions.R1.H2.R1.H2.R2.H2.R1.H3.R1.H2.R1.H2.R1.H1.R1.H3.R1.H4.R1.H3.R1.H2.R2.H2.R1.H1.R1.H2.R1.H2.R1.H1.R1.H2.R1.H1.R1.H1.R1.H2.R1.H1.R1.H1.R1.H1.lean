import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0xa3009002800c004, 0x198e009002800c004, 0x6e02200c805c014004, 0x26412404d00e803c01c00d4032005, 0x4a00d003801680a404c005, 0x37ae05502480d405a005, 0x342824809602b0076005, 0xdeb821808c02600b0038010007, 0x33760ae01d80a401c007, 0x9c01e007, 0xbc01e007, 0x9c02e007, 0x11c04e007, 0x4a00f206701a80b4052007, 0xea0330190076007, 0x33812408e007, 0x19ba08c026010c05801c00dc014008, 0xdebe6e810c0500208038018008, 0x6f5c09e0490178080018008, 0x1bd7d630330190030016808001c008, 0x8c02600b00380100064028008, 0x8c02600b0038010006402c008, 0x6c283c011808003841b80d005002600c0038010007c032008, 0x9401a00700300148098048008, 0x21103400e006e03001580a4048008, 0x1b0a0a403841b209903c8140052008, 0x1a9acdd85200d00580268124076008, 0x5200d00500248118088008, 0x5200d005802a8134092008, 0x5200d005702a813c092008, 0x198e0248048014009, 0x361400b, 0x6f5c0b803c010007402800c, 0x4b015803c01680a804800c, 0x4b015806c01e00b404800c, 0x96030410206c02080b404800c, 0xb403a00d, 0x66e829006802c015c09200d, 0xa200d, 0x6f5c0bc03e010007c02c00e, 0xd0904b815c06e01f00c004c00e, 0x353412e05701ac07c00e, 0xcdd0460130035014807c03200f, 0xbc03e00f, 0x13c03e00f, 0xa200f, 0x980430104042012, 0x3614013, 0x1a8074032015, 0x19805c0280132096044015403a015, 0x12a015, 0x6f5c0ae04f01f008003e016, 0x1a3e09b02d815c07f03b00e004c016, 0x1b807c032017, 0x12e017, 0xcc02e014009904b0250110018, 0xcc03601700a004c8250110018, 0x21c05c02d014009c04c8258110018, 0x6a68130018, 0xcdd046013005801c00d403e019, 0xcdd046013005802a80e0040019, 0xcdd046013008602c010406a019, 0x608104072019, 0x2c8154092019, 0x3c8164092019, 0x920132019, 0x1a9acdd00e803c01c, 0xcdd663413801c, 0x50018004101f00e005a01d, 0x4b824803000f405a01d, 0x13a01d, 0x1b93d4d66e80d603501800b404801e, 0xcdd663413c01e, 0xdebec281c20d101800b404001f, 0x2080fc05e01f, 0x2080fc06e01f, 0x679813801f, 0x13e01f, 0xa0030008203e01a80b4052020, 0xa002000fe04101e00e006e020, 0x50010004101f00f0070020, 0x50018004101f00f0070020, 0x50018008002080f0070020, 0x50018007d02080f8070020, 0x50018008002080f8070020, 0xcdd046013008602b8124070020, 0xcdd6634082021, 0x3534023, 0x1a80b4052025, 0x3280b4052025, 0x1b80bc052027, 0x3380bc052027, 0x6a01700a90530290110028, 0x33cc1a805c028c132028, 0x4b2028, 0x4d016807302080d405a029, 0xdebe6e813008602c00d4060029, 0x26c07903380ec06e029, 0x3c8104072029, 0x2080f406a02d, 0x5e82b411a02d, 0x97015a02d, 0x8b017c0af056029811c02e, 0x5f02e016e0af051827c12c02e, 0x34241ae05f028c13e02e, 0x68533ce1ae07702f814602e, 0x6b81dc0be05782a814c02e, 0x6a6815c02e, 0x96415e02f, 0xdebe6e813008602c0140070030, 0x82031, 0x690342624805e82740c0034, 0x11883041700b50518278128034, 0x1f40da03e01a80b805a828c128034, 0x68f83680bc05c028c128034, 0x1a3e0da02f01700b20520274132034, 0x6a683680f405e02e0146034, 0xd1f08841f80f805e02e0146034, 0xda03d01780b805a82c8148034, 0xd4d6900168034, 0x12e0104072035, 0x99016a035, 0xd4d690016c036, 0x12e0104072037, 0xcdd89202680b403c8194076038, 0x6081e4082039, 0xdb367a01d408603501980c803a, 0x42007e03e01c80d403a, 0x6a6b37603a, 0x6a6b47e03a, 0x70028c0c003b, 0xdc983e00f003b, 0x66e810c03b, 0xcc6827813803b, 0xdc983f81f803b, 0x60820408203d, 0x1a12066823408203d, 0x17a03d, 0x60820408203f, 0x35341ae05b028c08203f, 0x17e03f, 0x1b9307c02040e2041, 0x1b6704081e40e4041, 0x4081fc0f2041, 0x67981fe0f8078028c102041, 0x6082fc17a041, 0x924182041, 0x960182041, 0x974182041, 0x994182041, 0x18a045, 0x18e047, 0x6a68190048, 0x14409e049, 0x3c81640aa049, 0x3c81640ae049, 0x2c4152049, 0xe603b01b80d0066831011804c, 0x4420ec07203701a80d0066832011804c, 0x6b1819804c, 0x96419a04d, 0xe703b81bc0d0067831811c04e, 0xd85663419c04e, 0x6b1819c04e, 0xd630330190051, 0x6c281a8054, 0x6c281ac056, 0x1b2059, 0x1ba05d, 0x1be05f, 0x7303901c007e03e01c80d4060, 0xdb367a01d40e407002180d4060, 0x70028c0d6060, 0x70028c0e6060, 0x1f00e607203800f0060, 0x22d08003841b80d80680248114060, 0x1e008003f41c20d50680280132060, 0xf004001c20de06a8340140060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0xf004001c20de06e0340140060, 0x1d40da065, 0x2040fa06d, 0x2040fe06f, 0x1de06f, 0x7c02000f107703b01a0070, 0xa801e2071, 0x2040fa075, 0x2040fe077, 0x1b9307c01f80f8078, 0x1b9307e03e00f8078, 0x1b9307f03f01f0078, 0x6d9c1f0078, 0x1fa07d, 0x1fe07f, 0xcc60248114086, 0x32c0b604f026012e086, 0x32c0d605b027812e086, 0x4620c105b827c132086, 0x6a68144086, 0x38c0e606b032018e086, 0x6a681ca086, 0x6a681ce086, 0x6a681d6086, 0x1a9a11083f81f8086, 0x3724086, 0x8701a00b00500238118088, 0x8801a00b00500238118088, 0x2a4132089, 0x353408b, 0x8841b80bc050027412808c, 0x88c1b80bc050027412808c, 0x8b41b80bc050027412808c, 0x33413a08d, 0x8b41bc0be050027c12c08e, 0x27c12e08f, 0x2bc13e08f, 0x2fc13e08f, 0x77837c19e08f, 0x3534093, 0xea07481e80e106e0354188094, 0x6c826412e095, 0x5a8274132095, 0x6a8274132095, 0x2f413a095, 0x7a835418a095, 0x6d817c0b805b82c814c096, 0xeb07481ec0f206f035c18c096, 0x5b827c132097, 0x6c835c132097, 0x2fc13e097, 0x37c13e097, 0x6d81fe0b805b828c13e099, 0x36c0c105b828c13e099, 0xd4d66e8142099, 0x6d81ec0be05b82d4146099, 0x1f60db03f81f00be05c02dc146099, 0x7083641aa099, 0x7083641ae099, 0x679813c09c, 0x3780fc05e82d015809c, 0x3780fc06002f415809c, 0x13e09d, 0x6d01fa0d505c02d414609d, 0x6082f416a09d, 0x7e830417a09d, 0x37417a09d, 0x70837419a09d, 0x7e837419a09d, 0x7e83841ba09d, 0x6082fc15e09f, 0x6082fc16e09f, 0x7f830417e09f, 0x37c17e09f, 0x70837c19e09f, 0x70837c1ae09f, 0x7f83841be09f, 0x7002000c105f02f01700a0, 0xd4d03041460a1, 0x14a0a3, 0x14e0a3, 0xf406a01f00e106882e01520a3, 0x1560a3, 0x1660a3, 0x1e60a3, 0x6d81ec0be05c02dc1640a6, 0x3d80fc07683901980ac, 0x6082fc16e0af, 0x7f830417e0af, 0x7883bc19e0af, 0x3e80fc07c03d41c80b4, 0x7e830417a0b5, 0x7f830417e0b7, 0x7f83dc1ae0b7, 0x8842000fd07a03b01b80bc, 0x3f41ba0bd, 0x8c02000ff07b03b81bc0be, 0x3fc1be0bf, 0x3fc1de0bf, 0x3fc1ee0bf, 0x7e83841ba0cd, 0x7e83c41da0cd, 0x3c41a20cf, 0x7f837c1ae0cf, 0x7f83841be0cf, 0x7f83c41de0cf, 0x3c41c20d1, 0x7e83841ba0d5, 0x7f83841be0d7, 0x3f41ea0dd, 0x21d07f03f01e40ea, 0x23007f03f01e40ea, 0x3fc1ee0ef, 0x1fe0fd, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae12f, 0x37ae135, 0x37ae137, 0x37ae141, 0x37ae149, 0x43a197, 0x438199, 0x45a199, 0x4381a9, 0x4401a9, 0x43a1af, 0x4401af, 0x4381b5, 0x4421b5, 0x4441b5, 0x4501b5, 0x4581b5, 0x43a1b7, 0x4401b7, 0x4621b7, 0x4381bd, 0x4381c1, 0x4401c1, 0x4461c1, 0x4581c1, 0x4521c5, 0x43a1c7, 0x4421cd, 0x4521cd, 0x43a1cf, 0x43a1d3, 0x4421d5, 0x43a1d7, 0x4381e1, 0x4401e1, 0x45a1e1, 0x4601e1, 0x4381e9, 0x4381ed, 0x4381f1, 0x4401f1, 0x4521f1, 0x4581f1, 0x4381f5, 0x4421f5, 0x43a1f7, 0x4401f7, 0x542259, 0x353598f, 0x33cd9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3535a41, 0x358da9b, 0x3615ac7, 0x353421d07c03041700a304c80a404e007, 0x8a41f00f007303901900b805802a4146088, 0x35340f806402180d2029, 0x6b1b4241ae078828c01e007, 0xd4d04d016807402080b4052014, 0x1b0a05c02a410c061, 0x8701f00f007303901900b805802a4146088, 0x19e612408a03e819808003f41f00ec072036017e0bc05c0280132088, 0x36159e60f004001f00e6072035c1a00a00300164092019, 0x1a9a10e83f81f00e605c028c08203f, 0xdebec2b42422010e87c03981c408003e01e20ec06803201820bf05c02c013c099046022010c07002c00f8060029, 0x1b9307f03f01f00f2075020408203a, 0x37ae0f807803981c80c805c028c10207c0380104074038, 0x37afb0a08003e01900b8054821808202c, 0x8003841b80d806802e014009904a02200c0018, 0xdebec2843a10007c03c41cc0e406c03041700b4051827413208804081f80d0060024810407002d, 0x68f82000fc07c030417c0bc05c028c140034, 0x1bd7d8566e82000ff07c03201820b8054826410c041, 0x36159e60f004001f00f107303901ae0a00300164092019, 0x1bd7d8566e82000ff07c03201820b80548218100041, 0x37afac6d0966eb31a21d08003fc1e20d705f028c14009c02480b4040008]
def ts : List Step := [⟨0x6f5f727b0acdd663443a10007f83e01cc0e406b830417a0a304c02040d0060024810407402d,60,0x36025800600dc004c00040870023000605540a400b60176052c05e80ae014a05d0020003f002e00ec02c0077008403d807000f4008c05d80a3815f024e0498094012a025a01b800f001f005e056408100950124017804980560184049401f003a010e02400ad815d010205800b08091⟩, ⟨0x1bd7d8566e82000ff07c030417a0b804c0218102068030012408202d,46,0x9e0114023604740710111014600d803d0099002a00400368174029405dc04880cd02be03240650104020e01b800f001f005e056408100a600aa00f801d012600ac030c06d80d10120031c0ad815d010202100b00161⟩, ⟨0x1bd7d63684b37598d10e84001fe0f106b830414609c02480b4040008,6,0x7e017601de04080b0015b⟩, ⟨0x37afb0a0eb074832c0ff06b830417e09e04c02180d003801680a403e008,24,0x10003805a0056025c01a806b01c6031003d010c022e0454088002f003e057c08400c7024e00e80b00161⟩, ⟨0xdebec2b37421d08003fc1f00f106082f017009804301a00c004901c00b4052020,36,0x29805d00a0803b020205c80bd004201e401180bc8147025c052406480ca0186036c068801e003e00bc0ac8102018e056c0ae80810108049401d016002c2029802a8126⟩, ⟨0xdebec2b37410007f83e01900c105c02a410c041,42,0x3d0010022005d0080814a027c05ec0bc009002ea029802a803e007405cc0af80c90194059c093001e0130007c017815902de0408063816400bc024c02b00c301b603440ad815d010202100b00161⟩, ⟨0x37afb0acdd08742000f806403041700a904c821808203d,76,0x2d8022008c80130056046803580a3021600cc06280a601ca029c01b0101007000dc05d01400260058c0a90145028404d809b813902700378039804d00ee010c0210063008a02240af80c90206041c0b3806e0138007804c001f005e05640b781020128056002f009300ac030c06d80d102ba020404200d0008202480970122019604200b5817c0194031c0b00161⟩, ⟨0x6a6b4241f60db06b82500fe07e83e01820bd05c028c13206802080e005a008,16,0xb4005c034005800f403bc03b80ec01ea043c048815f00dc0178049815b⟩, ⟨0xdebeb1b3742480e7071836c1ae08003f41f00f1064030417e0bc05c027013208804302040e006001f00e006002d014808002400a,54,0x5500ad01dc05a40980155019005480a98151014202e405b80b8023200a0014801302ca000408d000401460168009006b00f4009006c80fd01f403a402180ef02be032406500c301b603440938129003c02600ac8102018e05900ad815d010202100b000c1⟩, ⟨0xdebec2843a10007e83e01e20e607203601820b8051827413208804081a00c004902080e006a02d,28,0x1be05c0052811e01f200140570000011e05880b8801700f20160093806e003c007c0178159020405800b0809500bc024c0208092⟩, ⟨0x1bd7d8568f843a10007e83e01e20e607203601820bc05c028c13a09904402040d0060024810407002d,15,0x4c001c013901bc01cc03b818002be040c083810202c005840208092⟩, ⟨0x67a01f00ea07303901c00a304302040c0041,5,0x8e015c02ac05680ac⟩, ⟨0x6f5f615a3e10e84001fa0f807883981c80e106403041780b8058028c13a09904402040e0068030010407002d,30,0x6d00b90168033c0a8814b013c035408c809f0146007000e80a5014c03b407700f9014e0604096801e0130007c0178159020405800b0811e⟩, ⟨0x37afb0acdd08742000f806403041700a904c8218082038,74,0x9080740168016007f0017029804d8051805a028204fc009007a02020090074806802fe010c0778183023c06080bf016e011a01400be80c102d604880ab013a028604cc0a300cd01960324065010802b805780af8167024e04b0037009c003c026000f802f02b205bc08100c70124059002f009300ac030c06d80d102b60574040808402c005840be00d0⟩, ⟨0x1a9a07f03f018209f04c821808203f,8,0x116031809a01230198032c08400c7⟩, ⟨0x37afa9acdd08701fc0c105e82e0138099044021810006802080e005a008,42,0x3f804f003001e8010804701c8016001c805f00ee043c06081850048013002180ef019a057c094012a00dc0408063805e0126019404a015b02ba0204042004101240140044812c00ac030c06d80d1⟩, ⟨0x37afa9acdd08701fc0f806082f4170099044021810006802080e005a008,21,0xec00f4055c09d804b0198010807a8046030c0140048808902be031c096008400ac030c06d80d1⟩, ⟨0x6f5f5359ba10e04001fc0f806082e013208804302000d006002080e005a008,23,0x1cc0218063008a01400460101030e040c083812c0204031c04a009200ac030c06d80d10102021009a813e⟩, ⟨0x33cc21c08003f41c20d006082f41700a004c82200c0018,8,0x1ce02d00778039022603d4087814a⟩, ⟨0x33cc26410e04001fa0e106802fc1780b8059029014009c04c82200c0018,10,0x3b0079024200e405a00e601fa03bc09a814a⟩, ⟨0x1bd7d8566e82000f806403041700a904c8218082038,68,0x4e002400580a90002005c05a000500b0010807c8073008c06280808189014a02c008f018202da02280c40168029404f809a8184019a032c06480ca0206041c084015c02bc057c0b3812700dc027000f0098003e00bc0ac816f0204031c04a816400bc024c02b00c301b603440ad815d010202100b0016102f803400208092⟩, ⟨0x1bd7d6368fb37598d10e83f81fa0f807083201820b805b828c13203401800b4040008,25,0x1301aa00ac06a013900d6037807c80730216012007780ec01d2055809d0103020e04080ad815d021e01dc0af8160⟩, ⟨0xdebec2b37410007c03201820b8054826410c041,52,0x31404140808073029c04f809a81310318043c03d0077017e02b803d807800c4062c02080d0019a057c06480ca0206041c0b3806e003c026000f802f02b205bc08100c7012a0250049005e0126015806180db01a2056c0ae8081010805800b0817c⟩, ⟨0x6f5f5359ba10e83f81f00c105e826010c068024810405a008,49,0x7e016a030002d802202cc010000b8047004801a0018003d00b0013002180ef00ee03d408781220266033406580c301b6034408400c702b805780af8127024c04a0095006e00bc024c032809402b605740408084007c00e80448091⟩, ⟨0xd85679843810007c03981c80d705c02a41460a00300164092019,7,0x414057016a008004c40a5014e⟩, ⟨0xdebec2b37410007c03201820bd05c02a410c041,50,0x9e012301c4043c01b007a00ee00540080060031e0638048815f019603240650104020e04200b3806e003c007c017815902de0408063816400bc024c0ad815d010202100be00a600aa00f801d0098024c063402b00c301b603440b00161⟩, ⟨0xdebec2b3740f806082fc13e09804302040f806802480e005a029,27,0xd005e0002017a0010020005a002001ac03d00fa01f6033402b815f024e0498095801e003e00bc0ac8081010800e80b00161⟩, ⟨0x1bd7d8566e82000f806403041780b804e026010c07c030010407c02d,48,0x14a00f00588174029805040808191023c03fc0b70182011a0140022804301de033406580c9019405700af015f0258040806380940124059002f009302b605740408084014c015401f003a0130049802b00c301b603440b00161⟩, ⟨0x6f5f61410007e83e01cc0e405c02d414609d0300164092030016808003e019,14,0x5781390092047c07980ae014a010001f80a701a2036c0b00161⟩, ⟨0x37afb0acdd04001fa0f806402f01700a004e826010c06002080f407002d,37,0x13701a603cc07c0088006402940520014007801b40c9807700c6057c06480c701940498037001e0130007c017815900ac030c06d80d102ba020401d0042008c02100b00161⟩, ⟨0x1bd7d8566e84b222108003f41e20dc06803201780a004e826007003501800b404001f,23,0x38404e811201a4046406a80a0014a004c01f802a0076049800f0098003e00bc0ac805e007405800b08144⟩, ⟨0xdebec2b37421d08003f81f00c806082f0170098043018008202d,51,0x50019019300e001dc0ca814d0296005802480f902dc06080468050032801080790046032403040b58122019a032c06480ca021005700af015f024c04b0037001e0130007c01781590204031c049808400ac030c06d80d1007c00e80b00161⟩, ⟨0x6f5f6159ba08003e01900c105c02a410c041,39,0xc8039001400c0063c09a81960320029802a803e007406340be015b02ba020402b00840192032806180db01a2059c093006e003c026000f802f02b205bc08100c702c0058402f0093⟩, ⟨0x6f5f5359e710e83fc1f00c105c026410c06802480ec07003001680a4010007,29,0xa000e01a401b012401c403ac088007a001e018403b800e00b0016400b8162027404cc065815e02be041008380c7024e04ac04180cd⟩, ⟨0x36159bbcc689904b21f40f006f036814808003fc1f00d005f02f41700ac051828013809903c8180010007,22,0x3300d601b001b0004002d01ba006403880b3016201e408000f0010a041002f0082010005800b08125⟩, ⟨0x6f5f6159bbcc687d03c01bc0da04001fe0f807503401820bd05c028c132079030010405a008,31,0x38006807c00de03d00cc8091024e04a80968102012a0178049815b02b401f40008006010002480af015f00ca0250094015902c0058400f802f⟩, ⟨0xdebec282000ff07c03201820b8054826410c041,63,0x3dc0850085016802e407e0115022c04040cd00ba020a05a00aa0150029e05380a5013e027a04d40988198024a032c06480ca0186036c068806e0138007804c010202b0059002f009302b402080b380c700fa020c0668001000c02000cb809202bc057c032809402de04a00ac816002c2007c01780d0⟩, ⟨0x1a9acdd82b8052007,4,0x1400200358080⟩, ⟨0xdebea6843a0fe07c03a81820b8057828c13207903400ec07003001680a4010007,13,0x10b01d801e8030800e00b2005c0b101560274057c093812b⟩, ⟨0x6f5f61410007c03201820b8054826410c041,63,0x28804c810d003202e405901190230027c00d009a014a02c005d010502d005400a7014a02620674043019b01a0032c06480ca0186036c068812d00dc027000f0098020405600b2008202ce031c03e8083019a06700008006010002480af015f00ca02500b7812802b2007c017819700bc024c0b00161⟩, ⟨0x37afb0a08003e01900c105c02a410c041,66,0x6900d501ee01bc09d808501c40160033810b002e01e80058002006c00c804f801500280068020002e00740678036019c000201f400300830104056c040015a032e0590032805e012402500498102019a015c06180db01a205780af8104020e031c0b38127024c04a0096806e003c026000f802f02b205800b0816f⟩, ⟨0x35359bacc688741fe0b8051826408203f,14,0x35006b0094012009200e80212022c0460104020c041c099813a⟩, ⟨0x36141e00a404001c20de068032014009d04c81e40c0029,12,0x148006407b80b30168007804c001f005e05640b00161⟩, ⟨0x37afb0acdd04001fe0f807083401900c005e02e013a09904301e40c004101f00b405201f,32,0x220094016009901360288053011c024006840a58075009c0590063812c025a007804c001f005e056402b00c301b60344040808401d405800b08125⟩, ⟨0x37afb0acdd04001fe0f806402e0152099043010407c038,42,0x99005c00ea018c0d1011e0086010804480be01200608022005100a6015006680cb019203280818104018e05700af015f02ce04b00b7819f00ac030c06d80d102b60574040808402c005840680125⟩, ⟨0xdebec2b3cd9bacc688702000ff07083401800bd05c02c0138099044018005a020,22,0x188020014a02a006b80b101680338012010000c8010c07780f101d405800b08125025e04f40a50089⟩, ⟨0x37afb0acdd04001fe0f806402f41700a904c8218082038,52,0x3a029405100a601da047009000b2016803d80d201050304014804480cb019203280ae015e02be059c096012d0138007804c001f005e05640b7819f00ac0340075014a029c059002e81310340068c06180db01a2056c0ae80810108031c0b00161⟩]
def os : List (Nat × Nat) := [(375,0x6f5f727b0acdd663443a10007f83e01cc0e406b830417a0a304c02040d0060024810407402d), (376,0x1bd7d8566e82000ff07c030417a0b804c0218102068030012408202d), (377,0x1bd7d63684b37598d10e84001fe0f106b830414609c02480b4040008), (378,0x37afb0a0eb074832c0ff06b830417e09e04c02180d003801680a403e008), (379,0xdebec2b37421d08003fc1f00f106082f017009804301a00c004901c00b4052020), (380,0xdebec2b37410007f83e01900c105c02a410c041), (381,0x37afb0acdd08742000f806403041700a904c821808203d), (382,0x6a6b4241f60db06b82500fe07e83e01820bd05c028c13206802080e005a008), (383,0xdebeb1b3742480e7071836c1ae08003f41f00f1064030417e0bc05c027013208804302040e006001f00e006002d014808002400a), (384,0xdebec2843a10007e83e01e20e607203601820b8051827413208804081a00c004902080e006a02d), (385,0x1bd7d8568f843a10007e83e01e20e607203601820bc05c028c13a09904402040d0060024810407002d), (386,0x67a01f00ea07303901c00a304302040c0041), (387,0x6f5f615a3e10e84001fa0f807883981c80e106403041780b8058028c13a09904402040e0068030010407002d), (388,0x37afb0acdd08742000f806403041700a904c8218082038), (389,0x1a9a07f03f018209f04c821808203f), (390,0x37afa9acdd08701fc0c105e82e0138099044021810006802080e005a008), (391,0x37afa9acdd08701fc0f806082f4170099044021810006802080e005a008), (392,0x6f5f5359ba10e04001fc0f806082e013208804302000d006002080e005a008), (393,0x33cc21c08003f41c20d006082f41700a004c82200c0018), (394,0x33cc26410e04001fa0e106802fc1780b8059029014009c04c82200c0018), (395,0x1bd7d8566e82000f806403041700a904c8218082038), (396,0x1bd7d6368fb37598d10e83f81fa0f807083201820b805b828c13203401800b4040008), (397,0xdebec2b37410007c03201820b8054826410c041), (398,0x6f5f5359ba10e83f81f00c105e826010c068024810405a008), (399,0xd85679843810007c03981c80d705c02a41460a00300164092019), (400,0xdebec2b37410007c03201820bd05c02a410c041), (401,0xdebec2b3740f806082fc13e09804302040f806802480e005a029), (402,0x1bd7d8566e82000f806403041780b804e026010c07c030010407c02d), (403,0x6f5f61410007e83e01cc0e405c02d414609d0300164092030016808003e019), (404,0x37afb0acdd04001fa0f806402f01700a004e826010c06002080f407002d), (405,0x1bd7d8566e84b222108003f41e20dc06803201780a004e826007003501800b404001f), (406,0xdebec2b37421d08003f81f00c806082f0170098043018008202d), (407,0x6f5f6159ba08003e01900c105c02a410c041), (408,0x6f5f5359e710e83fc1f00c105c026410c06802480ec07003001680a4010007), (409,0x36159bbcc689904b21f40f006f036814808003fc1f00d005f02f41700ac051828013809903c8180010007), (410,0x6f5f6159bbcc687d03c01bc0da04001fe0f807503401820bd05c028c132079030010405a008), (411,0xdebec282000ff07c03201820b8054826410c041), (412,0x1a9acdd82b8052007), (413,0xdebea6843a0fe07c03a81820b8057828c13207903400ec07003001680a4010007), (414,0x6f5f61410007c03201820b8054826410c041), (415,0x37afb0a08003e01900c105c02a410c041), (416,0x35359bacc688741fe0b8051826408203f), (417,0x36141e00a404001c20de068032014009d04c81e40c0029), (418,0x37afb0acdd04001fe0f807083401900c005e02e013a09904301e40c004101f00b405201f), (419,0x37afb0acdd04001fe0f806402e0152099043010407c038), (420,0xdebec2b3cd9bacc688702000ff07083401800bd05c02c0138099044018005a020), (421,0x37afb0acdd04001fe0f806402f41700a904c8218082038)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 375 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2f196f8b4a5592a694bca2050e28592488ea46222c115887042b1f78f887b63b21d78eb873838f1c08ddc6de35919e8ce865e3201880b305702b514e0a6051e27813909644a024111808904222020f787ac3c81e20e787143861bd0da85042440ec05e8050006002 else (if page<2 then 0x5e82f056e6b3e5942c7d620aef570ab655aaad45632a8d540a9e54729894a0a4c516a8a144ca23510a85d3c49d44c2a28111a87642ca15107a82e3ea9f50f3e79e3b91c78d966c73631b0cd7e6be35d1a80d3869b3449a14cf067633499a0c866413181864c2e5e7 else 0x923c8b6457226911c8363b51568aa452a1bd03a81c40da06700c8023fbdfd2fe07ee3f65f82fbc7d8be11edef4976c3b55d92e90731b8edc6ade46dd36ddb54da66c7b5d9a84d416a034fda76d276903475a36c87640b2018e8c6d6363169878c3661730297e4bf1)) else (if page<4 then 0xaa75532a95548aa2550aa6552fa9754aea55528a92546ea29513a88d426a0f4e0a6f536a9a34d0a5652ae9514a1a4d52228f346ca30d1828b544ba1f50aa835419a0c50167c33ca9e44f1e78b3a49ad4d6655f2ad9554aa65512a194b4a2a50d28393d49864b7249 else (if page<5 then 0xcba65cf2d1964cb0657f2bb95ccade56b2b394eca6e4f327792ec956493157898c3fe1e30d7864c2be113063819c05e01af857afbd2de46f15787bc35e0eeff779b78dbc2ddf6eeb72db7ed636aeb4dda36ce566fb36d92ebc55abad0d66ab3158eac6d57eaab550 else 0x71cb8e3c6be34f1a38c1c5de28f11f871c35e127073821c0adffedcf629a92d37689b42da14d096847421a0fd0768274119fecf2e7933bf9decee676f3b39d8ce6671b38b9c4ce0e7033539a4ccee65f329992cbfe5f32ef975))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6692 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6692 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6692 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6692 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6692 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 34, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6692 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 354) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6692 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6692) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg354 : ∀ k : Fin 1, 6692 ≤ seedRef (354+k.val) ∧ seedRef (354+k.val) < 6743 ∧ seedMask (354+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (354+k.val)-6692) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 354 ≤ i) (hi : i < 355) : 6692 ≤ seedRef (i) ∧ seedRef (i) < 6743 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-6692) := by
  have h := origin1Pg354 ⟨i-354,by omega⟩
  rw [show 354+(i-354)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 6692 ≤ i) (hi : i < 6743) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh1) (i-6692) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 6692+(i-6692)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt1 (i-6692) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg355 : ∀ k : Fin 2, 6743 ≤ seedRef (355+k.val) ∧ seedRef (355+k.val) < 6804 ∧ seedMask (355+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (355+k.val)-6743) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 355 ≤ i) (hi : i < 357) : 6743 ≤ seedRef (i) ∧ seedRef (i) < 6804 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6743) := by
  have h := origin2Pg355 ⟨i-355,by omega⟩
  rw [show 355+(i-355)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6743 ≤ i) (hi : i < 6804) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh2) (i-6743) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 6743+(i-6743)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt2 (i-6743) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg357 : ∀ k : Fin 1, 6921 ≤ seedRef (357+k.val) ∧ seedRef (357+k.val) < 6990 ∧ seedMask (357+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (357+k.val)-6921) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 357 ≤ i) (hi : i < 358) : 6921 ≤ seedRef (i) ∧ seedRef (i) < 6990 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (i)-6921) := by
  have h := origin5Pg357 ⟨i-357,by omega⟩
  rw [show 357+(i-357)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6921 ≤ i) (hi : i < 6990) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh5) (i-6921) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 6921+(i-6921)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt5 (i-6921) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg358 : ∀ k : Fin 1, 6990 ≤ seedRef (358+k.val) ∧ seedRef (358+k.val) < 7047 ∧ seedMask (358+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (358+k.val)-6990) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 358 ≤ i) (hi : i < 359) : 6990 ≤ seedRef (i) ∧ seedRef (i) < 7047 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-6990) := by
  have h := origin6Pg358 ⟨i-358,by omega⟩
  rw [show 358+(i-358)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6990 ≤ i) (hi : i < 7047) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh6) (i-6990) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 6990+(i-6990)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt6 (i-6990) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg359 : ∀ k : Fin 7, 7164 ≤ seedRef (359+k.val) ∧ seedRef (359+k.val) < 7225 ∧ seedMask (359+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (359+k.val)-7164) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 359 ≤ i) (hi : i < 366) : 7164 ≤ seedRef (i) ∧ seedRef (i) < 7225 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (i)-7164) := by
  have h := origin9Pg359 ⟨i-359,by omega⟩
  rw [show 359+(i-359)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 7164 ≤ i) (hi : i < 7225) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh9) (i-7164) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 7164+(i-7164)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt9 (i-7164) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg366 : ∀ k : Fin 9, 7225 ≤ seedRef (366+k.val) ∧ seedRef (366+k.val) < 7283 ∧ seedMask (366+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (366+k.val)-7225) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 366 ≤ i) (hi : i < 375) : 7225 ≤ seedRef (i) ∧ seedRef (i) < 7283 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (i)-7225) := by
  have h := origin10Pg366 ⟨i-366,by omega⟩
  rw [show 366+(i-366)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 7225 ≤ i) (hi : i < 7283) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh10) (i-7225) := by
  simpa only [show 7225+(i-7225)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt10 (i-7225) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7283, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State10) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs357 : i < 357
  · by_cases hs354 : i < 354
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs355 : i < 355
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
  · by_cases hs359 : i < 359
    · by_cases hs358 : i < 358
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
    · by_cases hs366 : i < 366
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin10Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 47 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh11) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 47, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<47) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<47) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State11]
  by_cases h : i<7283
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7283 < 47 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7283) hj
    change Sat f (wantedMask (i-7283))
    rw [q]
    exact outGood f good _ hj
