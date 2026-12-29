import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0xa3009002800c004, 0x198e009002800c004, 0x1bd7cc7013c09a0300100074010004, 0x36159e60db03e41700b2053006402e004, 0x19e608c02600700350100058010005, 0x37ae04d0248090028005, 0xe806402a005, 0x6f5c0b80410168074032005, 0x6f5c09a04901a80a4032005, 0x9a02d008203501900b4032005, 0x6f5c49004d02480d403a005, 0x1680a404a005, 0x4b018207d036010405a005, 0xdeb821808c02600b0038010007, 0xfe024806401e007, 0xbc01e007, 0x1b80a404e007, 0xd6067012408e007, 0x19ba08c026010c05801c00dc014008, 0xdebe6e810c0500208038018008, 0x8c026007002000c8058028008, 0x8c02600b002000c8058028008, 0x8c02600ae0380100064028008, 0x6f5f31c2a0124033819806002e013c09a03c0100074032008, 0xdebe6e813008602c01400920380148080032008, 0x9401a00700300148098048008, 0x6a68130009, 0x361400b, 0x96030410206c02080b404800c, 0x13403a00d, 0xcdd00b403c00d, 0x684b3741ac060828c09a00d, 0x11a00d, 0x3614013, 0xcdd046013008601c008002c014, 0x2a80d4032015, 0xf403a015, 0x12a015, 0x4d80ec03e01c00dc04c016, 0xdebe6e80a0030016807c032017, 0x2c815c032017, 0x1b80cc04e017, 0x12e017, 0x6a68130018, 0xcdd046013005802a80e0040019, 0x3e414605702480e4040019, 0x2080e4052019, 0x2080e406a019, 0xcdd046013008602c010406a019, 0x2080e406e019, 0x608104072019, 0x25c1240180072019, 0x2c8154092019, 0x2c815c0aa019, 0x1a9acdd00e803c01c, 0xcdd663413801c, 0x1a9a124050018005901f00e004001d, 0x50018004101f00e005a01d, 0xcdd663413c01e, 0xdebec281c20d101800b404001f, 0x34241ac060821805801f, 0xa0030008203e01a80b4052020, 0xd4d050018003701a80bc05a020, 0xa0030008203e01b80d405a020, 0x50010004101f00f0070020, 0x50018004101f00f0070020, 0x50018007d02080f8070020, 0xcdd046013008602b8124070020, 0xcdd046013008602c0154070020, 0xd8567982300f906c8354070020, 0xcdd6634082021, 0xd0906b818209c047021805c022, 0x3534023, 0x1a80b4052025, 0x1b80bc052027, 0x6a01700b0054828c110028, 0x3500e805c02a4146028, 0x6a01d00b80548298148028, 0x4b2028, 0x4d016807302080d405a029, 0xf005181a4092029, 0x2e00f003881ac092029, 0x7482a4112029, 0x960152029, 0x3580fd056828c11202c, 0x6b01780ad055029011802c, 0xd4d06b01d80b0055029011802c, 0xcdd096014602c, 0x6b01d80bc05682a814802c, 0x6a6815802c, 0x684816202c, 0x4ba02c, 0x2080f406a02d, 0x3e810407a02d, 0x5c01e007f038819409202d, 0x97015a02d, 0x34241ae07f828c13e02e, 0x6a6815c02e, 0x3f81c40de02f, 0x82031, 0x68f83680bc05c028c128034, 0xd4d6900168034, 0x4ca034, 0xcf3050018008003f8104070035, 0x36159e607c83dc0ac036, 0xd4d690016c036, 0x6a6b47e03a, 0x66e810c03b, 0x17a03d, 0x35341ae05b028c08203f, 0x17e03f, 0x6d9c1e007f034014009e041, 0x15005c00fe071034019c0a0041, 0xb803040fe07103701a00a0041, 0x1b6704081c80e2041, 0x960182041, 0x974182041, 0x994182041, 0x6a68190048, 0x14409a049, 0x1c40a2049, 0x2c4152049, 0x6b1819804c, 0x96419a04d, 0xd85663419c04e, 0x6b1819c04e, 0x5c01e007f03881b00d0050, 0xd630330190051, 0x1a2051, 0x6c281a8054, 0x6c281ac056, 0x600218100058, 0x1b2059, 0x1ba05d, 0x1b3807203800c8060, 0x3c01cc0e407001c00d4060, 0x7303901c007e03e01c80d4060, 0xdb367a01d40e407002180d4060, 0x70028c0d6060, 0x70028c0e6060, 0x12e06a01f20f1054828c110060, 0x1fa0f907a03841b00cd05e02b4140060, 0xff07c83a01c20d706802d4140060, 0xf003f41f20e106c0334140060, 0x33cc1e008003841b00d706a8340140060, 0xf004001c20de06c0340140060, 0x26412402c4152060, 0x26412e0920180060, 0x19bacc687802000fd070836019e060, 0x7802000e106f03701b0060, 0x2a012e07e02000f907b03a01b0060, 0x6ce4146066, 0x1d2069, 0x36c80f907503a415206a, 0xf007303900e006b, 0x3727a9a07c83a415206b, 0x2040fa06d, 0x1da06d, 0x12c07c02000f10740334160070, 0x1b6711603e41e40e806c0340170070, 0x7c02000ff07883a019e070, 0x6d9c3e010007603a01a0070, 0x7c02000f107703a01a0070, 0x36ca0fe07e03c81e0070, 0x542070, 0xa801e2071, 0x1b6707e03c80f8072, 0xde06d9c1e4072, 0x1ea075, 0x1ee077, 0x1fa07d, 0x6f041fc07e, 0x1fe07f, 0xcc60248114086, 0x32c0b604f026012e086, 0x6a68144086, 0x38c0e6067032018e086, 0x6a681ca086, 0x6a681ce086, 0x6a681d6086, 0x1a9a11083f81f8086, 0x3724086, 0x8801a00b00500238118088, 0x6a01d00b805802a4146088, 0x142089, 0x324152089, 0x1a2089, 0x353408b, 0x8a01b80bc050027412808c, 0x11e08d, 0x2b413a08d, 0x33415a08d, 0x1a208d, 0x33c15e08f, 0x1a208f, 0x3534093, 0x6a82d413a095, 0x6d81f20d705c02dc146096, 0x7581ec0de06c035c18c096, 0xeb07481ec0f206f035c18c096, 0x10e83fc1f20d605c02dc146098, 0x492098, 0x13e09d, 0x4b81ac06082b414609d, 0x7083741aa09d, 0x70837c1ae09f, 0xd4d03041460a1, 0x6a681c20a1, 0x14a0a3, 0x14e0a3, 0x6a01f20c905c02b41520a3, 0x10007c83d81b00c905c02c01520a3, 0x6a01f20c905c02c01520a3, 0x3500f906483041520a3, 0x1560a3, 0x1660a3, 0x6d81fe0f905f02e016e0a3, 0x36c0ff07c830416e0a3, 0x1e60a3, 0xff07c83541920b505802a414c0a4, 0xcf303a41620a9, 0x7c83a41920a9, 0x7c83c41d20a9, 0x4ba0ac, 0x7e82f416a0ad, 0x7e830417a0ad, 0xa804c825812403381980ae, 0x1620af, 0x7f82fc16e0af, 0x1820b1, 0x4ca0b4, 0x7c83d41aa0b5, 0x7e83e41ea0b5, 0x7f83e41ee0b7, 0xfc04001fe0f907403601ae0b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x7e02000f907b03d01b00b8, 0x7501e80dc06c03541a40c4, 0x1c407203301900c5, 0x3841a20c9, 0x7c83641aa0c9, 0x7c83641ae0c9, 0x3d80fc07803b41c80cc, 0x34419e0cd, 0x3841a20cd, 0x7083741aa0cd, 0xa803e010007e83c41d00cd, 0x3841a20cf, 0x3c41c20d1, 0x7b837c1ae0d3, 0x7c83641ae0d5, 0x7e83841ba0d5, 0x7e83e41ea0d5, 0x7c83841b20d7, 0x7f83841be0d7, 0x7f83e41ee0d7, 0x3fc1de0df, 0x3fc1ee0df, 0x22107f03f01e40ea, 0x22807f03f01e40ea, 0x22c07f03f01e40ea, 0x23007f03f01e40ea, 0x5420f0, 0xdb383f81f80f2, 0x1fe0fd, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae135, 0x37ae137, 0x37ae141, 0x37ae149, 0x37ae171, 0x45a197, 0x4381a9, 0x4401a9, 0x4441a9, 0x4581a9, 0x4621a9, 0x4421ad, 0x4521ad, 0x4581ad, 0x4621ad, 0x43a1af, 0x4581af, 0x4421b5, 0x4501b5, 0x4581b5, 0x4621b5, 0x43a1b7, 0x4581b7, 0x4621b7, 0x45a1c5, 0x45a1c7, 0x45a1d3, 0x45a1d5, 0x45a1d7, 0x4381e1, 0x4401e1, 0x45a1e1, 0x4521ed, 0x43a1ef, 0x4461f1, 0x4521f1, 0x4381f9, 0x4401f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x542259, 0x353598f, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3535a41, 0x358da9b, 0x3615ac7, 0x6b1b4241ae078828c01e007, 0xd4d04d016807402080b4052014, 0x2a011087e03e010007c83c41d40d806482e01520a3, 0x1a9ad0904001fc0f907503a01b00b8054828c11002c, 0x35340ff07802180f8070, 0x1b0a05c02a410c061, 0xd6304001fe0f107203201600aa05201c009802c, 0x6f5f5359ba0da03041700ad04c02180b003801800a4040008, 0xdebec2b37425c10e86b01fe0f106082b410c0680268124082020, 0xdebec2b37421c08003fc1e20cc06082e010c04d0248104058020, 0x1bd7d63684b37598d10e84001fe0f106b830414609c02480b4040008, 0xd4d08741fe0d705c028c08203f, 0x37afac6cdd099049021d07f83841900bd05c02dc16a08603000b4040008, 0xdb385c01e00e4070028c100071034018009a029, 0x1a9acdd66342800d705c028c10007f02080f0070020, 0x6f5f61410007c02e0152086, 0x6d9f58c17007f83c01cc0e4070030415a0a90518180092041, 0x3901c00a30348180092029, 0x6f5f6159ba08003fc1f20e0064030415a0a904402180c0041, 0x36ce17007803981c80e003e81c80d4068030012408202d, 0x6f5c4c80ac05181f80d406802080f807403801b80d405a0290100048014008, 0xd8508b429010007f83841b00d006402800d0060, 0x5400ff07c83c41c20d805c02a4140060, 0x37afb0ad0966eb31a1ae07f83841a20c805180c005a020, 0x13206d01fa0f906082e016a0a3, 0x37afb65d4d68481fc0fc078033811c0860278080018008, 0xd4d06b01fa0cd05802a814802c, 0xdc9ed941fc0fc07903c01d40e406002b41540a402080e0058020, 0xcf308b42000fd07083601ae0d00500248114060, 0x6f5f615a12cdd66343dc1e00d704001fc0fd07c83a41cc0e106c02a41460a003000c005a020, 0x1bd7d8566e82000b8054826410c041, 0x1bd7d8566e845810007f83201820b805682a410c041]
def ts : List Step := [⟨0x1bd7d8566e82000ff07003201820b8054821808202c,49,0x13501d4046c04201470030052003b807b028a0294029014f02a00544044808a016602c405900d001ac02bc09c813b02780510088814e0034039403a0136009c01cc02c8082008601d8019002b0214057402300ad018602ec09e813e⟩, ⟨0xdebec2b37410007f83201820b8054821808202c,52,0x2e009001b8014019800a804080c6006801e8058007c003003d407c0080010a024404a80ff01fc057c094812c024c05780800082008601d809b80b2028804280a70046015a030c05d80c90034033805780320056057409b004e00e6016409e813e⟩, ⟨0x6f5f6159ba08003fc1820b8054821808202c,48,0x50009804100a9009403a8069806000da01a4042003a01b2051801e01350244047008f0118022e044c08a00d501ba058009e00af021c05380318046015a030c05d813a00d401ac00d00e5006400ac0ae804e00e6016409e813e⟩, ⟨0x1b67d6305c01f20e907303901c00c105e02a414607f030012408202c,31,0x2d808c00c1017e03d002c006100f401f404e8062029801bc03f007100e401e0043805201bc034006b00e5019c016409e808a011605400270073⟩, ⟨0x6f5f6159ba08003f81fa0e806c03041700a904c021809203801800b0052020,22,0x40803401fa0518075811f026a046408d8054028402cc057814e027401a8035802b0034016409e813e⟩, ⟨0x36159ba08c03e41b20d704c0218070020,4,0x102011007d8084⟩, ⟨0xdebec2b37410007003041700a9043012408202c,38,0xb1016301c202ac08400a70112022c04500b3016202c806d00af027204ec09e01440222018c027007300b205840b20082008600c8015815d008c02b406180bb027a04f80a7010a⟩, ⟨0xdebec2b37410007f03f01e00e106c0304170098043018009203801800b0052020,41,0x5601e6030007b0091012a020406680340074051801e012d0242046c0958104020c02d005980b1015a030c05d80d001ac036809d006a00d600ac00d00e5019c02bc02c813d027c0208021810a⟩, ⟨0x37afb0acdd09204580fd07c83201820b80430104058008,38,0x800f0014011c0098065017a008003f807a006c055c02a8159019600f0090011d0234008400d8048027804dc06800d6015e04e8035006b01ca01d403a007601c2016409e813e⟩, ⟨0x6f5f6159ba08003f41f20e10640304170098043018008202c,49,0xfa01dc025407680fc01fa04d4040811b0068015400c00c0010003bc047815b024a04a0096016701c202c406800d6027004e8035006b0192006806700af009c01cc02c81640104010c03b00320056011805680c3017604f409f010a⟩, ⟨0x6f5f6159ba08003201820b8054821808202c,39,0x33401d0091007803e408d812b02cc041805a016802ca0590041004300ec02cc06d0144021405380318046015a030c05d813a00d401ac06700af006400ac0ae813d027c01380398161⟩, ⟨0x37afb0acdd04001820b8054821808202c,30,0xa3011e010804500a100d501ba02e40b4816100b202cc057814e00c6011805680c3017604e8035006b003400c8015815d027a04f80270073⟩, ⟨0xdebec2b3741a808003fc1c00c105c02a410c041,66,0x6380ae0160040406500d9014002880a481220260049c0890129024c04c4099809f017403a8052808c01bc054804401500112022c04500b3016202c806d0139027604f00a20111027401a8035801a00e804d8027007302d402b008001640104010c03b00d5015e00c8015815d008c02b406180bb027a04f80a7010a⟩, ⟨0xdebec2b37422c08003fc1f20c105c026010c06a034012408202d,38,0x73808100ca00d00a9801200da01a407680d90268048c08e8021003604f0057806b003401d4027007300be01d0056010002c8020802180320056011805680c3017604f409f010a⟩, ⟨0x6f5f6159bacc688b42000ff07083781b00c805001a00c004101d00b4032008,18,0x10007006c01e803e0085007603d407c009502a804b009b813d027c04400318046⟩, ⟨0x6f5f6159ba0d404001fe0c105c02a410c041,36,0xa202680b6016d00a0055407f816b02c80208021807601aa02c40590144021404440a7006b008c02b406180bb0034033805780320056057409e813e026c0138039816a⟩, ⟨0x6f5f6159ba08003fc1c00c105c02a410c041,71,0x340088010027e01d805000ea000600040a080de0018021c04e0072008001740440089011602280108137016602c405900d101ae04e409d81440218043c02300ad018602ec09c013a00d401ac09b004e00e605a80560114025e045409a811700da0470042001200d20364091011302dc02bc0a7013c021400c8015801a027a04f80ae801b⟩, ⟨0xdebec2b4259bacc688b435c10007f83e41d20e106c02a41460a003000c005a020,5,0x15602a8037404c0110⟩, ⟨0x37afb0acdd04001fe0c105c02a410c041,44,0x1e001d804880430204020807600ea02e005bc042001200d2036409a812c0244047008b8116022605b800d813c028804280a70063008c02b406180bb027401a8035801a019c02bc019002b02ba04f409f016a⟩, ⟨0x2a00b803c01cc0e4070028c0fe068030012408202d,7,0x25c043007000bc01e0043808a⟩, ⟨0x6c2b3741f808c04001fa0f907403601700980430158092038,16,0x68020400900fd00d003ac076001b027004e8035006b0056006809e813e⟩, ⟨0xdebec2b3741a808003801b00c105c02a410c041,66,0xa6801c003e012402e009d00f4019405080f702ae04c008f0118026604c80b980ba014a023006f01720156042005381500112022c04500b3016202c806d0139027604f00a2010c021e044409d006a00d601d403a0136009c01cc0b501710104010c03b00d5029c02bc019002b0214057402300ad018602ec09e813e⟩, ⟨0xdebec2b37422c08003f81f20d806082e0130086034012408202d,45,0x2900120010000001000d003b407e8081003200d0024803000ca055c08281340240008400d813c01660368057810b021a018c09c013a00d401ac00d0075009c01cc02180320056042802300ad018602ec09e813e⟩, ⟨0x1bd7db2ec2b3741e008003f81f80f00708360140098043018009203801800b4052020,28,0x2b0007803e003b01f0030804800810068006003c00a3015a030c05d80da015e04e009d006a00d600ac00d013d027c0208021810a⟩, ⟨0xdebec2b3741a808003a41b00c105c02a410c041,50,0x280060016000801b007c00f400ec04a008f02b605d809601750132026c06f0098016a04dc059814400c604e009d006a00d60068067004e00e605a80b88082008601d806a814e015e00c8015810a02ba011805680c3017604f409f0174⟩, ⟨0x6c2b37422c08c04001fc0f907403601700980430158092038,8,0x2e6041409a00b301b402bc09e813e⟩, ⟨0x6f5f6159ba0d404001b00c105c02a410c041,34,0x1a002c010202400960178017402dc0bb81740104010c03b00d5028804280a70046015a030c05d8138027401a803580e5019c02bc019002b02ba04f409f0171⟩, ⟨0x1bd7dc9ec2b4259bacc68a803dc1e00d704001fc0fd07c83a41cc0e406c02a41460a0039018008202d,14,0xb9008800ec057006e809b01bc026009e813e0222018c02300aa⟩, ⟨0x37afb0acdd04001b00c105c02a410c041,48,0x4602040a000fd015003ac0bd004f00ca055c09a812c025c0470081811e022e0458089811402f202d409e00b3016202c805680c3017603680a2010d029c04e8035006b0056057406700af027a04f803a8136009c01cc0b50171⟩, ⟨0x1bd7d8566e82000c105c02a410c041,20,0x1020110022808402f600c8085014e008c02b406180bb027004e8035006b0056057409e813e⟩, ⟨0x6f5f6159ba08003fc1f20d806002e0130086030012408202c,37,0xbe00aa00dc03600380082052808c0131026403b40738081020000d004100300086039803300330126016402d80d001ac02bc085010f008c02b406180bb019200ac09e813e⟩, ⟨0xcf405c01f80f007503981c80e005182180d4068030012408202d,5,0xa602a4022404580da⟩, ⟨0x37afb0acdd04001fe0f007083601900c005c026010c068030010407002d,39,0x88013802500f001900a1803600b801b0021003900820528095009102ac048008e816d01fe020802180af0214043c0318046015a030c05d813a00d401ac015801a00ec033c09e813e⟩, ⟨0xdebec2b3741a808003fc1d20d805c02a410c041,67,0x5401a002501020190073802a029603b4062812a0268048c090009102a803fc05d008200d001a40328066009600b4018802f005c05fc067817e02fa01d806e809b01bc037004c00b5016602c405780b2027204ec09e014402140440088814e008c02b406180bb027004e8035006b019200ac00d015d027a04f80be0109⟩, ⟨0xdebec2b3741a808003fc1b00b8054821808202c,14,0x3b00d402fa01680578144029c04e8035006b027a04f80ae817c⟩, ⟨0xdebec2b3741a808003fc1b00b80548218092041,40,0x110022c045008e00ca00f4021014a026203a805c00ba010402dc0218079027802c405901440214043c0a70046015a030c05d817c015800b8026818001a00344057802b02ba04f409f0181⟩, ⟨0x6f5f6159ba0d404001fe0d805c02a410c041,39,0x4d4092009601b003a4034806e007c00f4033006101be024807180d201a801d80c10181026c014c02681800278034006880af0288043c0a70046015a030c05d813d027c03240ae817c⟩, ⟨0x6f5f6159ba08003fc1b00b8054821808202c,32,0x6a020804080ea01b600c006e80e600cc01d8049817d00b4016c06800d1015e0510085014e027401a803580c90056057409e813e02f804d408b8183⟩, ⟨0x6f5f6159ba11686b82000ff07c83a41b00a9043018008202d,28,0x2e0033c0bf007601ba026c06f0098016a02cc05880af016404e409d813c0222018c02300ad018602ec09d006a00d604f409f0109⟩, ⟨0x37afb0acdd04001fe0d805c02a410c041,40,0xc800940360016007e0104018806d00d2032004100ea030a061009a811c023c045c08b01130228060c09e00af02880428087814e008c02b406180bb00d401ac015801a02ba04f409f017c⟩, ⟨0x1bd7d8566e81f80f90748364152098043018008202d,27,0xb4021808201fc05f803b00dd0136037804c00b5016602c405780b2027204ec09e010a0222011805680c3017600ac09e813e⟩, ⟨0x36159ba08c03e41b20980430124070020,3,0x2080b20043⟩, ⟨0x6c2b37411808003fc1f20e806c82e01520980430204092041,44,0x1c4028004f00870148039003900d80112022c045012f024403f808a8113010401a4026004e005a00c40170188016602c405780b2027204ec09e0046015a030c05d809200cc00c0042002b027a04f80a200c9⟩, ⟨0x1bd7d8566e82000ff05c02a410c041,36,0x6201a401600c80102044c07880f201a801d80c4818700b6024c04900660060020c0420186021204f005781440214053802300ad018602ec064802b02ba04f409f017c⟩, ⟨0x19e8cf305001e00ea07303901c00c005182180f806a0300104070035,6,0x3380720110021c044808b⟩, ⟨0xdebed976159ba07f03e41e00d80640300130086035018008202c,62,0x6200bc023200dc02a801d0040004c0070001001001fc03d00fc011a033c0c58081006802a807000e8006005680730066009c00cc049805700b2016c05a8021003604dc05980b10164034006b00da015e04e409d813c0214043c02300ad018602ec09c013a00d401ac064802b003401d809e813e⟩, ⟨0x67a02e00f007503981c80e005182180d4068030012408202d,6,0x44017202a402240458107⟩]
def os : List (Nat × Nat) := [(351,0x1bd7d8566e82000ff07003201820b8054821808202c), (352,0xdebec2b37410007f83201820b8054821808202c), (353,0x6f5f6159ba08003fc1820b8054821808202c), (354,0x1b67d6305c01f20e907303901c00c105e02a414607f030012408202c), (355,0x6f5f6159ba08003f81fa0e806c03041700a904c021809203801800b0052020), (356,0x36159ba08c03e41b20d704c0218070020), (357,0xdebec2b37410007003041700a9043012408202c), (358,0xdebec2b37410007f03f01e00e106c0304170098043018009203801800b0052020), (359,0x37afb0acdd09204580fd07c83201820b80430104058008), (360,0x6f5f6159ba08003f41f20e10640304170098043018008202c), (361,0x6f5f6159ba08003201820b8054821808202c), (362,0x37afb0acdd04001820b8054821808202c), (363,0xdebec2b3741a808003fc1c00c105c02a410c041), (364,0xdebec2b37422c08003fc1f20c105c026010c06a034012408202d), (365,0x6f5f6159bacc688b42000ff07083781b00c805001a00c004101d00b4032008), (366,0x6f5f6159ba0d404001fe0c105c02a410c041), (367,0x6f5f6159ba08003fc1c00c105c02a410c041), (368,0xdebec2b4259bacc688b435c10007f83e41d20e106c02a41460a003000c005a020), (369,0x37afb0acdd04001fe0c105c02a410c041), (370,0x2a00b803c01cc0e4070028c0fe068030012408202d), (371,0x6c2b3741f808c04001fa0f907403601700980430158092038), (372,0xdebec2b3741a808003801b00c105c02a410c041), (373,0xdebec2b37422c08003f81f20d806082e0130086034012408202d), (374,0x1bd7db2ec2b3741e008003f81f80f00708360140098043018009203801800b4052020), (375,0xdebec2b3741a808003a41b00c105c02a410c041), (376,0x6c2b37422c08c04001fc0f907403601700980430158092038), (377,0x6f5f6159ba0d404001b00c105c02a410c041), (378,0x1bd7dc9ec2b4259bacc68a803dc1e00d704001fc0fd07c83a41cc0e406c02a41460a0039018008202d), (379,0x37afb0acdd04001b00c105c02a410c041), (380,0x1bd7d8566e82000c105c02a410c041), (381,0x6f5f6159ba08003fc1f20d806002e0130086030012408202c), (382,0xcf405c01f80f007503981c80e005182180d4068030012408202d), (383,0x37afb0acdd04001fe0f007083601900c005c026010c068030010407002d), (384,0xdebec2b3741a808003fc1d20d805c02a410c041), (385,0xdebec2b3741a808003fc1b00b8054821808202c), (386,0xdebec2b3741a808003fc1b00b80548218092041), (387,0x6f5f6159ba0d404001fe0d805c02a410c041), (388,0x6f5f6159ba08003fc1b00b8054821808202c), (389,0x6f5f6159ba11686b82000ff07c83a41b00a9043018008202d), (390,0x37afb0acdd04001fe0d805c02a410c041), (391,0x1bd7d8566e81f80f90748364152098043018008202d), (392,0x36159ba08c03e41b20980430124070020), (393,0x6c2b37411808003fc1f20e806c82e01520980430204092041), (394,0x1bd7d8566e82000ff05c02a410c041), (395,0x19e8cf305001e00ea07303901c00c005182180f806a0300104070035), (396,0xdebed976159ba07f03e41e00d80640300130086035018008202c), (397,0x67a02e00f007503981c80e005182180d4068030012408202d)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 351 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x3559aa4d4068333c19d8c826343181864be65e32e116f8b5a5a52d11608ab4559297924890247b23a11808ac4372180fc07de3791b98d746b633d1880bb84e425c12a88fc46c23510888083e01dd0e286fc36a12906f03401720b2051825411804c00e004c006002 else (if page<2 then 0x7a4bc35db0ed5748398dbc8dae6d3b699a84d416a0343d9eccf5678321d902c7461b2fc963eb16573ab895c2aa3531290945aa244f1269d3389854baa5d12e49664b2a5592a8951492a4691ce8e342ca15108c8444169f50f3c77239e9c78da26cd3659b18d7e6be else 0x9f7cf7e7af3c99e2cec67533a69bccd6a55f2ad9554aa65512a094b4a0e4f5261930496e44f224909483e41b1eb8f1475a3ab1c78dbc69e29914a89e44d625712587a413a09b04c823c10207103181840760350017f4bf81fb8fd97eabf41f78fb17cbbe11edef4a)) else (if page<4 then 0xbd7deb6f537a5bd05e6ef23782bbedddaee7770bb6dd66eaf753b8a5c3ad9d6ccb655b06d6b6a2b4eda3acfd66eb36599acb5653b275902c7360fad8d6aeb495a2ad0d66ab33594ac95642b1d58dabcd57ea9d530a91d46e99b4c2a4d526690f46ba1f50ae8433fc else (if page<5 then 0xd8a685b429a12d08e84341fa0ed0467fb3df9eecf6e7af3d59dbced674b39f9c4ce0e70335b9a7cd0e60f2fb964cb1e57f2bd95dcae656b2a394dca6652f295948ca064ff27b93cc9de4a32078abc4c61ff0f1864c2be113063821c0de02f015809c03df16f897b2 else 0x781bc0be04efaf7d3be3debef37737b95dc2edd76b7b59dabed576a7a49d21e5d72db8ebc2ae13705b80fbffdeeef4b74db73))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 63, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6692 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 319) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6692 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (seedRef (i)-0) := by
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
    · by_cases hh256 : i<256
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6692) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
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
theorem origin5Pg319 : ∀ k : Fin 1, 6921 ≤ seedRef (319+k.val) ∧ seedRef (319+k.val) < 6990 ∧ seedMask (319+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (319+k.val)-6921) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 319 ≤ i) (hi : i < 320) : 6921 ≤ seedRef (i) ∧ seedRef (i) < 6990 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (i)-6921) := by
  have h := origin5Pg319 ⟨i-319,by omega⟩
  rw [show 319+(i-319)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6921 ≤ i) (hi : i < 6990) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh5) (i-6921) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 6921+(i-6921)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt5 (i-6921) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg320 : ∀ k : Fin 1, 6990 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 7047 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (320+k.val)-6990) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 320 ≤ i) (hi : i < 321) : 6990 ≤ seedRef (i) ∧ seedRef (i) < 7047 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-6990) := by
  have h := origin6Pg320 ⟨i-320,by omega⟩
  rw [show 320+(i-320)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6990 ≤ i) (hi : i < 7047) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh6) (i-6990) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 6990+(i-6990)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt6 (i-6990) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg321 : ∀ k : Fin 1, 7047 ≤ seedRef (321+k.val) ∧ seedRef (321+k.val) < 7099 ∧ seedMask (321+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (321+k.val)-7047) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 321 ≤ i) (hi : i < 322) : 7047 ≤ seedRef (i) ∧ seedRef (i) < 7099 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-7047) := by
  have h := origin7Pg321 ⟨i-321,by omega⟩
  rw [show 321+(i-321)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 7047 ≤ i) (hi : i < 7099) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh7) (i-7047) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 7047+(i-7047)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt7 (i-7047) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg322 : ∀ k : Fin 2, 7099 ≤ seedRef (322+k.val) ∧ seedRef (322+k.val) < 7164 ∧ seedMask (322+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (322+k.val)-7099) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 322 ≤ i) (hi : i < 324) : 7099 ≤ seedRef (i) ∧ seedRef (i) < 7164 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-7099) := by
  have h := origin8Pg322 ⟨i-322,by omega⟩
  rw [show 322+(i-322)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 7099 ≤ i) (hi : i < 7164) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh8) (i-7099) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 7099+(i-7099)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt8 (i-7099) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg324 : ∀ k : Fin 5, 7164 ≤ seedRef (324+k.val) ∧ seedRef (324+k.val) < 7225 ∧ seedMask (324+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (324+k.val)-7164) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 324 ≤ i) (hi : i < 329) : 7164 ≤ seedRef (i) ∧ seedRef (i) < 7225 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (i)-7164) := by
  have h := origin9Pg324 ⟨i-324,by omega⟩
  rw [show 324+(i-324)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 7164 ≤ i) (hi : i < 7225) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh9) (i-7164) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 7164+(i-7164)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt9 (i-7164) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg329 : ∀ k : Fin 1, 7283 ≤ seedRef (329+k.val) ∧ seedRef (329+k.val) < 7330 ∧ seedMask (329+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (329+k.val)-7283) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 329 ≤ i) (hi : i < 330) : 7283 ≤ seedRef (i) ∧ seedRef (i) < 7330 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (i)-7283) := by
  have h := origin11Pg329 ⟨i-329,by omega⟩
  rw [show 329+(i-329)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 7283 ≤ i) (hi : i < 7330) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh11) (i-7283) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  simpa only [show 7283+(i-7283)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt11 (i-7283) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg330 : ∀ k : Fin 2, 7330 ≤ seedRef (330+k.val) ∧ seedRef (330+k.val) < 7387 ∧ seedMask (330+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (330+k.val)-7330) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 330 ≤ i) (hi : i < 332) : 7330 ≤ seedRef (i) ∧ seedRef (i) < 7387 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (i)-7330) := by
  have h := origin12Pg330 ⟨i-330,by omega⟩
  rw [show 330+(i-330)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 7330 ≤ i) (hi : i < 7387) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh12) (i-7330) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  simpa only [show 7330+(i-7330)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt12 (i-7330) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg332 : ∀ k : Fin 2, 7456 ≤ seedRef (332+k.val) ∧ seedRef (332+k.val) < 7517 ∧ seedMask (332+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh14) (seedRef (332+k.val)-7456) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 332 ≤ i) (hi : i < 334) : 7456 ≤ seedRef (i) ∧ seedRef (i) < 7517 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh14) (seedRef (i)-7456) := by
  have h := origin14Pg332 ⟨i-332,by omega⟩
  rw [show 332+(i-332)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 7456 ≤ i) (hi : i < 7517) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh14) (i-7456) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  simpa only [show 7456+(i-7456)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt14 (i-7456) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Pg334 : ∀ k : Fin 7, 7567 ≤ seedRef (334+k.val) ∧ seedRef (334+k.val) < 7619 ∧ seedMask (334+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh16) (seedRef (334+k.val)-7567) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Eq (i : Nat) (hl : 334 ≤ i) (hi : i < 341) : 7567 ≤ seedRef (i) ∧ seedRef (i) < 7619 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh16) (seedRef (i)-7567) := by
  have h := origin16Pg334 ⟨i-334,by omega⟩
  rw [show 334+(i-334)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Lift (i : Nat) (hl : 7567 ≤ i) (hi : i < 7619) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh16) (i-7567) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  simpa only [show 7567+(i-7567)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt16 (i-7567) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Pg341 : ∀ k : Fin 10, 7619 ≤ seedRef (341+k.val) ∧ seedRef (341+k.val) < 7687 ∧ seedMask (341+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh17) (seedRef (341+k.val)-7619) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh17]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Eq (i : Nat) (hl : 341 ≤ i) (hi : i < 351) : 7619 ≤ seedRef (i) ∧ seedRef (i) < 7687 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh17) (seedRef (i)-7619) := by
  have h := origin17Pg341 ⟨i-341,by omega⟩
  rw [show 341+(i-341)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Lift (i : Nat) (hl : 7619 ≤ i) (hi : i < 7687) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh17) (i-7619) := by
  simpa only [show 7619+(i-7619)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt17 (i-7619) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7687, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State17) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs324 : i < 324
  · by_cases hs320 : i < 320
    · by_cases hs319 : i < 319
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
    · by_cases hs321 : i < 321
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs322 : i < 322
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
  · by_cases hs332 : i < 332
    · by_cases hs329 : i < 329
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs330 : i < 330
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
    · by_cases hs334 : i < 334
      · obtain ⟨lo,hi,eq⟩ := origin14Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin14Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs341 : i < 341
        · obtain ⟨lo,hi,eq⟩ := origin16Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin16Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin17Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin17Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 47 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh18) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 47, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh18]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State18]
  by_cases h : i<7687
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7687 < 47 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7687) hj
    change Sat f (wantedMask (i-7687))
    rw [q]
    exact outGood f good _ hj
