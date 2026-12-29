import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0xdeb813c09a030010007c010005, 0x6f5c09e04d0178080010005, 0x6f5f37406f034013c09a0490180080010005, 0x6f5c0aa04d01a8090010005, 0x6f5c49005502680d4010005, 0x16005, 0x1bd713281a00880300148098018005, 0x13401a005, 0x26005, 0x37ae04d0248090028005, 0x37ae04401680a4028005, 0x1bd7d7a03501980c801680a4028005, 0xa401a00a004901c806402a005, 0x6f5c09a04901a80a4032005, 0x1bd7d63033019005502480a4032005, 0xdebea6c3f00f007283841980b805482000e205902480a4032005, 0x5200f20680268124032005, 0x5200d00550280124032005, 0x6f5c49004d02480d403a005, 0x46005, 0x1680a404a005, 0x1a80a404a005, 0x2a001c80a404a005, 0x4a00d003801680a404c005, 0x49012806001a00c003801800a404c005, 0x2a009401c409203801a80a404c005, 0x5200ce04f0268124052005, 0xdeb83c00e2067026812405a005, 0x14803781a00c804e026812405c005, 0x1bd7d4d69004901c008002e015a0a905002640c004d0248100074005, 0xf807203881bc0d406402b011c074005, 0x12c85300d805c0280134088005, 0x26812408a005, 0x35e80d4066032008a005, 0x290068026812408c005, 0x29006802b8134092005, 0x29006802c0134092005, 0x2900790388154092005, 0x1ac8d4d85201c20d1034019c092005, 0xd850330098005, 0x7203501980c8056027011c044006, 0x28c06602b013808e006, 0x116831814c096047022010e006, 0x118831814c096047022010e006, 0x6f5c0a00300100038018008, 0x6f5c0a002f010007c018008, 0x6f5c09e0490178080018008, 0x1ac6108823c10e0710180080018008, 0xdebe84811e0870280080018008, 0x12803c819c06a0300148098048008, 0x9401a00700300148098048008, 0x1b0a0a403841b209903c8140052008, 0xa401a00ce05702a8124088008, 0x290110048014009, 0xa603300d8050026812808800c, 0x53019806b028013408800c, 0x2980cc02e013c09a04a024808802400f, 0x3780fc05e00f, 0x27812c08e00f, 0x11e00f, 0x17403a015, 0x2e81640aa015, 0x12a015, 0x4d80ec03801b80c804c016, 0x4d80ec03e01c00dc04c016, 0x4c8164032017, 0xdc983841440a104081c4044018, 0xcf306601b00b805a821c044018, 0x1a9c0640260090018, 0x1af411683e01700a004c822010e0660320164092018, 0x1b0a11682e01400880438164092018, 0x198070835c1700a004c822010e018, 0x1b00c605c029814009904b023810e018, 0xd806302dc1520a004c823810e018, 0xd406601d00d805c02c01520a4050026410e018, 0x11883601700b5050026410e018, 0x10007c83a01ca0d505c026410e018, 0x6798130018, 0x6a68130018, 0xcdd0384142018, 0x6798142018, 0x492018, 0xd4d00e8042019, 0x4c8164042019, 0x26412e0920042019, 0x6798042019, 0x1c80d4052019, 0x1c80dc052019, 0x4b806002c80e4052019, 0x3c80e4052019, 0xdb385e01f00810388124052019, 0x6f5f615ac6d4d08841d00e506603201700a90438160074019, 0x2c815c092019, 0x1af5d2083200b2019, 0x2b807c03001740a801c, 0x679813801c, 0xcf3028813c01e, 0x50010004101f00f0070020, 0xd4d0104074021, 0xd4d0300074021, 0x60810407e021, 0x608204082021, 0x6798082021, 0xcf466ec144022, 0x9602b00e204d01e00c005a024, 0x14a025, 0x1bd707802b80fe07103400bc054026, 0x4d80ec03e01c00dc064026, 0x5480e4052027, 0x19c08e027, 0x14e027, 0x5c02a410e028, 0x5480e4062029, 0x1c4062029, 0x3c80e406a029, 0x2080e406e029, 0x3c80e406e029, 0x4b80810388104072029, 0x3c8104072029, 0x34800b605a0104072029, 0x25c03c8180072029, 0x29006702a813c092029, 0x34819c092029, 0x3881a4092029, 0x3c81a4092029, 0x2e00f003881ac092029, 0x25c0bc02000f207603a01a00c0029, 0x960152029, 0x15602b, 0x1a1405702b005c02c, 0x2000e5068830416a0ad054829808002c, 0xd603b01600ad055029011802c, 0x1a9c06082b014202c, 0x11083b01780b005702b414802c, 0xd0a679c15802c, 0x684815802c, 0x6a6815802c, 0x4ba02c, 0x5c01e008003881a009a02d, 0x3881b409a02d, 0x684815c02e, 0x6a6815c02e, 0x2080fc06e02f, 0x3881bc09e02f, 0x82031, 0xe6033, 0x1b407a02f01700b505682a4128034, 0xda03d01780b805a82c8148034, 0x1a40d0986d01e80bc05c02c8148034, 0xd20684c168034, 0x68f8168034, 0xd4d6900168034, 0x4ca034, 0xd20684c16c036, 0x68f816c036, 0xd4d690016c036, 0xdeb83c01900b8038019c074038, 0x9640d2039, 0xd1f83a81c00c0035018008003a, 0x1a9cd1f830008003a, 0x3727a4104081c408203a, 0x1a9cd1f832009003a, 0xd8507381dc0e106b821c09c03a, 0x68fc14209904081c40c803a, 0x42007e03e01c80d403a, 0x1b0bd2083a81c008103e01c80e203a, 0x6a6b47e03a, 0x6a7348203a, 0x17a03d, 0x60820408203f, 0x2040fe03f, 0x1a9c0640300090040, 0x26412e09200c0040, 0x7002000c105a8274132040, 0x10007c83d01d00d506082f0132040, 0xe004001820b505682a4140040, 0x6a6838010005e02e0140040, 0x6a68180040, 0x15005c00fe071034019c0a0041, 0x1f00e004081c40c8041, 0x1b6704081c80e2041, 0x4081e40e2041, 0xf807002040e2041, 0x1b9307c02040e2041, 0x1b0b0780380102041, 0x304142041, 0x37813c096047, 0x1bc0ce047, 0x1dc0ce047, 0x18e047, 0x6a68190048, 0x14409a049, 0x3c81640aa049, 0x5c01e008003881b80ce049, 0x2c4152049, 0x1ac8067033009c04c, 0xd646a6c19804c, 0x6b1819804c, 0x1c40a204d, 0x5c01e008003e81c40d004d, 0x3e81c40da04d, 0x35e9a9b0f004001c20d805001800ac04e, 0x35e9a9b070837c0ac04e, 0x4600f0073034019e0cc06302b811c04e, 0x10e83781a00cf066031811c04e, 0xd646a6c19c04e, 0x5c01e007103701b00d0050, 0x5c01e008003881b00d0050, 0x5c01e008003881b80d0050, 0xd630330190051, 0x35ebac70fc04001d00d805c01e00ac054, 0xd7a6b1c1a8054, 0x6c281a8054, 0xd7a6b1c1ac056, 0x6c281ac056, 0x1b2059, 0x2040fa05d, 0x1ba05d, 0x36cc0e003501980c8060, 0x1f00e003c01980c8060, 0x1b0b07001980c8060, 0x1b0b07803800e0060, 0x6e4c45a0f807083601aa0d004382040e2060, 0x1b0b07e03800f8060, 0x1e008003f41c20d50680280132060, 0x4b824805e82b413a060, 0x33cc1e008003841b00d706a8340140060, 0x26412e0920180060, 0xf004001c20dc06b835419e060, 0x7802000e106f03701b0060, 0x6bd41c0060, 0xd9c6c2c1c0060, 0xdb36c2c1c0060, 0x6e481c0060, 0x1b9203901a80cc064, 0x1b66d8581a80cc064, 0x1b0b07801c00cc064, 0x2020e106081e00cc064, 0x1b0b07c01e00cc064, 0x6c2c2020f907903840cc064, 0x6bd40cc064, 0x2c40e0064, 0x36160f803f01f00f0064, 0x1af507f03e41ea064, 0x1ca065, 0x1b6407503980d4066, 0xd9c83980d4066, 0x366e0f807801e00e0067, 0xe6067, 0xdb36ce41d406a, 0x1da06d, 0x1de06f, 0x6d941f00f207801e00e4070, 0x6e4f58e0f207482a40f0070, 0x36ca1010790384182070, 0x1b0b0808384182070, 0x36ca10107c83c81c2070, 0x6d9c1e0070, 0x6e481e0070, 0x1b6707e03c80f8072, 0xea073, 0xee073, 0xfa073, 0xfe073, 0x1b9307c01f80f8078, 0x1b9307e03e00f8078, 0x1f2079, 0x6bd40fc07c, 0x6bd41fe07c, 0x202081, 0x2a4112087, 0x116087, 0x87418c0b7054826411c087, 0x29c11e087, 0x33c11e087, 0x126087, 0x5b826412e087, 0x6b826412e087, 0x6b827c12e087, 0x29c12e087, 0x146087, 0x6a01d00b805782a4148087, 0x5782a414e087, 0x5b82a414e087, 0x31c14e087, 0xd403a01700b505782b4152087, 0xd403a01ca0b805b82b4152087, 0x37ae1a907802e0152087, 0x6b833c18e087, 0x19806b83541700b5050026412c088, 0xcc03e41aa0b5050026412c088, 0xd403a01700b00548298148088, 0x21d04f027012408a, 0x22d070828412408a, 0x231070828412408a, 0x111837016a0ad050027413208c, 0x2b413a08d, 0x1a208d, 0x1a208f, 0xeb03841b00d7069031813e096, 0x492098, 0x2a013206d01ca0d505e02e016a099, 0x7083641aa099, 0x7083641ae099, 0x7c83841b2099, 0x7083741aa09d, 0x132097014209f, 0x70837c1ae09f, 0x67981c20a1, 0x6a681c20a1, 0x8841e80ec07403941880a4, 0x7282b41520a5, 0x150039416a0a5, 0x7e02000f9072836016a0a9, 0x7c83a41ca0a9, 0x4ba0ac, 0x6082f416a0ad, 0x7e82f416a0ad, 0x4921c0080030416a0ad, 0x7e830417a0ad, 0x6c816c0b3, 0x4ca0b4, 0x7a83941aa0b5, 0x7c83d41ca0b5, 0x7e02000f907a03a01b00b8, 0x1c406a03301900c5, 0x3841a20cf, 0x70837c1ae0cf, 0x7481a80d3, 0x7c83841b20d5, 0x7e83841ba0d5, 0x7c83d41ca0d5, 0x1ce0e5, 0x3d41d20e5, 0x1d60e5, 0x1e60e5, 0x7e83e41ea0e5, 0x37ae129, 0x37ae12d, 0x37ae137, 0x37ae141, 0x40a147, 0x37ae149, 0x37ae14d, 0x40815d, 0x37ae171, 0x37ae179, 0x438199, 0x440199, 0x444199, 0x450199, 0x45a199, 0x462199, 0x4421ad, 0x4421b3, 0x4421b5, 0x4441b5, 0x4401c1, 0x4461c1, 0x4581c1, 0x4421c5, 0x4521cf, 0x4421d3, 0x43a1d7, 0x4381e1, 0x4461e1, 0x45a1e1, 0x4601e1, 0x4401f9, 0x4581f9, 0x4601f9, 0x542259, 0x33cd9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0x366db0b, 0x36c9b0b, 0x3725b0b, 0x37afb0a078038419808e038819c0c005002480e8052005, 0x35418c0b80530280132096047022010e018, 0x1bd707803901980c805c02a410e03a, 0x37afb0b07c03c00e20660320124052019, 0x6e4f5359e611603e01ca0b80568280102071, 0xd7a83e01e0071034019c0c0049, 0x6f5c1e00cc06402e0152087038818009803a, 0xdebebd35379e6cdd0a802000f907083301900c6047021c0c005002680bc052019, 0xcf304001b00c105c02d415a0a9050021c080018, 0x6d9f4281a807c83c01ca0d806082e016a0ac054828010e071033814008002c, 0x6f5c1e00cc06402e0152087038818009003a, 0xdebec2b3740f007082a410e08003881900c004d02480e8052019, 0xd8504001c20d806b83541980c6047018009c03a]
def ts : List Step := [⟨0x6f5c1f00f006602a410e07103301900c004d02480e8052019,56,0x2e2039c01680db023004d408e003a00c4023c01e00020006063c087818e02ee00b8019017900a802a00bd80d802fa035806e8186002600480880001006e001c005015900e60024064002501b2009805f802400fa0560034817802f402a40be017e01e4046800a8000⟩, ⟨0x6f5c1f00f005c02a410e08003881980c80600268124074018,54,0x77801f00ca019000200a402d60580024816901140140024017b00a203600be80dd01e002000838106004003f404580c901a402300880037000e00280ae0073019001fc0ad80260048009403e807102b001a40bc017a015205f00bf00f2023400540000053⟩, ⟨0x6ce33cc22c09603e01ca0e005c02801020710300134052005,15,0x1a800b00aa011402c80c3817b02fa02d407580e901ec01cc0878169⟩, ⟨0x1bd712c83c019808103881a00cc06002c815809a04702200b4052005,18,0xab815a0056018005e00da007e00f801c002101a00030046800102b2056c00480c8⟩, ⟨0x37afa40d0909701f00d806302e015208704081c40d406803301900c0056028010403000c,33,0xab00da0068038004a013a045c0bd8093020e012c06c017d01d800c807800b900d001dc05b8037002a001c005000002a60554039807100a6013c0290177⟩, ⟨0x1bd7d0903e01ca0b8054821c10207103501980c004d02480e8058018,50,0x94812a0266057c03080d5008a0050002801702f6050c04d001f015c0650044819202d2011c029004f02ee044001b8015000e00280aa00090190009406c8026017e009003e80710000056007c014e015205f00bf00f201ec014c087808b⟩, ⟨0x1b9307c03941c20d806a830416a0ad054829814008704081c40c002c,6,0x700169010802c408780b9⟩, ⟨0x37ae0f807803941980b8054821c0e2066030013409203a,55,0x5a4057804700c2013c044019600e0005000401430134035405700a1004e011005c80f001bc06080be817b015005e40ca808b0326043c0c88053032004680880015010201cc004807f02b60088012002501b2009803e8071000005600bd00a902f805f807900f6⟩, ⟨0x6f5f47c1a807403941700b0054821c0ec06f02800e006803201800b003200c,25,0x6d007601c0047009c005c049408f812000ae04e80448177013005e40880037002a001c005000002ea02040388155⟩, ⟨0x6f5c1e00e506602e015208704001c40cc0600268124074019,58,0x97005600aa0010065812702e005cc00880f101bc05f40bd80a80330024c083805a0040022c06480d20118044408a8037000e0028090815100e6002406400c400fe056c012002501b2009803e815800d205e00bd00a902f805f807900f60234005409e01970134003c0388000⟩, ⟨0xdebe8f835010007c83941700b0054821c0d406603001640ac04d02380d0058019,45,0x43025c01040728093020e04f801500950284000c0b2816400e0023804e0172024a047c09000570276051409d008902ee02600bc8110000200dc00a8007001400000ba808102aa03d806c813c013401680458071⟩, ⟨0x1bd7d0906a01d00e505c02a410e04f02480b003200c,13,0x8e023600c009c8057011205dc01b8071002a001c0050000⟩, ⟨0x37ae0f007283301700a904381c40cc0600268124074019,72,0x10604f801800e500ac025809701420246047408c811b024a04e804b819b0196049c0b0817002ca05900b98172028c053406f00d501ae05f40bd80a80334022c0c9810f03320268009800f022204540880037002a001c00501750102048400480c8018801fc0ad80220048009406c802600fa01c4000015802f402a40be017e01e403d809e0197⟩, ⟨0xdebe90347c1a807603a01ca0d805c02c015208704001a00c004401800b003000c,30,0x48006300f201a009f00ae01ca02a80040087011c01c00af009c02360494026012002720148027808902ee05e4000011000e20558029808b⟩, ⟨0xd7a6a6f4241a808003a01ca0e106c02e01600a9050021c0e206f0300158058018,11,0x32c048816f011c057c08d804c0272013c0448177⟩, ⟨0xdebe90342625c12406a01d00e505c02b415208703b01bc0d00600268124064030,31,0x78002009000cc01b403a80ae01ca0020038009b024a048009c8110006e01c4003800a02aa056007b000901880088034817802f4046800a8000⟩, ⟨0x6f5c1f20f007282e015208704001c40cc0600268124074018,62,0x4b813b000c05d006a8162009c01240278088033e067802880f101bc035c0be817b015006740498107004003f004580c901a403440460110006e001c005012102a201cc00480c8018801fc0ad80220048009406c802600fa01c40ac006902f005e8054817c02fc03c807b011a002a000009e0053⟩, ⟨0x1bd7d1f06a01f20e506c02e015208704081c40c004902200b003000c,30,0xd809800ee04ec057017400100588038004c024a04e4029004f011205dc0bc8000022005d4040815300e6031003e80710278014c087808b⟩, ⟨0xd7a6a6f4241a80b804001f20f007283841b00c605c02c01520a004381c40d006002b0140058018,28,0x25a04980a500e302da05b0043815d02bc03f008d8049022e01380680139009e0678044817702220454088013c00a6022c06b817b⟩, ⟨0xdebed9f481a1312e09203500e807282e01600ad054821c102071034018008800c,19,0x1b40498107016c01dc05580ae01ca0020038009b024a048009c8000022005540398071⟩, ⟨0x1bd707803941980b8054821c0e2066030013409203a,58,0x9d809702e800180b100d50092013802780880346068802200ed01bc060806b817d02f602a00d0808b0326043c0d00053033804f00cb817a015205f00bf00f2023404400408037002a001c005012101ec002406400c400fe056c011002501b2009805f802400fa01c40000158⟩, ⟨0xd9c0a804c825c07c03941c00b805a82b410207c03c01c40c0054,17,0x16802cc050009780b3025c04fc0bd80ae021603580be80b501d603a407b010f⟩, ⟨0x1bd7d1f09901f00f0072833018c0b8054821c10207c03c01d80e206703001640ac0500270124074034016009803200c,51,0x32c0c3816e0058044808b011d01380108021812e015c02b005c80f4030404d80c181a50064015c0448177013005e40880001006e0054003800a02ea02040aa80f601b2043c0c4001300fa0560000005a011603ec02e015c02a001fc0ad8071⟩, ⟨0x37ae0f807803941980b8054821c0e20600268124074019,51,0x5b807300ce02980330014010b01d2060808a00d501ae05f4067817b0150069807d805c0026003c009015c02a001fc0130025017e007000e80be001001bc03980090044043c06180ca01a002f4012000002b003200ad817e0310069003e8071⟩, ⟨0x1bd707c03c01ca0cc05c02a410e071030013409203a,41,0x31030605f405300f40170019c05b80b4015c039402981a7006e0054003800a02ea020407b007f01f4022c00e800800de01cc00480220186032806800bd0348009000001580190056c03e8071⟩, ⟨0x6f5f47c26408003e41d80e506c03301900b005702a414809604381800a00340160064018008,26,0x9700e50248051c09f013402c204e0043816a00c405cc0b9002f00ae04ec0a2808e011205dc04c017902340440045813c⟩, ⟨0x68fc4c825c07c83c01d00e507002b410207c03501800a803a,15,0x2c0097014102a402b805000d501c202e80740150021e05f40bd80a8⟩, ⟨0x6f5f47fa1215009901f20f007603a01ca0d8066032018c0b805802b814808e04382040f807203881a80d006002b015009a03a01600a404c019,46,0x9580e2028e02140970170027005a80b18082015c05cc0b900f500d8041405b00d4021c04340bf818a035404d0031002f00ae05d8047008902ee046801b8015000e002807b015100120000064008b021e04300bd80a8⟩, ⟨0x6e4f42626412403e41d80e506c02c015c0ad054829010207103000e806802c,10,0x438172027c04ec04b80a2015c0394045810f⟩, ⟨0x1af4d4d85202000e106c033018c0a004701a00ce06002b0138092005,7,0x3380b70028019e0330065817e⟩, ⟨0x1bd7d1fe84c4c80f907803b01ca0cc064031816c0ae05682a414808e04081f00ec07103501a00ce06002c81580a804e02480e80700340160098032005,23,0x108056009b021a017c0d68043014a04b80d601aa02aa056007b00c401b2022c087813c030405f40bd80a8⟩, ⟨0x347fa130d403e41e00e507003601700ac054821c10207c03881a80ce06002800e806802c,16,0x10c05f00c600a002fc025c0bd00ba01d003a8053815001f405f40bd80a8⟩, ⟨0x6bd353614808003c01cc0e106c033018c0ae047021c0d0067030015809c049,9,0xcd025000a006781ad02fc044408a8000⟩, ⟨0x6f5c1e00cc06402e01520870388180074019,72,0x8604b802100ae0158026c05b010d00be05fc0d801af035c06ac05401a9023a044c08c811b024a01ac01a005a0026003c0880037002a001c00501750102054c0aa8121029c031003f802501b2009805f80fa003802f8045801d001001bc03980090044043c06180fc0194034005e81a4004800000ac00c802b601f4038813c035006340c48185⟩, ⟨0x37ae0f006603201700a904381c40c003a,57,0x1ad01d200f40be80fb005c04340bd80b600ce02ec05a00a8015c03940d08053036206a0065010f01a0030c004008b017a01bc00e801c01f4069005f80d9004a0090013002200fa01fc0c680c8001206240398037002a001c005000002ea0204038815802b604840a80185⟩, ⟨0x37afb0bd7a6b1f535a40cf303841980c805c02a410e079038019c0c0039,32,0x6c008c06a80d7026004c40c581010166026409e805000f000cc03d005b006e0054003800a02a6056009b807c018000600ba8081000001b80390071⟩, ⟨0xd4d690347c1a807403941700b0054821c072019,11,0x49409d011d0132027002c0059022005d40408071⟩, ⟨0x37ae0f006603201700a9043818009803a,54,0xae80ce009204880a481480228035c062803600f6008c06a804e00a006d008100ff01f206cc0bb817900f8027809b80c0015003b806f81810300031801480c7022000dc0388015000e002800001580242054408200f301ec0614054817c02fc05fc08181b2⟩, ⟨0x36ca0f807903c00f0070,5,0x10a0212042007f0104⟩, ⟨0x5200f204d02480a4032005,2,0x9007e⟩, ⟨0x6f5c1e00cc06402e01520870330180074019,61,0xd8031e0178018005d011e04780b9011b024a05180a58102027806d80db8144027400c806b009900a800400078110006e0054003800a02ea020403881580242054407980a902f805f80bf8179015003dc0a7015001b800e401100c002f6034c0be80ee02b2002400001b501ec061408181b2⟩, ⟨0xdebec2b48010007083601980b8054821c0f20600268124074018,47,0x19000f80300114023c00c8076023801c004e818f0308012c09600e4006e0054003800a02a600240bb81790150014c05f802401ac03080b48048004c045c0b7815f00920360012807e00e200000ac0050026e05ec0be8110⟩, ⟨0x37afb65d8569001e40e106602e015208703c81c00c00500268124074018,37,0x700034061003c0092006402cc03281000372045c06b00d8017e03080128024004c00d403f0110006e01c400a80070014054c0ac0009000005e4054013700a601400bd817d⟩, ⟨0x37ae0f006603201700a904381980c003a,45,0x1740276013404c800601ac01380990102027806d80dd005000a606e009b80dc01ee00e401100c001a605ec0be80ee006e01c400a80070014056407b014e02a005440c280a902f805f80bf8103036400240da8000⟩, ⟨0x3727a9c0d403941900b8054821c0f007002400e806c034,16,0x24a047409d00ff013802600bd80a3018004400ba808100e2054407980f6⟩, ⟨0x37afb93d4e06a01ca0c805c02a410e07002680e8072019,14,0x7000b018206f002d805900b0056000c01750000027c0408071⟩, ⟨0x1bd7d7a68f83500e507083301900b8054821c0f20700300120072018,32,0x80025000681650260053c0b3818b024002c4080813e01380260056813d011601d803a007800f40000038804602f805f80be817b018001480bb8179⟩]
def os : List (Nat × Nat) := [(400,0x6f5c1f00f006602a410e07103301900c004d02480e8052019), (401,0x6f5c1f00f005c02a410e08003881980c80600268124074018), (402,0x6ce33cc22c09603e01ca0e005c02801020710300134052005), (403,0x1bd712c83c019808103881a00cc06002c815809a04702200b4052005), (404,0x37afa40d0909701f00d806302e015208704081c40d406803301900c0056028010403000c), (405,0x1bd7d0903e01ca0b8054821c10207103501980c004d02480e8058018), (406,0x1b9307c03941c20d806a830416a0ad054829814008704081c40c002c), (407,0x37ae0f807803941980b8054821c0e2066030013409203a), (408,0x6f5f47c1a807403941700b0054821c0ec06f02800e006803201800b003200c), (409,0x6f5c1e00e506602e015208704001c40cc0600268124074019), (410,0xdebe8f835010007c83941700b0054821c0d406603001640ac04d02380d0058019), (411,0x1bd7d0906a01d00e505c02a410e04f02480b003200c), (412,0x37ae0f007283301700a904381c40cc0600268124074019), (413,0xdebe90347c1a807603a01ca0d805c02c015208704001a00c004401800b003000c), (414,0xd7a6a6f4241a808003a01ca0e106c02e01600a9050021c0e206f0300158058018), (415,0xdebe90342625c12406a01d00e505c02b415208703b01bc0d00600268124064030), (416,0x6f5c1f20f007282e015208704001c40cc0600268124074018), (417,0x1bd7d1f06a01f20e506c02e015208704081c40c004902200b003000c), (418,0xd7a6a6f4241a80b804001f20f007283841b00c605c02c01520a004381c40d006002b0140058018), (419,0xdebed9f481a1312e09203500e807282e01600ad054821c102071034018008800c), (420,0x1bd707803941980b8054821c0e2066030013409203a), (421,0xd9c0a804c825c07c03941c00b805a82b410207c03c01c40c0054), (422,0x1bd7d1f09901f00f0072833018c0b8054821c10207c03c01d80e206703001640ac0500270124074034016009803200c), (423,0x37ae0f807803941980b8054821c0e20600268124074019), (424,0x1bd707c03c01ca0cc05c02a410e071030013409203a), (425,0x6f5f47c26408003e41d80e506c03301900b005702a414809604381800a00340160064018008), (426,0x68fc4c825c07c83c01d00e507002b410207c03501800a803a), (427,0x6f5f47fa1215009901f20f007603a01ca0d8066032018c0b805802b814808e04382040f807203881a80d006002b015009a03a01600a404c019), (428,0x6e4f42626412403e41d80e506c02c015c0ad054829010207103000e806802c), (429,0x1af4d4d85202000e106c033018c0a004701a00ce06002b0138092005), (430,0x1bd7d1fe84c4c80f907803b01ca0cc064031816c0ae05682a414808e04081f00ec07103501a00ce06002c81580a804e02480e80700340160098032005), (431,0x347fa130d403e41e00e507003601700ac054821c10207c03881a80ce06002800e806802c), (432,0x6bd353614808003c01cc0e106c033018c0ae047021c0d0067030015809c049), (433,0x6f5c1e00cc06402e01520870388180074019), (434,0x37ae0f006603201700a904381c40c003a), (435,0x37afb0bd7a6b1f535a40cf303841980c805c02a410e079038019c0c0039), (436,0xd4d690347c1a807403941700b0054821c072019), (437,0x37ae0f006603201700a9043818009803a), (438,0x36ca0f807903c00f0070), (439,0x5200f204d02480a4032005), (440,0x6f5c1e00cc06402e01520870330180074019), (441,0xdebec2b48010007083601980b8054821c0f20600268124074018), (442,0x37afb65d8569001e40e106602e015208703c81c00c00500268124074018), (443,0x37ae0f006603201700a904381980c003a), (444,0x3727a9c0d403941900b8054821c0f007002400e806c034), (445,0x37afb93d4e06a01ca0c805c02a410e07002680e8072019), (446,0x1bd7d7a68f83500e507083301900b8054821c0f20700300120072018)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 400 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x25a927c88243121390247563a71940c105de2d31690a1850027b13689983f41f90f8079038c1c30dc86bc35a1a90d3866c32e1880c385f42f016109b04d0260124091848823410f07f83f81d60ea07082b01460a204f826812408b03981b00ca06002f817405e02b else (if page<2 then 0x4c1a5f92f89794b8a52528c9444a1a4c5260929490a47919089944a21f10d086142da07cff87b93d89ebcf547a33ab1c2cd8e6c434999a8ca0615302980cbfa5fa2f897bcbd45e82d696acb545a22d095c4aca5612ac1558aa453a29c94d0a1450727093149864bc else 0x71e38edc74e306f0b75db88dbe6dcb6e1b6ad9d6ca35edad8d626ae3511a64d2d693b46d936c9964331f18dcc58628b115884c36616af85788bc35e0ae1d70cb855c1ae016fcb5158dac215c0ad45682b3d4aea5450c2855428a12505a80d3ee9e84eda761392998)) else (if page<5 then (if page<4 then 0x8fbc7b23d51e08e1c66e3311828c0c5f62d115e8aec5662a714e8a5452228913f87fc3f61f90fb87943c21d90d685c42ca137094849c1e20e9072835c1aa0bf033818c07e03b0077fdbf09f80fbe7c43de5ee6f4b7a43cc5e5af1f7893c41d52e9273f3991ca8e53 else 0xb705b7edb76c9b5359a2caf647b04581ebbb5ceadfd66ab31596abf556aa234b7a4551ba8b7449a24510a811401a004f327713b79db4ed675d3ad9d4cea270b3849c0ce026ef3759b84d9a6ab35197c4ba65cd2dd9604afa54f2a6952ca9253f27c93dc9ba49f24e) else (if page<6 then 0xd56eaab553aa8d53ea93547aa2d50ea73517a7cd3de9e34a5a51d27e93746da2bd13e81f409a02d00e7a33cf9e1ceae6ef3759b9cdc66df36d9a3cc7e593289937c95e4932178f0c71e1d30e786fc3761af065831c17e09302380ebcfdd5ae5b729b8ddc4adcf6e1 else 0xe3371978c9c5de28f0fb871c25e11703f7d1b7fda86ac7561aaf))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6839 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6839 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6839 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6839 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6839 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6839 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 3, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6839 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 387) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6839 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6839) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg387 : ∀ k : Fin 1, 6957 ≤ seedRef (387+k.val) ∧ seedRef (387+k.val) < 7007 ∧ seedMask (387+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (387+k.val)-6957) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 387 ≤ i) (hi : i < 388) : 6957 ≤ seedRef (i) ∧ seedRef (i) < 7007 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-6957) := by
  have h := origin3Pg387 ⟨i-387,by omega⟩
  rw [show 387+(i-387)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6957 ≤ i) (hi : i < 7007) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (i-6957) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 6957+(i-6957)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt3 (i-6957) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg388 : ∀ k : Fin 1, 7007 ≤ seedRef (388+k.val) ∧ seedRef (388+k.val) < 7060 ∧ seedMask (388+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (388+k.val)-7007) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 388 ≤ i) (hi : i < 389) : 7007 ≤ seedRef (i) ∧ seedRef (i) < 7060 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (i)-7007) := by
  have h := origin4Pg388 ⟨i-388,by omega⟩
  rw [show 388+(i-388)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 7007 ≤ i) (hi : i < 7060) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4) (i-7007) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 7007+(i-7007)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt4 (i-7007) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg389 : ∀ k : Fin 1, 7110 ≤ seedRef (389+k.val) ∧ seedRef (389+k.val) < 7169 ∧ seedMask (389+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (389+k.val)-7110) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 389 ≤ i) (hi : i < 390) : 7110 ≤ seedRef (i) ∧ seedRef (i) < 7169 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (i)-7110) := by
  have h := origin6Pg389 ⟨i-389,by omega⟩
  rw [show 389+(i-389)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 7110 ≤ i) (hi : i < 7169) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (i-7110) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 7110+(i-7110)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt6 (i-7110) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg390 : ∀ k : Fin 3, 7169 ≤ seedRef (390+k.val) ∧ seedRef (390+k.val) < 7221 ∧ seedMask (390+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (390+k.val)-7169) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 390 ≤ i) (hi : i < 393) : 7169 ≤ seedRef (i) ∧ seedRef (i) < 7221 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (i)-7169) := by
  have h := origin7Pg390 ⟨i-390,by omega⟩
  rw [show 390+(i-390)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 7169 ≤ i) (hi : i < 7221) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh7) (i-7169) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 7169+(i-7169)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt7 (i-7169) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg393 : ∀ k : Fin 7, 7221 ≤ seedRef (393+k.val) ∧ seedRef (393+k.val) < 7271 ∧ seedMask (393+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (393+k.val)-7221) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 393 ≤ i) (hi : i < 400) : 7221 ≤ seedRef (i) ∧ seedRef (i) < 7271 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-7221) := by
  have h := origin8Pg393 ⟨i-393,by omega⟩
  rw [show 393+(i-393)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 7221 ≤ i) (hi : i < 7271) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8) (i-7221) := by
  simpa only [show 7221+(i-7221)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt8 (i-7221) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7271, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State8) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs389 : i < 389
  · by_cases hs387 : i < 387
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs388 : i < 388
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
  · by_cases hs390 : i < 390
    · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin6Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs393 : i < 393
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
theorem osLen : os.length = 47 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 47, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State9]
  by_cases h : i<7271
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7271 < 47 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7271) hj
    change Sat f (wantedMask (i-7271))
    rw [q]
    exact outGood f good _ hj
