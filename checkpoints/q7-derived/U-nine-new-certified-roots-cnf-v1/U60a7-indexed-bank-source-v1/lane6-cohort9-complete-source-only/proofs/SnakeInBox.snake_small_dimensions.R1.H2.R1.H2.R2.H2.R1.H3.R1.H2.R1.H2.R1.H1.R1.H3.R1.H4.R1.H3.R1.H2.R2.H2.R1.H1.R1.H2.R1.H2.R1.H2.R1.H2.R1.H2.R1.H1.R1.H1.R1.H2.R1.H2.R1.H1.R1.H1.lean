import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def ws : List Nat := [0xbc01e007, 0x1780a404e007, 0x1b80a404e007, 0x3380a404e007, 0x2b812408e007, 0x33812408e007, 0x33815c08e007, 0xdeb813c09a030010007c018008, 0x679823009803c8154070008, 0x1bd712401f40c0055010007402800c, 0x6f5c10207d010007402800c, 0x1b0a0a603841ba09d036013409200c, 0xb403a00d, 0x13405a00d, 0xd0904b815c06e01f00c004c00e, 0xbc03e00f, 0x4c80e4032015, 0x12a015, 0x8540bc03e017808003e016, 0x6f5c0ae04f01f008003e016, 0x4d80ec03e01c00dc04c016, 0x1b807c032017, 0x12e017, 0x1b406402e015a0a304e8120068018, 0x1b00b805a82b414609d04c8220068018, 0x1a9a07c83241700ad0518274068018, 0xcc03841b00b804c8250110018, 0xcc03601700a004c8258110018, 0xcf306601b00b805b82d4110018, 0xcc03601700a004c8258128018, 0x1b506e03601780b804e8264128018, 0x6798130018, 0x492018, 0x3e414605702480e4040019, 0x1c80d4052019, 0x1c80dc052019, 0x2080e4052019, 0x3c80e4052019, 0x34800b605a00e4052019, 0x3c80e406e019, 0x4c8164072019, 0x2c8154092019, 0x1af4d4d85201fe0e106f81a0092019, 0x7e036c10007c83d81d00b705a828c132019, 0x13a01d, 0x1f80dc05e01f, 0x347e1f807f83e41a00c005c02dc146080030010405a020, 0x50018008002080f0070020, 0x50018007d02080f8070020, 0x1a80b4052025, 0x3280b4052025, 0x1c80d4052025, 0x1b80bc052027, 0x3380bc052027, 0x1c80dc052027, 0xdb302a010c028, 0xd4d02a0146028, 0x6798150028, 0xc405a029, 0x1a9a08c82a00e406a03400e005a029, 0x1c80dc06a029, 0x2080e406a029, 0x3c80e406a029, 0x2080e406e029, 0x3c80e406e029, 0xbc01e40e806802c015c06e029, 0x4b80c00300104072029, 0x3c8104072029, 0x34800b605a0104072029, 0x25c03c8180072029, 0x28c0d2029, 0x3e81b409a02d, 0x34241ae07f828c13e02e, 0x8741fe0b805b82bc14602e, 0x6a6835c0ff078830414602e, 0x6b81dc0be05782a814c02e, 0x684815c02e, 0x6a6815c02e, 0x3881bc09e02f, 0x34801b605f02e01680b2053025806c034, 0x1a4005b02d006c034, 0x2000f406082f01700b50518280080034, 0xdb302d010c034, 0x68f83680bc05c028c128034, 0x11082f01700b605a8290128034, 0x22105e02e016a0b20520270130034, 0xd1f06d01700ad0518274132034, 0x1b405c02d41640ad0520274132034, 0x1a3e0da02f01700b20520274132034, 0x6d01f20d505a828c132034, 0x347c1b406a83041700b20568290132034, 0x1b406a82e016a0b2056829013a034, 0xd1f08841f80f805e02e0146034, 0x1a9a0da03d01820b805902b4148034, 0x1a40d0986d01e80bc05c02c8148034, 0x4ca034, 0x3e81e40ea035, 0xd20684c16c036, 0x68f816c036, 0x3c81dc0ae037, 0x2f007903981a00b0038, 0x5e00f207603a01a00b0038, 0x17a03d, 0xd4d08b01f80f905c028c08203f, 0x17e03f, 0x1a9c0640300090040, 0x2480e004001820b804e82640c0040, 0x2000e106e03601a00c105e02e00c0040, 0x1b670e003f01e40c105c027c0f0040, 0x1b930e003c41820bc05c02800f0040, 0x10007603041780b8056828c118040, 0x7002000c105a8274132040, 0x1b670e004001e40c105c02b413e040, 0x7002000c105f02e0140040, 0x1b6711087002000c105c02b4146040, 0xdb387842000c105c02b4146040, 0x1fe0f906082dc146040, 0x4081f40e2041, 0x1b0b05182040e2041, 0x1b9307c02040e2041, 0x1b6704081e40e4041, 0x1bd6dc983e0102041, 0x960182041, 0x1b66d4e032010c048, 0xdeb032010c048, 0x4c825812402b80a2049, 0x2c815c0aa049, 0xd646a6c19804c, 0x6b1819804c, 0x2bc07e030017c0ac04e, 0xa804c8258124033015c04e, 0xd646a6c19c04e, 0x6a682900c8034015c0aa050, 0xd7a6b1c1a8054, 0x6c281a8054, 0x3c81640ae055, 0x3e81e40ea055, 0x2ec07e03c01dc0cc056, 0xd7a6b1c1ac056, 0x6c281ac056, 0x5e010007903b01d00d0058, 0x600218100058, 0x35e9ac706b03500f2059, 0x1b2059, 0x1fe0f907883a01c20d805c02800e0060, 0x22d08003841b80d80680248114060, 0x4c824805e82d413a060, 0x1fe0f907403841b00d005f82e0140060, 0xf004001c20de06a8340140060, 0xf003fc1c20dc06c0340140060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0xf004001c20de06e0340140060, 0xd8588b44460f906c0334146060, 0x9601c2061, 0xd85828c0cc064, 0x6cd8146064, 0x366e0f807301e00d4066, 0x1dc0de067, 0x1b0b05181e40e2069, 0x36ce06b, 0x37ac06b, 0x7c02000f1077033415a070, 0x23007903c41dc0ea0740384160070, 0x7c02000f107703b01a0070, 0x542070, 0x4081f40f2071, 0xd8506d01700a304c81f40f2075, 0x1ee077, 0x1bd607c03981c8078, 0x6d9c1f0078, 0xde06e4c1f0078, 0x1b0b07303900fc07c, 0x1fe07f, 0x3724086, 0x146087, 0x11a089, 0x11e089, 0x324132089, 0x14608b, 0x8b41b80bc050027412808c, 0x6b01d80bc05802b414608c, 0x2b413a08d, 0xde05f02e016e0a3050027c12c08e, 0x8741bc0be050027c12c08e, 0x33c13e08f, 0x146093, 0x5a8274132095, 0x37413a095, 0x6d817c0b805b82c814c096, 0x6d81ec0b805b82c814c096, 0xeb03fc1ec0e106c035c1a4096, 0x5b827c132097, 0x6b827c132097, 0x7b835c16e097, 0x492098, 0x6d81fe0b805b828c13e099, 0x12c07801fe0f9078838413e099, 0x36c0f906b82dc146099, 0x708364192099, 0x7083641aa099, 0x7083641ae099, 0x7c83841b2099, 0x679813c09c, 0x13e09d, 0x5e82d415a09d, 0x6082f415a09d, 0x6082f416a09d, 0x37417a09d, 0x70837419a09d, 0x7083741aa09d, 0x7f82fc15e09f, 0x7f82fc16e09f, 0x7f830417e09f, 0x7f83841be09f, 0x12c07001fe0f106082e015e0a0, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x19e612c087438010006082e015a0a3, 0x1660a3, 0x10007f83e41d00d805f02e016e0a3, 0x6d81fe0f905f02e016e0a3, 0xd4d096038010006082f81700a3, 0x1ca0a3, 0x1ce0a3, 0x1d60a3, 0x1e60a3, 0x33180a3, 0x34820a3, 0x35ea0a3, 0x6d81ec0be05c02dc1640a6, 0x7a01f00e907303901900a8, 0x4b20a8, 0x4ba0ac, 0x6082f416a0ad, 0x7883b419a0ad, 0x1620af, 0x7f82fc16e0af, 0x7f83c41de0af, 0x1820b1, 0x3e80fc07a83901a80b4, 0x7f830417e0b7, 0x7f83e41ee0b7, 0x7e02000f907b03d01b00b8, 0x9741da0bd, 0x3fc1be0bf, 0x3fc1de0bf, 0x3fc1ee0bf, 0x7c83841b20c9, 0x7c83c41d20c9, 0x7f83841be0cf, 0x3c41c20d1, 0x7481a80d3, 0x1f80fa03fc1f20e8072037c1b00d4, 0x3e80fc07c03d41c80d4, 0x7c83841b20d5, 0x7f83841be0d7, 0x3fc1ee0df, 0x1b66d8583a81cc0e4, 0x3fc1ee0ef, 0x37ae119, 0x408129, 0x410129, 0x422129, 0x428129, 0x432129, 0x37ae129, 0x40a12f, 0x40a137, 0x420141, 0x37ae141, 0x42a149, 0x37ae149, 0x41214d, 0x40a15f, 0x40a177, 0x430179, 0x37ae179, 0x440199, 0x462199, 0x4521ad, 0x4401af, 0x4521af, 0x4581af, 0x4621af, 0x4381b5, 0x4421b5, 0x4441b5, 0x4501b5, 0x4581b5, 0x4621b5, 0x43a1b7, 0x4401b7, 0x4441b7, 0x4501b7, 0x4581b7, 0x4381c1, 0x4401c1, 0x4461c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4421d3, 0x43a1d7, 0x4381e1, 0x4401e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x4381e9, 0x4401e9, 0x4521e9, 0x4521f1, 0x4421f5, 0x4581f5, 0x4581f9, 0x4601f9, 0x9704b0248, 0xa804b8258, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x37adb67, 0x37adbc1, 0x663413801c, 0x663413c01e, 0x20503f01f00e406a, 0x6a68180040, 0x21803c01c, 0x26010c018, 0x663413c09c, 0x218082021, 0x218042019, 0xd4e68fc190048, 0x3535a3f, 0xd4e68fc180040, 0x66341c20a1, 0xc00540218080028, 0xdb3030010c040, 0xc005a0218080034, 0xc80600218090040, 0x23009804301e40b0035, 0x52009, 0xdb30520146071035015c092019, 0x46013008602c0154070020, 0x96014602c, 0x6a68180021, 0x6c282300e106c8324070020, 0x1b67d4e68fc4b01c00cc03c81e20d806b82e015a09f04c8250072029, 0x1b407c835416c0a304c8104072029, 0x1b67d4de8f82000e806a03001500a303c8180092029, 0x6d9f61610007403041700a303c8154092040, 0x361625d08003fc1980b805181e40b0049, 0x1a9b11803c41da0e407083741980a3044818009202d, 0x1ac80670330190051, 0x6a68168034, 0x6a6816c036, 0xdb367a010c073, 0x1a9c0588180080029, 0x29006802a8140092046, 0x2500a803400e0052024, 0x2500a803400dc052024, 0x2300980430160070037, 0x36160a805180e005a029, 0x36160a303c816009e049, 0x460130058010006402c014, 0x4a015006801c00c0052026, 0x4a015006801800a404c024, 0x46013005501c0080032016, 0x6f5c0fa068032811006a02d, 0x6c2c14606802c015c09a049, 0x6b1c2300f90708364146049, 0x7f83e41e20b805b82bc14602e, 0x1b67d4d04001fe0c105181e4072029, 0x45a10007f83841b00d004e0248114060, 0x3f01c007f83e41d00d506082e0140040, 0xff07083601a00c105c026412408a0440180080018, 0x32812408a006, 0x1680a404a006, 0x2a807402a006, 0x6f5c08c02600b0038010007, 0xdeb0500180086040010407002d, 0x1a9acf3092038010007f82e00c0040, 0x1b0a0f004602000e106e034014009803000e003e019, 0x4041e20e1, 0x1b66cf404a015006a03400e005a029, 0xfe07e03c41c20a3, 0x36cc25807f83c41c20b80518104072029, 0x36cc25807f83c41c20b805b828c072029]
def ts : List Step := [⟨0x1b6612c03f01e20e105c028c072029,38,0x6280ff02a0016802b005d026804e808f80ea025a04a809f0184029e008001e002300c406280a68189030c02bc06c00dc01c8062004d0140028405500a201460206038007080e2⟩, ⟨0xde06c284b017808c03fc1e20e106082e014609f03e80e006e029,26,0x2080a7011602ac06480c502e0023c0be0134023e04b409500df01aa033007e0186016602e805700af013401180a20146⟩, ⟨0x3614178070836413207903a01a006e029,4,0x1160104064808f⟩, ⟨0x6c283c017807f83c41c20a004e82640f2074034018006e029,11,0x104043808b010c04040690097012c063407e0186⟩, ⟨0x36cc10005c028c13a09903e81e40ea040,14,0x37812b00a4048003000a7015e05340a201460206038007080e2⟩, ⟨0x1a9a12c078425210007f83c41700a305001e40c004001c00dc05201f,37,0x8100c601380090014014a00540a9013f001c0080075000f005a00d006b818401b60128097011b026a04c409980af015a00e80af814002840550084810c021a044c083014d⟩, ⟨0xdb307802f00ff07883841700a304e82640fa079030010006e029,10,0xc7018f030c0558072010301c003840710046⟩, ⟨0x6d984b012908c03fc1e20e105c028c0fa07902000e006e029,30,0x690086030a002000f8191032003f00c30156013405700a580e4019606300a68115021405240858140028405500a201460206038007080e2⟩, ⟨0x361411807f83c41c20b8051827413006002000e006e01f,22,0x690086012205d8096808f002a05480c20170003e030c07e0186015e02cc05d0140028405500a20146⟩, ⟨0x6d984b01760a404d825c0ff07c83c41c20d806a82e014609d03c01a808003801b80a403e019,47,0x574044809e014a01ec00a013f01f40038007802d006803a80be80d70094033809e012d023801ac04880d201f8061805780b3017405580720145028e0398056809a0074057c0a10154029a05100a3010301c003840710015⟩, ⟨0xfc07c83c41c20dc06c03501820b805182740c0040,18,0x7a00f801e201c4067813c027604b4035809101f8061807000b3017405580720188⟩, ⟨0x6f5b6142580a603f01e20e106c03501700a304e81f40f0040,33,0xfa01fc01f004b800b027a04d009d0047001a04b8096812a010001b406880d0032a03f00c300ae015e055807201880134057c0a68144028c02a407000e1⟩, ⟨0x1b6612c04a42300fc07883841700a3035010006e029,51,0x61009680200122065006901960194064c05481920196052c0c600fc030c02cc05d00e4013405000a10154031604300868114029804180b580af0282050c07280ad031004480838110021205240858115021405340a201460206038007080e2⟩, ⟨0xdb3096025211807e03c41c20b805181a8080029,49,0x650110023c04300970128040805400e70268049009681290156037c03a00f202d4065c0a680fc030c036406e00ae02ac039004d00460288051808180e001c203880c5814c020c05ac05781410286039405681880292042c08a810a⟩, ⟨0x8c03e41c20d90430154070020,3,0x578065008f⟩, ⟨0xd8508b429011807f83e41e20e105c028c0e00680300154070020,24,0x10805a004580fa01f604040688090012e02440be019901f8061805780b301740558072014701cc05100a30134⟩, ⟨0xdb303f01e20e105c02a014606a,47,0x348048817c020002180cd006700f201d4018018300f405440cc010e02200530084010b0212041801d818701f8061805980ba015c02b40c4009a02be05ac0a0814301ca01180a201460206038007080e2031600dc05780e9⟩, ⟨0x6d981f80f107082e01500a3,64,0x1d00584051809700ee040801780e700cc05800ac012700b8035c08d811d023404d80988129009601240bd00ee01de03b4026816a00020008018818002e805b80878105021602840cd818b02a8051001d0046028c00dc08180fc030c038006c80da01b8038407100e3015c02bc0ab00e4031002680af80e9⟩, ⟨0xfc07883841700a80518104070029,57,0x8f00c8025c03c0102005e039c033012700b8046c08d0131013a012c024817a01dc03bc0aa004d02d4051004e0003000200080a30032006206000b8817402dc03f00c300d901b40370070815601c8062004d00a00216043c08b01480338011801d015f02a202bc03d00e9⟩, ⟨0x36142580f005201fe0f907883841700ad05181a0068018,28,0x10802180b4008b0032034806880fb0202032c04b8096018a03f00c3015601c8051c073009a0194053c0578140028405500a20146⟩, ⟨0x36142580a403fc1f20f107082e015a0a303400d8068018,15,0x54006200560248047c0988132033c05a80aa0144028c03900a780af⟩, ⟨0x1a3e0f083fc1700b7056828c132034,8,0x2a0031002b0124023e04c409900e4⟩, ⟨0xd4d09601fe0f907883841700ad051826406c034,19,0x49008f00de00ac03d80658097018a06800a0014202d4055007e018602ac039004d00ca⟩, ⟨0xdebea6c4b01e007f83e41e20e10518264052020,22,0x3800d00fe020c06880fb02a0052c04b8096018a03f00c3015601c8051c073009a02b800e80af80ca⟩, ⟨0xdebec2f58e2580fc07c036c1b408003fc1f20f106802e014609d0300104072029,36,0x104004c05100a5002c01d804500ee01ee01a005f002e018c03780798044029c015c02b002c01b0036406e00e601ca057c0a8805f007a00800a78024015e03a8021007a⟩, ⟨0x7e03c41c20b8054028c082029,76,0x8054c0c100b2002c02280000001003400740b1018100220024042804802c6018803080c4001805400a501a30278046009701240272046c08f8134026a04c40998132034405100d080ac033e0328075014f004002a80210024007a00fc021819d00f4054407e018601c002bc07080e301ca05580720145028e039805681880134057c0748111029006700ae0046⟩, ⟨0x1b6712c03fc1f20f107082e015a0a304e0264080036,18,0x3100c402aa04a0039817c018a032807e0186016602e80a2814701cc02680a800e4⟩, ⟨0x36ce0fc07c03c41c20b805b02b414609f030010006c034,23,0x3fc09d0051012804a8075807300e00554028006201f8061807000e301ca05580720145028e039806b0188⟩, ⟨0x36cfa9b12c03f01e20e105c02b414609c04c810006c034,34,0xb9015a010601c8063808f017204ac0be00b7024c04a009280d4018003100d300aa034a03f00c300af016602e80ab014701cc02680a3014401ac05400720188⟩, ⟨0x26412c087433014807f83781b00c005c028013e09904b02180d006702a8100030007,10,0xb6800500fa034c0ad00b8016402c400d8020⟩, ⟨0xd4d83f01e20e105c02a014609c04c80d0052018,60,0xc02280c100c1002c06a00000048010a050802c815502b20460091011c00e604d4098817c013603140650032030002a80b78040006c069c075013e004003f00c300af016602e80ab0145028e039804d010b022205200ce015c008c06900b881460288057c074805f01ac05400720188⟩, ⟨0x6a6c1f80f107082e01500a304e0264068029,36,0x25a01b00be008d019400280550028002000940a901a901f8061805780b30174038c04d01480338069005600e1015a06200700171028c05100a8000c029403900af80e9⟩, ⟨0x1b6708003fc1f20c105c02b414609c04c010006c034,12,0x1d60154095005000e001d006c00dc01c603940a800e4⟩, ⟨0x35360fc07883841700a80518270068029,42,0xad017901f205f009400e701a803cc0310155035602a80750025004604f80a780c30354054007e0186015e02cc05d00d901b803900a2814701cc062004d0105029006700d20171028c05100af80e9⟩, ⟨0xd6384601f20e106c8300146040,4,0x2b405e407c80af⟩, ⟨0x1a9bd1f05202300ff07c83d81e20e106c02e016a0ad05182741300680300124072034,32,0x2e600a400b0011010a02fc07e805300b604c0097811f026204c804b808a0054008407e018601b00370073015601c805100a9014f015e0248061805f⟩, ⟨0x6a6c29011807f83e41e20e106002e015a0a304e82600d006002000e406c034,19,0x37404980fa00d206b80d680f300c405540ac80fc030c02bc0ab00e4028a051c0730144⟩, ⟨0x36cfa9b12c03fc1e20e105c028c13a09802000e4068029,46,0x7d8098010602f0003800d00a801fc09500ec00da014003700ce00e601d00d780b6015403a80128152004604f80a780c301f8061806c00e5015c0558072014701cc0268082811102900570023003a02be053801600af⟩, ⟨0x1bd7d4d89601fe0f907883841820b805b028c13a09901c80d0052019,10,0x2a0132019e02ec0d1002602a402bc06c00e5⟩, ⟨0xdebea6c4b00ff07c83c41c20c105c028c13a09902000e4068029,27,0x59c068801700dc024408f80ce025c04b409500ea016402c0035013e02fc00800d8807401f8061807000b3017402680af80ca⟩, ⟨0x353625807c83c41c20c005c02c014609d04c8100068018,34,0xb380b502b4026408c80b2003c048c09001220242006005b005801d4024809f002001c0036006e009a02be05180a2005f019405540a2814701cc02ec0ac80af⟩, ⟨0x6f5f53625807f83e41e20e105c028c13a09902000e4068029,27,0x56801080fa011400ac063013c024804d009880f3034401880a90023036605540ac81b2030c02bc0b60145028e039804d0144⟩, ⟨0x1b67d4d87a02000f806a03201800a80518180080029,11,0x590074015a01c002bc07080aa02aa05140a380e6⟩, ⟨0x6d9f53610007e03e01c20c005c02a014609d04c8100068029,38,0xe00c7016406d406900b4026e045c0a0012200b801880a10057019a02ec0aa8159015e036006e015601c805140a380e60080009405b00ea008a02a804d0171028c05100af80e9⟩, ⟨0x1a9b07e03c41c20b8054028c068029,52,0x2e0598063808e0128025c0610102009e039c079005000ae049008f80ec025204a8037006a019c01cc0db00b6004003a80128040008a02a80da01b0035803f00c300d801b2037007300e502ac03900c4009a029006700d20171028c05100af80e9⟩, ⟨0x1b67d4d89601fe0f907883841820b8051810006c018,33,0x15302ce02c8076012e012a01880bf006e00d40338039807401f8061807000b3017405580720145028e039804d015f019402d80d280ea027c00800a780af⟩, ⟨0x6a6c3c00ff07883841b00a304e81a00c0049,18,0x3f0178010a01fc04500d201a2040404a809701f806180ab00e4028e03980a30144⟩, ⟨0x1bd7d4de8484b00ff07c83c41c20d805c02dc14609d02480d4052027,20,0x2fe05dc04d80350002013007700de024804c40dc809a02be011805601460288038405680e0⟩, ⟨0xd4d83f01e20e105c02a0146029,43,0x37404980fa00d206e8031014202aa06e00d280ea027c03280ba814f004002a8019803c004400f80db8171028c051007e0186015e05580720145028e03980c4009a021605200ce00460074057c07481a4⟩, ⟨0x6a682500ff07c83c41c20b8054028c080029,36,0xae05f008f80ea025a04a8065013e0308053c010002302e805a40010031030005bc0b5007401f8061805780b30174036006e009a008c00e80af80e9029a05000a10154⟩, ⟨0x3f01e20e105c02a0146029,27,0x4a406b8049009a05a80008002030005d00b7017b015406f00a681bb034800e8023018602ac03900c4015f01d2042c0a4019c⟩, ⟨0x684c4601f00f406d02300f807a03c41dc0e106c82e01600a805181e40e0058,20,0x2b6017806380f501d004fc05200a3014a03f00c300e0015e036006e00e101c4038c07280e9⟩, ⟨0xfc07c03c41c20b805b82a0146040,57,0x8c014c027c0df0088010a03fc0470094012e03080820102015002f40738134024804e409c013a023e04b80968129025804a803880f201f8061806c80dc01cc0558072009a01d2041408b0148028000e40560146028800e007080ad031003800780157037a02bc055019c⟩, ⟨0x23009804301e40b0037,3,0x9c0b8014f⟩, ⟨0x36cfac7d1f87a02000f807083641820b8054028c080037,18,0xb2808502a603a006400c70380023c07000af01c205140a380e6020a05200a300aa⟩]
def os : List (Nat × Nat) := [(395,0x1b6612c03f01e20e105c028c072029), (396,0xde06c284b017808c03fc1e20e106082e014609f03e80e006e029), (397,0x3614178070836413207903a01a006e029), (398,0x6c283c017807f83c41c20a004e82640f2074034018006e029), (399,0x36cc10005c028c13a09903e81e40ea040), (400,0x1a9a12c078425210007f83c41700a305001e40c004001c00dc05201f), (401,0xdb307802f00ff07883841700a304e82640fa079030010006e029), (402,0x6d984b012908c03fc1e20e105c028c0fa07902000e006e029), (403,0x361411807f83c41c20b8051827413006002000e006e01f), (404,0x6d984b01760a404d825c0ff07c83c41c20d806a82e014609d03c01a808003801b80a403e019), (405,0xfc07c83c41c20dc06c03501820b805182740c0040), (406,0x6f5b6142580a603f01e20e106c03501700a304e81f40f0040), (407,0x1b6612c04a42300fc07883841700a3035010006e029), (408,0xdb3096025211807e03c41c20b805181a8080029), (409,0x8c03e41c20d90430154070020), (410,0xd8508b429011807f83e41e20e105c028c0e00680300154070020), (411,0xdb303f01e20e105c02a014606a), (412,0x6d981f80f107082e01500a3), (413,0xfc07883841700a80518104070029), (414,0x36142580f005201fe0f907883841700ad05181a0068018), (415,0x36142580a403fc1f20f107082e015a0a303400d8068018), (416,0x1a3e0f083fc1700b7056828c132034), (417,0xd4d09601fe0f907883841700ad051826406c034), (418,0xdebea6c4b01e007f83e41e20e10518264052020), (419,0xdebec2f58e2580fc07c036c1b408003fc1f20f106802e014609d0300104072029), (420,0x7e03c41c20b8054028c082029), (421,0x1b6712c03fc1f20f107082e015a0a304e0264080036), (422,0x36ce0fc07c03c41c20b805b02b414609f030010006c034), (423,0x36cfa9b12c03f01e20e105c02b414609c04c810006c034), (424,0x26412c087433014807f83781b00c005c028013e09904b02180d006702a8100030007), (425,0xd4d83f01e20e105c02a014609c04c80d0052018), (426,0x6a6c1f80f107082e01500a304e0264068029), (427,0x1b6708003fc1f20c105c02b414609c04c010006c034), (428,0x35360fc07883841700a80518270068029), (429,0xd6384601f20e106c8300146040), (430,0x1a9bd1f05202300ff07c83d81e20e106c02e016a0ad05182741300680300124072034), (431,0x6a6c29011807f83e41e20e106002e015a0a304e82600d006002000e406c034), (432,0x36cfa9b12c03fc1e20e105c028c13a09802000e4068029), (433,0x1bd7d4d89601fe0f907883841820b805b028c13a09901c80d0052019), (434,0xdebea6c4b00ff07c83c41c20c105c028c13a09902000e4068029), (435,0x353625807c83c41c20c005c02c014609d04c8100068018), (436,0x6f5f53625807f83e41e20e105c028c13a09902000e4068029), (437,0x1b67d4d87a02000f806a03201800a80518180080029), (438,0x6d9f53610007e03e01c20c005c02a014609d04c8100068029), (439,0x1a9b07e03c41c20b8054028c068029), (440,0x1b67d4d89601fe0f907883841820b8051810006c018), (441,0x6a6c3c00ff07883841b00a304e81a00c0049), (442,0x1bd7d4de8484b00ff07c83c41c20d805c02dc14609d02480d4052027), (443,0xd4d83f01e20e105c02a0146029), (444,0x6a682500ff07c83c41c20b8054028c080029), (445,0x3f01e20e105c02a0146029), (446,0x684c4601f00f406d02300f807a03c41dc0e106c82e01600a805181e40e0058), (447,0xfc07c03c41c20b805b82a0146040), (448,0x23009804301e40b0037), (449,0x36cfac7d1f87a02000f807083641820b8054028c080037)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 395 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x1b906dc1b6c6d91ae86b11aa469e1a10649191c646186c617185856a159c550148850512e8490121846c116443710d043210b0428102c3e90f743d50f503d00f243c10d983630d8834c0cc031d0c503130c482f109f0261090023108a01f807d818304040e003700db033c0ce03340bb else (if page<2 then 0x309cb7d2de4b692da0b052be0ae32b80ad82b58a9b2a64a982a44a7b29c4a6e2984a5f2944a4a28f4a3728c4a20260097f2568949251c92d2440909241890323e88f723d48f323c88f123a88d623448c822cc8ac22a88762194864218085d216c85a1fb87571bfc6fc1be46f81ba06e5 else 0x49f1264498d24848ed20c47e11da47551b746951a1466117c45d117343c107b40b501d40590154030ff13fb0fb83ed8fa53de0f5e3c20f073b84eca3ac0e943a04e6537f8dfd37ecdf937e0df63780dd73720da935dcd753578d5b352cd493518d4434dcd3534cccc63274c99317cc29)) else (if page<5 then (if page<4 then 0x55f557c55dd570559954154e54d153414cf53154aa5239487518d4565131444510943350994224f7d3db4ed537d4df137a4de53774dd93754dc536f4db936d4da53654d853604ca53274c7d31c4c693074c153024bfd2fd4bf12f44ba52e44b892e04b752bb4abd2ab4a9d29249fd27e else 0x5f557cf5f217c75eed7b85ed57a35e857a05e7d79e5e7579b5e697845de57535d497515d4174f5d3973f5cf973d5cf173b5ce97395ce17375cd97355cb972d5cb172a5c9970c5c216f45bcd6e75aed6905a2168659d5672595964258d163358c963158bd62e58855f756e55a25635582) else (if page<6 then 0x7a09e587811dd476a5d717405cf67311cc17251c8e7231c897189c5f7169c547135c3c70b1c2970a1b3c6c49b106c01aef685da16665197d655194164c191564098e0636d8d66355890622987d61e987661a9865618584f613583f60dd8365fed7fa5fbd7ee5fb57ec5fa57e85f9d7e6 else 0x1ff07fb9feb7fa1fdd7ce9f007b71eb57a2de84))) else 0; (w >>> (14*(i%64))) &&& 16383
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6140 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6140 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6140 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6140 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6140 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 10, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6140 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 330) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6140 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6140) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg330 : ∀ k : Fin 24, 6176 ≤ seedRef (330+k.val) ∧ seedRef (330+k.val) < 6576 ∧ seedMask (330+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (330+k.val)-6176) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 330 ≤ i) (hi : i < 354) : 6176 ≤ seedRef (i) ∧ seedRef (i) < 6576 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6176) := by
  have h := origin2Pg330 ⟨i-330,by omega⟩
  rw [show 330+(i-330)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6176 ≤ i) (hi : i < 6576) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-6176) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 6176+(i-6176)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-6176) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg354 : ∀ k : Fin 2, 6658 ≤ seedRef (354+k.val) ∧ seedRef (354+k.val) < 6733 ∧ seedMask (354+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (354+k.val)-6658) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 354 ≤ i) (hi : i < 356) : 6658 ≤ seedRef (i) ∧ seedRef (i) < 6733 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-6658) := by
  have h := origin4Pg354 ⟨i-354,by omega⟩
  rw [show 354+(i-354)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6658 ≤ i) (hi : i < 6733) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh4) (i-6658) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 6658+(i-6658)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt4 (i-6658) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg356 : ∀ k : Fin 5, 6893 ≤ seedRef (356+k.val) ∧ seedRef (356+k.val) < 6993 ∧ seedMask (356+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (356+k.val)-6893) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 356 ≤ i) (hi : i < 361) : 6893 ≤ seedRef (i) ∧ seedRef (i) < 6993 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-6893) := by
  have h := origin8Pg356 ⟨i-356,by omega⟩
  rw [show 356+(i-356)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6893 ≤ i) (hi : i < 6993) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8) (i-6893) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 6893+(i-6893)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt8 (i-6893) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg361 : ∀ k : Fin 18, 7188 ≤ seedRef (361+k.val) ∧ seedRef (361+k.val) < 7588 ∧ seedMask (361+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (361+k.val)-7188) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 361 ≤ i) (hi : i < 379) : 7188 ≤ seedRef (i) ∧ seedRef (i) < 7588 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (i)-7188) := by
  have h := origin12Pg361 ⟨i-361,by omega⟩
  rw [show 361+(i-361)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 7188 ≤ i) (hi : i < 7588) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12) (i-7188) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  simpa only [show 7188+(i-7188)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt12 (i-7188) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg379 : ∀ k : Fin 10, 7588 ≤ seedRef (379+k.val) ∧ seedRef (379+k.val) < 7988 ∧ seedMask (379+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh13) (seedRef (379+k.val)-7588) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 379 ≤ i) (hi : i < 389) : 7588 ≤ seedRef (i) ∧ seedRef (i) < 7988 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh13) (seedRef (i)-7588) := by
  have h := origin13Pg379 ⟨i-379,by omega⟩
  rw [show 379+(i-379)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 7588 ≤ i) (hi : i < 7988) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh13) (i-7588) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  simpa only [show 7588+(i-7588)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt13 (i-7588) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg389 : ∀ k : Fin 1, 7988 ≤ seedRef (389+k.val) ∧ seedRef (389+k.val) < 8077 ∧ seedMask (389+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh14) (seedRef (389+k.val)-7988) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 389 ≤ i) (hi : i < 390) : 7988 ≤ seedRef (i) ∧ seedRef (i) < 8077 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh14) (seedRef (i)-7988) := by
  have h := origin14Pg389 ⟨i-389,by omega⟩
  rw [show 389+(i-389)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 7988 ≤ i) (hi : i < 8077) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh14) (i-7988) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  simpa only [show 7988+(i-7988)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt14 (i-7988) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Pg390 : ∀ k : Fin 5, 8128 ≤ seedRef (390+k.val) ∧ seedRef (390+k.val) < 8177 ∧ seedMask (390+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh16) (seedRef (390+k.val)-8128) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Eq (i : Nat) (hl : 390 ≤ i) (hi : i < 395) : 8128 ≤ seedRef (i) ∧ seedRef (i) < 8177 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh16) (seedRef (i)-8128) := by
  have h := origin16Pg390 ⟨i-390,by omega⟩
  rw [show 390+(i-390)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Lift (i : Nat) (hl : 8128 ≤ i) (hi : i < 8177) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh16) (i-8128) := by
  simpa only [show 8128+(i-8128)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt16 (i-8128) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<8177, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State16) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs361 : i < 361
  · by_cases hs354 : i < 354
    · by_cases hs330 : i < 330
      · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin0Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs356 : i < 356
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs389 : i < 389
    · by_cases hs379 : i < 379
      · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin12Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin13Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin13Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs390 : i < 390
      · obtain ⟨lo,hi,eq⟩ := origin14Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin14Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin16Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin16Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 55 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh17) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 55, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh17]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<55) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<55) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State17]
  by_cases h : i<8177
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-8177 < 55 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-8177) hj
    change Sat f (wantedMask (i-8177))
    rw [q]
    exact outGood f good _ hj
