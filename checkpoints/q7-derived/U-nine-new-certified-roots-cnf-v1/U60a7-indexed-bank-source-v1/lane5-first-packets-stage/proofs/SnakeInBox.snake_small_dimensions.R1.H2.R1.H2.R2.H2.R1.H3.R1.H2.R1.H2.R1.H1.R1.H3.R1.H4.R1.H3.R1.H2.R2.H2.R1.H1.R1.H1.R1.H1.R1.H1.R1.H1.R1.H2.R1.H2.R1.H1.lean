import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x66e800c004, 0x6e02200c805c014004, 0x84408802400a0030010005, 0x1a806402a005, 0x5002300c004c010406e02d0138074032005, 0xdeb82a00ca03501680a4032005, 0x33d198d09402a014404101b80b404c005, 0x690337412805b02a014408601c00d405a007, 0xdeb81a00b004d02480bc05a0220100048014008, 0x36cd9e80a403a810c06a03401840ae04901d0048014008, 0x8540a00300100038018008, 0x8640a00300100038018008, 0x6f5c0a00300100038018008, 0x37ae0e003081700b0050018007c018008, 0x6f5c0c204f0178080018008, 0x1bd712c09200a004d014808001c008, 0x8c02600b005700f8064028008, 0x8c02600b00380100064028008, 0x66e84ba21509402a00d005001c00a4040008, 0x6f5f4299e7cdd0a804c825812402b80c205f02600b4040008, 0x9402a00ce04101a80b4052008, 0x348012807c82e413206701a80c0052008, 0x1bd7cdd097410c0800280104070008, 0x1b660a4030c0d00580268124074008, 0xc30248048014009, 0x1bd7cdd030c0c2009, 0xcdd026010c009, 0x33d19ba054028810c009, 0x361400b, 0x9601b007803001680a804800c, 0xa6033010207d030813408800c, 0x5680b405600d, 0x13405a00d, 0xcdd03601aa0c3056826405a00d, 0x4b815c06e01f00bc04c00e, 0x4b815c06e01f00bc05400e, 0x13c05e00f, 0x11e00f, 0x3614013, 0xcdd046013008601c008002c014, 0x2a80d4032015, 0x12a015, 0x40a07601f00dc04c016, 0x2b80dc032017, 0x3535a40d1f83e41ae0d206483181880ba05080e8032017, 0xcdd026010c018, 0x492018, 0x6f5c10207d02a80b403a019, 0x19ba12402a010c06802c00d4052019, 0xcdd046013008602c00dc052019, 0x37afa40d09e6e81f20c005c82a413008602080d405a019, 0x1b0acdd04a01680a8043019c05a019, 0x1bd7cdd026010c05802800e0060019, 0x124070023010006183041700a902c0100074019, 0x19ba12e04601c00980430160080019, 0x308164092019, 0x3081640ae019, 0x3c81840b2019, 0x5c8264112019, 0x5c826412a019, 0x6c82e4132019, 0x1a9acdd00e803c01c, 0xcdd021803c01c, 0xcdd663413801c, 0x37ae06102a80d405a01d, 0x30817409a01d, 0x5801c0080030817809a01d, 0xd8505801f20d904c818409e01d, 0x3535a3f05d027807401e, 0x17c07e01f, 0x30817c09e01f, 0x30817c0ae01f, 0x6a6b3ce14007c82e81720ae04c80e805a020, 0xb0038010006102f01540a0020, 0xb003800c205e02e01600a0020, 0xb003800fe06102e01600a0020, 0x1a9a0a002e81720a904c8218100020, 0x1a9acdd0184074021, 0x186023, 0x4a015003801800a404c024, 0x1a80b4052025, 0x1b80bc052027, 0x5480e4052027, 0x14e027, 0x2000e806082d415a0a90500220080028, 0xc304c01e40a2028, 0x19e8054028810c028, 0x6a01d00b80548298110028, 0x4b2028, 0xdebe6e813008602c00d4060029, 0x35359ba0a0030010003a01c00dc06a029, 0x36cc0c30348124074029, 0x1b66cf403a810c07903501a4074029, 0x67a01f00f006181a4074029, 0x7482e4152029, 0x4a805c02b, 0x4ba02c, 0x2080f406a02d, 0x50018007d030810407002d, 0xd2005001860b905482640c202d, 0x7682b411a02d, 0xd0a679c15c02e, 0xa804c8258124033819802e, 0x6202f, 0x7782bc14e02f, 0xdebe6e813008602c0140070030, 0xcf4030c150031, 0x69034262480e004001c00c105c0280080034, 0x30c168034, 0xd20684c168034, 0x4ca034, 0x66e82300980430160070035, 0xd20684c16c036, 0xd4d690016c036, 0x50018007f0308104070037, 0x4a01860a803801a0074038, 0x66e823009804301840aa038, 0x66e823009804301840ae038, 0x9640d2039, 0x172039, 0x6a682000f907403541920bc05a828008003a, 0xd4d07002000bc05c028008003a, 0x6a684901c008003f41c00c105c028008003a, 0xd4d030008003a, 0xdeb830c172098030814009203a, 0xd8507381dc0de065031809c03a, 0xd85033809c03a, 0x6181c00c003a, 0xdb367a01d408603501980c803a, 0x1fc0fc07903a817407e03e01c80d403a, 0xdb3830c0e003a, 0xd4d66ec17403a, 0xd4d690417403a, 0x38418603a, 0x2040fe03f, 0xd4d030010c040, 0x4b82480700304172040, 0x1b9307c02040c2041, 0x6f5b7260e60720380102041, 0x37ad9ba05c826010c041, 0x2a8134092045, 0x1a40ca045, 0x6a68190048, 0x1840a2049, 0x3c81840b2049, 0xa804c825812402b809c04c, 0x6f581f20e806182b40e004c, 0x78836019a0c906182b411004c, 0x3c419a0c906182b415204c, 0x3980ec068030c15a04c, 0x358c1cc078830c15a04c, 0xa804c8258124033815c04c, 0x6b1819804c, 0x1840a204d, 0x3081740aa04d, 0x7c02000f1074033416004d, 0x7b839c0f0073034019e0ca06302b811c04e, 0x7381ae0d0067830c13e04e, 0x7381bc0d0067830c13e04e, 0xa804c8258124033015c04e, 0x6b1819c04e, 0x1840a204f, 0xfc078038018607003081780b0050, 0x5201f20d906182640d0050, 0x4081840b2051, 0x1a2051, 0x1b0a06c83240ac054, 0x6c281a8054, 0x3c81840b2055, 0x6c281ac056, 0x3c81840b2057, 0x66e839c0f106181840be057, 0x510218100058, 0x1b2059, 0x2040fa05d, 0x1ba05d, 0x1e20c304c81fc0c205f, 0x8741f00d806181fc0c205f, 0x2040fe05f, 0x1be05f, 0xff06182bc0e0061, 0x4081fc0f2061, 0x1f00f006182040fa061, 0x1d20c906182a4102061, 0x1bd6dc983e0102061, 0xff06182e015e061, 0x1b40d2065, 0xf107603601920c60580220102069, 0x1d2069, 0x18606b, 0x1de06f, 0x6d941f00f207801e00e4070, 0x3fc1e00e607201f00e4070, 0x3781b6507903c00e4070, 0x1bd607903c010c070, 0x4ba22308003c41d00d00500238110070, 0x8003c41dc0e8064830c132070, 0xf803fc1e20ec0740340160070, 0x10007f83c41d00d806b8324186070, 0x7c02000ff07883a019e070, 0x1bd6dc987c01f20f107603a01a0070, 0x7c02000f107603a01a0070, 0x7c02000f107703b01d0070, 0x36ca0fe07e03c81e0070, 0x542070, 0x6d98186073, 0x2040fe077, 0x1b9308083c4182078, 0x1b9307f03f01f0078, 0xde06e4c1f0078, 0xdeb6e4c0fc07c, 0xdeb6e4c1fc07e, 0x6f041fc07e, 0x1fe07f, 0x202081, 0x11083d01b80d806a8288114086, 0xdc967a01d4086, 0x186087, 0x88c1a00b00500238118088, 0x8c41a00b00500238118088, 0x7201f20d00648318188088, 0x2a4132089, 0x324132089, 0x324152089, 0x1a2089, 0x18608b, 0x8841b80bc050027412808c, 0xd603b01820b505682a815208c, 0x2b413a08d, 0x1a208d, 0x1de07783801be08f, 0x3a80fd06c0354186094, 0x19405a0270130095, 0x492098, 0xcdd6634142099, 0x6082e4152099, 0x7c82e4152099, 0x7c82e416a099, 0x7c82e416e099, 0x7c8304172099, 0x7c8364172099, 0x25c1240380172099, 0x3900f106c0324186099, 0x3900f10740324186099, 0x7c8364192099, 0x7c83641aa099, 0x7c83641ae099, 0xcdd663413c09c, 0x6082f415a09d, 0x7e83741aa09d, 0x30c1820a1, 0x1860a3, 0x5b82bc1520a7, 0xd200a802500e906182e416c0a8, 0x4b20a8, 0x7c82e416a0a9, 0x7c83041720a9, 0x25c07c83801720a9, 0x7c83a41720a9, 0x1c807883241860a9, 0x7201d00cd06483181880a9, 0x7883a41920a9, 0x6a815c0ab, 0x4ba0ac, 0x3c41620ad, 0x7e830417a0ad, 0x7e83b419a0ad, 0x7e83c41da0ad, 0x3dc0fe077839819c0ae, 0x1620af, 0x1820b1, 0x4ca0b4, 0x7c83041720b5, 0x7e02000f907b03a01b00b5, 0x7c83041720b7, 0x7c83dc1720b7, 0x7f830417e0b7, 0x7f83e41ee0b7, 0x4420fe07e03c81d40ba, 0x1860bb, 0x8c02000fd07a03b01b80bc, 0x3f41ba0bd, 0x8742000ff07b03b81bc0be, 0x18a0c3, 0x18e0c3, 0x3900f907883601920c3, 0x1960c3, 0x7581fe0f906c035c19e0c3, 0x1a60c3, 0x44210107f03601aa0c3, 0x8741fc0f806f03601ae0c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1e60c3, 0x33180c3, 0x33cc0c3, 0x36160c3, 0x36c80c3, 0x3900e806c032418c0c4, 0x34419e0c9, 0x3c41a20c9, 0x7c83641aa0c9, 0x7c83641ae0c9, 0x7c83a41b20c9, 0x7c83c41d20c9, 0x3d80fc07803b41c80cc, 0x34419e0cd, 0x3c41a20cf, 0x7c83641ae0d5, 0x7c83d41b20d5, 0x7e83e41ea0d5, 0x7f83e41ee0d7, 0x7e02000f907b03d01d00d8, 0x1bd6dc984041f20f1, 0xdeb6e4c1fc0fc, 0x1fe0fd, 0x420119, 0x37ae119, 0x41a129, 0x422129, 0x428129, 0x37ae129, 0x42212b, 0x42212d, 0x37ae12f, 0x418141, 0x420141, 0x428141, 0x37ae141, 0x41a149, 0x37ae149, 0x43014d, 0x408161, 0x418161, 0x42a161, 0x430161, 0x37ae161, 0x442195, 0x4521a9, 0x4421ab, 0x4421ad, 0x4381c1, 0x4401c1, 0x4501c1, 0x4621c1, 0x4381c9, 0x4401c9, 0x4441c9, 0x4521c9, 0x4601c9, 0x4421cd, 0x4521cf, 0x4421d5, 0x43a1d7, 0x43a1df, 0x4421ed, 0x4521ef, 0x4461f1, 0x4521f1, 0x4501f9, 0xa804b8258, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3615ac7, 0x37adbc1, 0x140078030c1800b605a018407402d, 0x7581fe0d806b830c13e099, 0x3ac10107f83601ae0c3, 0x7241f00d806b83541920c303c01c0074019, 0xc305c01c00b203a, 0x7382920ff078838018607d03081600a00490178080018008, 0x1bd7cdd01840be04f01780b4040008, 0x3980fd06e030c15a04c, 0x7002000fd06182e015a040, 0xd806182e00e003a, 0xc305c01c008203a, 0x382160078830c15a06102c015c0aa03a, 0x1e20c906182e00e003a, 0x3800f106182e00e003a, 0xdeb09701fe0f106182e00e003a, 0x1e20c305c02b00e003a, 0x37ae0f106182e00e003a]
def ts : List Step := [⟨0x7883a019c0c305c02bc11007f03800e805c028,53,0x14d005405f001580a7015203d407b00e9005c0198038810f01f8014c02a005700ac0160066017a01f4054c05c018100fe03600b5816d0108045c0928086019c026c0b38158021c021c0bd816e012c06000af815702fc05bc09480d6015805d406c80fb⟩, ⟨0x6c2846010007e83e41d80d905e01840ba04d,5,0x136014e046004d00af⟩, ⟨0x7f03c41d00ce06182e00e003a,59,0x1a00c1005701c0043006400ca0248054c0b2816702b0015802d80170294053802581830212021c0bd810b027602e00ac817a01ac02b00268083011e034c0c080d8024a021403f80960300057c0ab817e02ea006000e0026010402380be80d901f605ac0b6808402dc05bc0948117⟩, ⟨0x1fc0f106182e00e003a,51,0x4d00c200c80178005c0a5014e0096060c084810b0276034c042804d0106020806b017a010e05ec00c001c004c023c047017d02b2059c0ac00960300057c0ab817e0170060403f80ac02ea03ec06c016b02da02100b7016f0252045c06c8125⟩, ⟨0xf106182e00e003a,67,0x4d405480a701560230025001e02a00530005802400fc031c04d80bc002e05d80100067015c018003280d202fe02e406a81850170060404b018002ce05800af815802ae05f80478018011c05f40940026003803600b5816d01080494042804d00fe020c08b808201ac02b00ba80fb02f40438043817b01b205b80b78129⟩, ⟨0x1fe0c305c01c009e03a,41,0x36005a010c030003e02ee011805100a1010a01340bd017b027c054400c80c2024c020c09e0065017205b4042016e02de04a408b8128016c030009200cd0104048c0c300ac02ea036407d807f⟩, ⟨0x1b660a403e41b20c304c8140074029,7,0x16c04700a301e805b80b78129⟩, ⟨0x9701f20c305c01c00a003a,22,0x1b002d031001600b48083022e05b80b78129010a0330041017502f405ec09f014b0184061809300d9⟩, ⟨0xf707381fe0c305c01c00dc0680280124074026,56,0x44011401280440138027409980a901300024004011c023c049402700bd004c00700b6016a02d601340a2814b00320308093008300ca02e40b6808402dc045c09400a0030e05bc09480a2027802140300189016c030009200cd0104048c0c300ac02ea036407d807f⟩, ⟨0x2590f707383900ff06182e00e006e02800e8072029,27,0x37006f812c011c0628029007601fc046c08e016e016c030009200cd0104048c0c300ac02ea036407d807f0140061c0b78129⟩, ⟨0xff06182e013007002800e8052019,67,0x2700128133001e027c009818b017c04680b2816002ba045408a015602b001c0035806e0062016408e011e02d4033002680d601f4021c0bd813e003202800c380b3014404f00428060031202d80600124019a020809180ac01f603a401a00c2030c04980338065017201fc0b6808402500364041811702dc05bc0948175⟩, ⟨0x6f5c4520f0068030c15c0ad030817c0b8058028013807402d,32,0x46007c022800d004a011004e009e024805b00b50085028a0064041806700ca05b4042016e022e04a0050016f02ca02f803e81600252047008f00b3⟩, ⟨0x7f830c1700980380140074019,54,0x8780e3013e04c809980e5031a04180b2015502a805600ab803500ac01600c600e902d605b4042011701980358043817b02dc04f80610126017202b8050018702de04a4051013c010a01800838189016c030009200cd0104048c0c300ac02ea036407d807f⟩, ⟨0x3fc1860b80380140074019,33,0x3e005e011c05380a901ea03d80c70083022e05b80b7812902f4030809300a2027802140300189016c030009200cd0104048c0c300ac02ea036407d807f⟩, ⟨0x1fe0c305c01c00a003a,52,0xda010002a003e01ba011c02b00a7015202f00c400f501ec028c016818f020e01800c480a202d404a0041816b02da021008b808501ac05e807d008702f605b80b7812902960308093013c016c030009200cd0104048c0c300ac02ea036407d807f⟩, ⟨0xff06182e00e003a,62,0x7f0104012205740370158005001e400800f8007a00fc017810700c000d801680e90152029c07a0130025e04b80470098011e02640c80187016c030005c8123023604700920127010a0330066808201ac02b00ba80fb02f403e8043817b027c00640610186024c0364041811702dc05bc094807f⟩, ⟨0x4601fa0f906c830c17006102c014408003a,27,0x254085015f020e055c01b007a005a03a407a008e0130023c04c80a50106045c04280d6015803ec07d008701b205b80b78129⟩, ⟨0x6182e00e003a,60,0x2002a40168029026a03d40710064014e00f401f8183013401040bc015f02b2055c0848179020e018005781890094064805f80b2016a035006581910032054409f00c10184061807d008702f605e806b00ac02ea036407d8126024e04a8042804d00fe020c08b816e02de04a40668082⟩, ⟨0xdeb83e41860b904c01600a003a,16,0x1fe01a8036006900de0364041816b02da02100b7016f0252045c03b813e⟩, ⟨0xdeb83e41860b90548260074019,17,0x3200da018003d80ff0202040006c816a0250020c042016e02de04a408b8085⟩, ⟨0x1bd707f03e41920c304c01c0074019,67,0x1000300780220000401600e8007e01c401380f90232044c01480d70272039c09b8168024204580a9016102ba056c0958060017805a403980fe032a046c07080fb023804800928126024e013800e016c02d404a00b5816d0108033002681420292029c05480a600e801d406c80770326020c08b816e02de04a409f007f⟩, ⟨0x4a01f00d806b83541920c305401c0074019,22,0xba012b00b802f0039805601b2046c07d811c024a02f40b5816d010805b80b78129022e020803b8193⟩, ⟨0x1bd70e483f81920c304c01c0074019,28,0x5200440738039022c05840ba015b024a04980268019014e02a4053007400ea036403b81930106045c0b7016f025204f803f8196⟩, ⟨0xdeb83f81860980380140074019,34,0x1c80ac017e02dc081812b0330065c0cb00a60152029c047007500e801f006c811b01f60470093012a0106045c0b7016f025201fc066808200ee064c0a1013e⟩, ⟨0x5001f00c305482640e003a,18,0x44807b009803ac06c016b02da021006c8125009a01fc041811702dc05bc0948193⟩, ⟨0xdeb83f81f00c30380140074019,52,0x1ce029c0b08049016205680ad80bb01a803c8085810801a20340047010700ba017002d816900e6015807f019a01f6047005e80d802d605b404200d9024a0214066004d00fe020c08b816e02de04a40410077028405240a8803c007600e80cc8193⟩, ⟨0x6f5c1fc0c30380140074019,37,0xe0014030008002d20054035005601fc01b407700ec01da066c0cc80d901f6049405e816a025005ac0b680840198020803b819302840064041811702dc05bc094807f⟩, ⟨0x6f5c1fc0f906181c00a003a,52,0x216020405d807200c40058086807102e201ec02400ee01e003b4077811c024a049809400bd009a033400c810701bc023802d8073028401dc041005600c60180078802e010a064c0a4807f01f605ac0b68084005a0670041811702dc05bc09480d9⟩, ⟨0x37ae0fe06181c00a003a,47,0x1ec00b00cf01ac03240b3015c021603cc09680d000ba0674047005c00b602f0039805600c6041c03000f1005a00b80ce00fb017a03600b5816d010803640928085010401dc0c9814202920064041811702dc05bc094807f⟩, ⟨0x6f5c1f00c304c81c00a003a,52,0x4a036800600640040031404b016602be05700ad80de01e60420096808e020e018002e805b017805a4039805601fc066806c80fb02d60330026808200ee064c0a101490032019c03280b4033c01fc0b68084025003a8041811702dc05bc0948127⟩, ⟨0x37ae0c304c81c00a003a,19,0x5a403000fe009003b00cf812801980134041811702dc05bc0948193029202d00cf007f⟩, ⟨0xdeb83fc1f20c906182600e003a,47,0x8004b800e021e01f80888173023e05a00b1015d02b404ac03000bc02d201cc07f0138032a046c08e00cc009a050800c8065016805b4042012801d200b405480a600ea01d0041811702dc05bc094807f01b201dc0c9813e⟩, ⟨0x1bd706181c00a003a,38,0x8180bf02e8065c0d08039014c02a4053808e006801d403a007c005a068003380650168067809f014201b20498094012a010605b4042016e02de04a408b807f019a020803b8193⟩, ⟨0x37adb9307c030c0c2019,7,0xe405600d10170036407d8170⟩, ⟨0xdeb6e4c1860ad03801840b2019,22,0x64010b02cc04ec0ae00c6023a04c409680a9011c00e001b80ad02dc05bc094813a0346030809300d9⟩, ⟨0x1bd606182600e003a,50,0x10003011a00000400020000e00cc0490140017804f4018006f0348014003680560224044008001a3020e018004400870116006801680e901f602f40b50128010603600b5816d010805b80b78129022e0364092808500fe020803b8193⟩, ⟨0xf906181c00a003a,61,0x1d00be02e8010005101000248027801401fa00480a18144027e01400308148028e0518083806000b405a4045007100d4015800d80fe00da01ec07700ec01da03bc09180fb024802f40b5012801b005ac0b6808401b2049404280cc009a01fc041811702dc05bc094808200ee064c0d281a2⟩, ⟨0x8843ac10106c035c1aa0c3,2,0x908173⟩, ⟨0x25d08003e01e20e807003601ae0c90618280132070,11,0x48807300c60188030c06f012d02b8058c0ad00f2⟩, ⟨0x6181c00a003a,70,0x6980b002e4010807b803f01c8036c012800a029e0504035001b00e6041405e01a8034e02580b1015f004204200af015a02b6041c03000f2025a037807880a9014e0238056802e015402a004800ac0346034405c01a601d406940610170034403ec093012701b005ac0b6808401b20494042804d00fe020c08b816e02de04a403b8193⟩, ⟨0x3c41b00c305681c00d003a,17,0x142034a01cc06f0094012601dc0c980980132023804781a900fe05b80b78129⟩, ⟨0x1d20c305681c00b203a,28,0x17e015402f0102009801cc0a48142018406a805200ad01b20498095004d00fe020c08b816e02de04a4066808200ee064c0d480bc⟩]
def os : List (Nat × Nat) := [(386,0x7883a019c0c305c02bc11007f03800e805c028), (387,0x6c2846010007e83e41d80d905e01840ba04d), (388,0x7f03c41d00ce06182e00e003a), (389,0x1fc0f106182e00e003a), (390,0xf106182e00e003a), (391,0x1fe0c305c01c009e03a), (392,0x1b660a403e41b20c304c8140074029), (393,0x9701f20c305c01c00a003a), (394,0xf707381fe0c305c01c00dc0680280124074026), (395,0x2590f707383900ff06182e00e006e02800e8072029), (396,0xff06182e013007002800e8052019), (397,0x6f5c4520f0068030c15c0ad030817c0b8058028013807402d), (398,0x7f830c1700980380140074019), (399,0x3fc1860b80380140074019), (400,0x1fe0c305c01c00a003a), (401,0xff06182e00e003a), (402,0x4601fa0f906c830c17006102c014408003a), (403,0x6182e00e003a), (404,0xdeb83e41860b904c01600a003a), (405,0xdeb83e41860b90548260074019), (406,0x1bd707f03e41920c304c01c0074019), (407,0x4a01f00d806b83541920c305401c0074019), (408,0x1bd70e483f81920c304c01c0074019), (409,0xdeb83f81860980380140074019), (410,0x5001f00c305482640e003a), (411,0xdeb83f81f00c30380140074019), (412,0x6f5c1fc0c30380140074019), (413,0x6f5c1fc0f906181c00a003a), (414,0x37ae0fe06181c00a003a), (415,0x6f5c1f00c304c81c00a003a), (416,0x37ae0c304c81c00a003a), (417,0xdeb83fc1f20c906182600e003a), (418,0x1bd706181c00a003a), (419,0x37adb9307c030c0c2019), (420,0xdeb6e4c1860ad03801840b2019), (421,0x1bd606182600e003a), (422,0xf906181c00a003a), (423,0x8843ac10106c035c1aa0c3), (424,0x25d08003e01e20e807003601ae0c90618280132070), (425,0x6181c00a003a), (426,0x3c41b00c305681c00d003a), (427,0x1d20c305681c00b203a)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 386 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x3781b5cda66d03641b10d646af34f1a38cfe64c3241914c6462f2f917b0b0451428893d89d64c324011fc8da45420f105c7e83f11f78f487643941b50da46c83441828c005ea2ef1688b345502a514c8a3c50c27813b89d84cc26412705281be0c905700e802c010 else (if page<2 then 0x691b479a3ad1368133f59f8cfb676b399960caf64831cd8e2c6e618b0a984cc255e02e9d70ab7b5afad756b4aff5792ab1546a9251ea8c538e9c04dea639300959497244120a8f6468a2cd156874426a100fb47cd3dd9ee8f7077c3b19d84eb87393901c74e366fe else 0x9924c8a6172f29784a964c3259929c93a4932388cdc66a32d1948c8c63e3071658ad45562a513e89bc4b622b0ec86b4306135098846c22210f07981d408e03f014800bfd9feaff47e4bed9f22f567a33cf5e0aeea7643b05d46e7a716b811ab6d596ac3519a72d2c)) else (if page<5 then (if page<4 then 0xc01dfe2fe57debc7dd52e2b708b795bb2dd56e7b705b7adb56d9b6c5b52da36c6b62daced3f62ab0b57eeb975b0ad1d666b29581abbd5ceae555aa90d47a9ff483a2a50f6871437a1b50ba83d41ba08cffa7db3c59decee675f3ae9d24e6a6fd34f99dccd2653326 else 0xd3269574a5a42d20e8cb3bf9dcce9e73b3959adccd6663319985cc1e6072fd97ac9964c726192ec96e4b325792ac94e49f24b923c91648323d91ac8ce3df1e78f1c6e634f14f8a1c4fe27b121889c3fe1bb0bb859c2a614309583fc1f60d704d81ac0c6053027812) else (if page<6 then 0xe617307975cb8e59f2bf94dc99e49f2378fdc7ce3cf1ab899c41e19f0c785dc2de1670af821c01df7efbb7d3be1de76ef7771baedd36e7b739b9bdcd6e67719b8adc46e1f6b7b55da8ecc75f7afad7cebdf5ebac8d5e6ae3553aa7d536a974f9a72d3669a34cda65 else 0x398dcc4))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 7234 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 7234 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 7234 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 7234 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 7234 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 49, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 7234 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 369) : 0 ≤ seedRef (i) ∧ seedRef (i) < 7234 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 7234) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg369 : ∀ k : Fin 2, 7234 ≤ seedRef (369+k.val) ∧ seedRef (369+k.val) < 7282 ∧ seedMask (369+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (369+k.val)-7234) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 369 ≤ i) (hi : i < 371) : 7234 ≤ seedRef (i) ∧ seedRef (i) < 7282 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-7234) := by
  have h := origin1Pg369 ⟨i-369,by omega⟩
  rw [show 369+(i-369)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 7234 ≤ i) (hi : i < 7282) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (i-7234) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 7234+(i-7234)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt1 (i-7234) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg371 : ∀ k : Fin 6, 7282 ≤ seedRef (371+k.val) ∧ seedRef (371+k.val) < 7327 ∧ seedMask (371+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (371+k.val)-7282) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 371 ≤ i) (hi : i < 377) : 7282 ≤ seedRef (i) ∧ seedRef (i) < 7327 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-7282) := by
  have h := origin2Pg371 ⟨i-371,by omega⟩
  rw [show 371+(i-371)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 7282 ≤ i) (hi : i < 7327) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (i-7282) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 7282+(i-7282)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt2 (i-7282) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg377 : ∀ k : Fin 9, 7327 ≤ seedRef (377+k.val) ∧ seedRef (377+k.val) < 7367 ∧ seedMask (377+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (377+k.val)-7327) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 377 ≤ i) (hi : i < 386) : 7327 ≤ seedRef (i) ∧ seedRef (i) < 7367 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-7327) := by
  have h := origin3Pg377 ⟨i-377,by omega⟩
  rw [show 377+(i-377)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 7327 ≤ i) (hi : i < 7367) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (i-7327) := by
  simpa only [show 7327+(i-7327)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt3 (i-7327) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7367, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State3) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs371 : i < 371
  · by_cases hs369 : i < 369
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
  · by_cases hs377 : i < 377
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 42 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 42, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<42) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<42) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State4]
  by_cases h : i<7367
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7367 < 42 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7367) hj
    change Sat f (wantedMask (i-7367))
    rw [q]
    exact outGood f good _ hj
