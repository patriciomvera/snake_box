import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x66e800c004, 0x6f5c49005502680d4010005, 0x7401a005, 0x13401a005, 0x1a80a404a005, 0x11c01e007, 0x37ae08103f807c032007, 0x4d80ec04101b80a403e007, 0x27812408e007, 0x8640a00300100038018008, 0x6f5c0a00300100038018008, 0xdeb8a800e20610100038018008, 0x37ae0e004001840b8050018007c018008, 0x33d0118051026010c05802a80e0044008, 0x5200d00610248118088008, 0x66e8052009, 0x7402a00d, 0xb403a00d, 0x13403a00d, 0x17403a00d, 0x13405a00d, 0x11a00d, 0x6f5c0bc03e010007c02c00e, 0x3780fc05e00f, 0x37817c09e00f, 0x11e00f, 0x13409902d007803801b00d4048014, 0x9a02d00e803c01c00d4048014, 0x9a02d00e803c01c00d4064014, 0x17403a015, 0x9b01fc0ce03e01c00dc052016, 0x6601700a004c82200b2017, 0x12e017, 0xcdd09703300e006c02e014009d0440218080018, 0xf9064830c1700a004f0274098018, 0xcdd026010c018, 0xcc03601700a004c8250110018, 0xcc03601700a004c8258110018, 0x19bacc686601b00b705a8264110018, 0x19bacc686601ae0d505c0264110018, 0x7c83541860b50548280132018, 0x19bacc686601ae0c905c02d4132018, 0x492018, 0x37ae05c01a80b403a019, 0x1bd7d8566e813006102c0140092038014808003e019, 0x337425c124046010c06002b8124040019, 0xcdd0218042019, 0x25c0700164072019, 0x25c1240380072019, 0x2c8154092019, 0x308164092019, 0x3081640aa019, 0x3c81640aa019, 0x3c81840b2019, 0x920132019, 0x1a9acdd00e803c01c, 0xcdd663413801c, 0x2080f406a01d, 0x5801c0080030817809a01d, 0x13a01d, 0x3535a3f05d027807401e, 0x2080fc06e01f, 0x3f810407e01f, 0x3f81840be01f, 0x6f5f3740c305002380c001f, 0xa002000fe04101e00e006e020, 0x50010004101f00f0070020, 0x1b9307f03f018007102080f0070020, 0x50018008002080f0070020, 0xb0038010006102f01540a0020, 0xb0038010006102f01700a0020, 0x1a9acdd0184074021, 0xcdd0218082021, 0x186023, 0x5480a404e025, 0x3280d4052025, 0x8340ec06e034019c08c026, 0x4b2028, 0x37ac170078030c100071034014005a029, 0x1b9315005c01f0071033818405e029, 0x64030c1300790340180074029, 0x3881a4092029, 0x12405c0152080038819409a029, 0x15005c010007f038819c0a0029, 0x25c0bc02000f207603a01a00c0029, 0x7482a4112029, 0x7482a414a029, 0x7482a414e029, 0x7482c4152029, 0x12404001d80e006082e015a0a9050023008002c, 0xd603b01780b0056829011802c, 0x1a14cf386b01d80bc058029011802c, 0x11083b01780b005702b414802c, 0xd0a679c15802c, 0x11602f81740af056029811c02e, 0x43a0fe078039819c0be057829811c02e, 0xd0a679c35c0ee05f029811c02e, 0xd0a679c15c02e, 0x3f81c40de02f, 0x97015e02f, 0xb803c0100071034019409a030, 0x361598d0b8034419a08003881a00ce030, 0xa800e2031, 0xe6033, 0x30c168034, 0xd20684c168034, 0x4ca034, 0x12e0104072035, 0x99016a035, 0xd4d690016c036, 0x337416008c03801300860400184092038, 0xd4d07002000bc05c028008003a, 0x6a684901c008003f41c00c105c028008003a, 0xd4d030008003a, 0xd8507381dc0de065031809c03a, 0xd85033809c03a, 0xdb367a01d408603501980c803a, 0xd4d66ec17403a, 0xd4d690417403a, 0x38418603a, 0x1fc0be03f, 0x1fc0de03f, 0x1fc0ee03f, 0x17e03f, 0x2480e004001860a904e82640c0040, 0xd4d030010c040, 0x4900fd070030417a040, 0x26412e09201c0040, 0xb0030410006102f01700a0041, 0x15005c00fe071034019c0a0041, 0x5c01e007103701a00c2041, 0x4081c40c2041, 0x36ce0f204081c80e2041, 0x4081f40e2041, 0x4081fc0e2041, 0x1b9307c02040e2041, 0x994182041, 0x1b40ca045, 0x6a68190048, 0x1c40a2049, 0x3081640aa049, 0x3081640ae049, 0x3c81840b2049, 0x6c2b3741d406e034818809d04301840b2049, 0x39819806803201860b805482740b204c, 0x3b01a00cd06503101600a0047023011004c, 0xdc06c035419a0c9061826011004c, 0x6e03601aa0d0061827413204c, 0x3980ec068030c15a04c, 0x6b183980ec06e032818804c, 0x6b1819804c, 0x1c40a204d, 0xe703b81a00cf065031811c04e, 0x7381a00cf06182fc13e04e, 0x7381ae0d0067830c13e04e, 0x6b1819c04e, 0x1c40a204f, 0x3f81c40de04f, 0x97019e04f, 0x5c01e007f03881b00d0050, 0x5c01e008003881b00d0050, 0x5c01e008003881b80d0050, 0x36ce0f004001b80d0050, 0x1c40c2051, 0x66030c0e2051, 0x1a2051, 0x6c281a8054, 0x3081640ae055, 0x3c81840b2055, 0x3c81d40b2055, 0x35340c806182600b2055, 0x6c281ac056, 0x30817c0b2057, 0x3c81840b2057, 0x510218100058, 0x1b2059, 0x1ba05d, 0x7c03601920c304401fc0c205f, 0x8741f00d806181fc0c205f, 0x1fc0de05f, 0x1fc0ee05f, 0x1be05f, 0x1b3807203800c8060, 0x6d981d40e607203800d4060, 0x70030c0e6060, 0x1bd607002e810c060, 0x6f5c1c00c3050027811c060, 0xdeb0380186060, 0x4b217003e81c40ca061, 0x37260fe07e02040e2061, 0x1bd6dc982040e2061, 0x1d20c906182a4102061, 0xff06182e015e061, 0x6b1b4299e704681c40da065, 0x1d40da065, 0xdc9ece41cc066, 0x1d2069, 0x18606b, 0x1da06d, 0x1de06f, 0x1bd6dc983e0102071, 0xa801e2071, 0xdb381f80f8072, 0xde06d9c1e4072, 0xea073, 0x1ee077, 0x1b9307c01f80f8078, 0x1b9307f03f01f0078, 0x1bd6db283f81f0078, 0x6d9c1f0078, 0xde06e4c1f0078, 0x1fa07d, 0xdeb6e4c1fc07e, 0x6f041fc07e, 0x1fe07f, 0x202081, 0x92045a0d806803241700b00510280132086, 0xdc967a01d4086, 0x186087, 0x12e08c41a00cd056828011c088, 0x2a4132089, 0x970192089, 0x11e08d, 0x37413a08d, 0x1a208d, 0x27c12e08f, 0x33c13e08f, 0x33c15e08f, 0x1a208f, 0x3a80fd06c0354186094, 0x6a82d4132095, 0x19406a02d0138095, 0x2f413a095, 0x7581bc0d806b834818c096, 0x6b827c132097, 0x6b82dc132097, 0x7b837c1ae097, 0x28413a099, 0x7501b80d806a830c13a099, 0xcdd6634142099, 0x25c1240380172099, 0xcdd663413c09c, 0x13e09d, 0x37417a09d, 0x24807e838017a09d, 0x6e835419a09d, 0x7e83741aa09d, 0x7581b00d7069031817e09f, 0x6f835c19e09f, 0x7002000c105f02f01700a0, 0x30c1820a1, 0x1860a3, 0x4b20a8, 0x7c83a41920a9, 0x7e82f416a0ad, 0x3dc0fe07803bc1cc0ae, 0x4ca0b4, 0x7e83e41ea0b5, 0x3ec0fe07b83981ac0b6, 0x7e01fa0f907b03a01b00b8, 0x7e02000f907b03d01b00b8, 0x4420fe07e03c81d40ba, 0x4500fe07e03c81d40ba, 0x1860bb, 0x8842000fd07a03b01b80bc, 0x8c02000fd07a03b01b80bc, 0x3fc1be0bf, 0x3fc1ee0bf, 0x26412e09201c00c0, 0x18a0c3, 0x18e0c3, 0x73c1f00f006c03401920c3, 0x4b81c806c03401920c3, 0x1960c3, 0x1a60c3, 0x44210107f03601aa0c3, 0x8741fc0f806f03601ae0c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1e60c3, 0x33180c3, 0x33cc0c3, 0x36160c3, 0x36c80c3, 0x3900e806c032418c0c4, 0x7581ec0de06c035c1a40c6, 0x34419a0c9, 0x34419e0c9, 0x3d80fc07803b41c80cc, 0x34419e0cd, 0x7e83741aa0cd, 0x7e83e41ea0d5, 0xdb383f81f80f2, 0xdeb6e4c1fc0fc, 0x37ae119, 0x41a133, 0x41a135, 0x37ae135, 0x41a137, 0x37ae137, 0x418141, 0x420141, 0x428141, 0x37ae141, 0x37ae149, 0x418161, 0x420161, 0x42a161, 0x37ae161, 0x418171, 0x422171, 0x428171, 0x430171, 0x37ae171, 0x37ae179, 0x442195, 0x438199, 0x440199, 0x444199, 0x45a199, 0x462199, 0x4521ad, 0x4581ad, 0x43a1af, 0x4581af, 0x4381c1, 0x4401c1, 0x4461c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4381c9, 0x4401c9, 0x4521c9, 0x4601c9, 0x4381cd, 0x4421cd, 0x45a1cd, 0x4401cf, 0x4521cf, 0x45a1cf, 0x4421d5, 0x4601d5, 0x43a1d7, 0x4521ed, 0x4581ef, 0x43a1f7, 0x4501f9, 0x4601f9, 0x9704b0248, 0xa844b8248, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3615ac7, 0x37adb67, 0x37adbc1, 0x3ac10107f83601ae0c3, 0x3980fd06e030c15a04c, 0x37adb9307c030c0c2019, 0x8843ac10106c035c1aa0c3, 0x30c0e003a, 0x1b6704081e40e4071, 0x37af9ba12e030c13006002c0140060029, 0x1c007403601860b80408184074029, 0x25c074030c0b003a, 0x6d9f374140060021810007202080d4052019, 0x25c074030c0c003a, 0x8843f010007c83a01b00d706a830c1700a9, 0x25c074030c13003a, 0x25c07403801aa0c305c82640c2059, 0x4420fd06c03541860bd, 0x4b81c9074035418603a, 0xde0888443a0fe07c03601ae0d506182640de03a]
def ts : List Step := [⟨0x25c074035418603a,63,0x1d002780bc00c2033806000d602f0028409d016701a403440b9816f02d605740a40158028204fc09e813e004e037002880fc009a03240af015f015600a8046808e0064022808e817702ea0434087011a0232031403a80d902c2058c03b016402ca046c08380da022e01dc0578170014605c80b60174⟩, ⟨0x3ac1c007f83601ae0c306082f01700a0,7,0x478085010b01f205a00870112⟩, ⟨0x6f5f37424803b015409a04101b80d405201f,5,0xe0004096000f⟩, ⟨0x8741fc0de06c035c1920c305c02a414009e04e82000c205502080e807003701a80a4030016,41,0x7400a4007809b812b026604c8022803f01a805980bd80cd0044047808a010e0224031406c816102c601d806d011700ee011c03a80a302d800a80ac003d007805900b2811b02c4058008d0107⟩, ⟨0x12e03a018603a,72,0x1a004d4081804501d802d40be010502f401b4035810c004203a007580ea00d2040007380250052009000f816f02b805040a58158027805380a7814c029a03f0026811d01ba057807800ab011400a805380a8011800cc053017901de05d0051804702e402bc0b800da021a043808b8118023204700b0011a00ea01d80b201650236041c03b816c⟩, ⟨0x6f581fc0f8070030c0b2055,4,0x150034005d811c⟩, ⟨0xfe07c0360186088030815408203a,27,0x35405880d201140114054008c0146012003a813502fc02b8043816c01b205840b1807602c8059408d8107022e036807d8077⟩, ⟨0x25c12c86601fc0f806c030c1700a004e8154074018,48,0x2c02d001f005401aa02a400c80cb01a202e805c00b702fe04ec0bf00ae010e01200100021004a008c08a80fb022c046006280d902c2058c03b00da022e01dc0b600c400aa03f0026817d01e400dc01d8075020e05900b2811b⟩, ⟨0x1f00e006181640aa019,8,0x1a202dc01a0033022a045808b80c5⟩, ⟨0x9704900f80618154074019,25,0x127019000340570181006000d807d804901b205840b1807601b4045c03b816c001e01340af0075020e05900b2811b⟩, ⟨0xc304781fc0de03a,13,0xe30136018404e80620234058c03b016402ca046c083816c⟩, ⟨0x12e09201fc0d8064030c1700a004e81640aa03a,43,0x52009f807c0042021006b80a1030603540658040027402e005b80b9011802a8018811501b4045808b8118018a01dc06200c902be015407e004d02bc05f401b803b00ea041c045808a02c8059408d816c⟩, ⟨0x9704900d806182e014009d03001600a003a,33,0x148027e01f00108036010805b805c00b70172045408b01170230031403a810702c8059408d807700cc057c0b6005501f801340af017d01ae02b806d00fb⟩, ⟨0x7f03c01b00d5061828013a08804001a00c003a,33,0x920114024c052008b012e02840c180d501ec03900658125008004e805c00b70172045406d0116022e0460062807702d800dc01d8075020e05900b2811b⟩, ⟨0xf007703a41b00c906182a411c04e,9,0x10f0130048007e810e0222026c0b2811b⟩, ⟨0x33740dc06a830c17009d04401840b2049,13,0x27028202ac0118157011a00c804780da021a044808c811b⟩, ⟨0x66e81b80d806a830c17009d04401e40c2059,11,0x55809f00ee004e02ac01180ad006a036808c811b⟩, ⟨0x1fc0fd07803a41b00d506182e015209d04402000c203a,31,0x61c04e8183018e028409d00d0019c062407e808a031003d8069811c00ea03640b0816300ec05900b2811b020e045c06200ae01b403ec051816c⟩, ⟨0x25907f03f01d20dc06c03541860b804e81840b203a,19,0x3f4067808a0312062003a80d902c2058c03b016402ca046c08380da022e015407e004d⟩, ⟨0x25907f03c01d20d806a830c17009d0400184074030,42,0x2d80140242025800600f501e6037c05801590284062c09301060314045408c011a01b205840b18076022e01dc007805500ac016007e004d006e00ec03a810702c8059408d80ae01b403ec051816c⟩, ⟨0x9704900fe06c030c1700a004e82000c203a,37,0x45007e04d406a80d001a403f40540184014c06300518047023803640b0816300ec045c03b817d019201980af816c01f8057801b803b00ea041c0b20165023602b806d00fb⟩, ⟨0x4b824807f03601860b8050027410003a,33,0x180028206080a780fd0220061007200a60080061805c818d015c036807d8077018803240af816c00aa03f0026815e02fa00dc01d8075020e05900b2811b⟩, ⟨0x4b824807f03601860b805002740c003a,54,0x1800000140240003002e030a0084045814002a202280a5014701fa01bc06880d501e8039000c808402da032c0928040017002dc05c811501b4045808b8118018a01dc033015f02d8003c02a80fc009a05780be8037007601d4083816402ca046c06b818e⟩, ⟨0x25c12403f81b00c305c028013a03a,40,0x5800c80180036004205000a5006f00fc01f404500bd017c020c05f80a3008e063c06b818e01b205840b1807601b4045c03b816c00aa03f0026815e02fa00dc01d8075020e05900b2811b⟩, ⟨0x61820408203a,12,0x19402e005b8083010c021408a8116022e031403b816c⟩, ⟨0x30c18006001d00d4052019,18,0xb88130017002dc05c811501b4045808b80c500ea041c03b819100e205900b2811b⟩, ⟨0x12e09201fc0d806182e013a03a,28,0x14c00cc0c60192015c0644035010c00e2008c07d00ed0320036807d8075020e05900b2811b00ee05f4064806602be05b0026815e⟩, ⟨0x4b824807f030c180080030810407401d,57,0x152028605a4058005a018200e802300fe00e80318059805d01020280041004e026803500b30137025e04c00970043008800e4035810000d4043008d00c501b205840b1807601b4045c03b80c40192057c02b005801f801340af017d008e01d4083816402ca046c051816c⟩, ⟨0x6d98540141061830410007f034018408203a01c00d405201d,32,0x360074061004b010001d005980810140020809a0137025204bc097012d01b4045c062816102c601d80b201650236041c06480a302d801b00440039⟩, ⟨0x6d985400c306082a410007f034018408203a01c00d405201d,45,0x4c000a01d0000004b00080128004801a002600740400134025204a009c0139026c020803c007900f40104021019501b4045c062816102c601d80648066001e011c03a810702c8059408d80a302d801b00440039⟩, ⟨0x6f5c1d80c3060829810006f030817808203f01d00c003a008,28,0xc0051000b801902a0002804a8013016000e8040010d022204680b1807600ee011c03a810702c8059408d80a302d804d403d80c7⟩, ⟨0x30c14c06f02f80fc07400f,19,0x5540a2807200c0005c00c0019021c044408d016300ec05900b2811b020e01ec06380b5⟩, ⟨0x36cc1700a4034419a0c304001b40d006101d00c0010007,21,0xe0112002003a008a00e6019408f812201b4045c08c80c502c2058c03b016402ca046c083816c⟩, ⟨0xdb30a801fc0d806183041600a9053027c110080034018408203a01c00d405201d,55,0x3a40ac00e102a0024404a01990000025802e80020024004400a800b033002ac05600b5032e03180500082008404e8098813001a80658086810e0222044808d00d902c2058c03b01170192019800780ae01b403ec0238075020e05900b2811b014605b007d0039⟩, ⟨0xa804b80fe06c030c1820a904f82000c204101d00d405201d,41,0x10001600700cc00670198065c06500c600f2028002100d3027404c009500a2024a05980cd003900d601b008c00c401920198007805500ae01600be804700ea041c0b201650236028c0b60088⟩, ⟨0x6f5c1f20e906182d41520a00400184074038,18,0x1400a600dc0230019008a01fa01d4083816402ca046c03b80ae01b403ec0938135⟩, ⟨0x37ae25c07c830c16a0a905002000c203a,18,0x1400a600460230017808a033803f403a810702c8059408d807702fa02b806d00fb⟩, ⟨0x33740fe06c03541860b805a8280110018,11,0x3940828156027c0090073002301b4045c08c0107⟩, ⟨0x6f5c4b824807f03601860b8040018408203a,45,0x187013a060c06a808a01a400c801a819e014c05fc0ce80c7010404e806c816102c601d808b80c4019205b002a817d015c036807d80fa00d0066c0ca00f10070064c08c8075020e05900b2811b01f801340af015f⟩, ⟨0xdeb6e4c1d20c305481840b2019,7,0x3f4045016a006405900b2811b⟩, ⟨0x4b824807f03601860b8040018408203a,35,0x3f4045017f011802980cf01a0033e01a00cd80fa032803640b0816300ec045c0af805501f801340af017d007003c40c98075020e05900b2811b023202b806d00fb⟩, ⟨0x12c83f81d20d806182e016a0a00400184074018,38,0x2280b201aa04d409e80d202fc00a407e80ab0114029c054008c014c0678011811901b205840b18076022e01dc02a80fc009a02b806d00fb008e01d4083816402ca046c051816c⟩, ⟨0x25c12403f81b00c305c02000c203a,41,0x187013a060c06380d50142034809d008a0338068001900350060068808000fa00fe01f40d080a301b205840b1807602c8059408d8107022e01dc062017d0192057c0b600fc02bc02b806d00fb⟩, ⟨0xf007483601920c305481fc0de03a,5,0x187013a060c063816c⟩, ⟨0x9704900fd07c036018608003f8180074019,31,0x24809180a4012e02840d200a600a00608068811b018803240af816c00aa03f0026815e02fa02dc0628117022c045409d00b900ee041c06d0036⟩, ⟨0x4b824807f036018609f0400180074019,66,0x8401760226048c0a9809600e4019007c00b60136030c063009d018e0490055805301400288053002d011602a804500fd034a00d8017010e022201d406c816102c601d80b20165023603100be80c900cc057c0b6004d01f8057805700fb024e04e805c810701b4049406a80cb017002dc03b80c5022e045808a8118⟩, ⟨0x150030c1600a004402000fe0680300140074029,37,0x910244025803200c1016c026c06180c6013a060c02980a001440434088811a01b205840b1807602c8059408d80c900cc05b005b80c5022e045808a813a017201dc08380da⟩, ⟨0x12e09201fc0d806182e010003a,55,0x17803180db013203fc0a7815a021e061c08800d801fa0388045009b0148022c04e00a5034e03bc01181a601aa032c05c00b70346045406d00fb022c045c08c00c500ee0310064815f02d8015402b805801f801340af017d01e2064c03a810702c8059408d8119⟩, ⟨0x33742480fb06601fc0f706c030c1700b5050027c132088,7,0x3a80810025004c00d808b0119⟩, ⟨0x12e09201fc0d806182e00c003a,88,0x134027802f806301bc038007b805c00b20174055802b005a00b801181a901600424063009f01160410045015d0280056c0ac0154020203f40a5814a028c05240a380d101aa01c003f016d0196049409d0127017002dc05c8115021c044808b011702300468062816300ec0310064815f02d8015402b805600b003f0026815e02fa00e0078819300ea041c08c80d701f401f406d016402ca046c035010000fe06440d40077⟩]
def os : List (Nat × Nat) := [(377,0x25c074035418603a), (378,0x3ac1c007f83601ae0c306082f01700a0), (379,0x6f5f37424803b015409a04101b80d405201f), (380,0x8741fc0de06c035c1920c305c02a414009e04e82000c205502080e807003701a80a4030016), (381,0x12e03a018603a), (382,0x6f581fc0f8070030c0b2055), (383,0xfe07c0360186088030815408203a), (384,0x25c12c86601fc0f806c030c1700a004e8154074018), (385,0x1f00e006181640aa019), (386,0x9704900f80618154074019), (387,0xc304781fc0de03a), (388,0x12e09201fc0d8064030c1700a004e81640aa03a), (389,0x9704900d806182e014009d03001600a003a), (390,0x7f03c01b00d5061828013a08804001a00c003a), (391,0xf007703a41b00c906182a411c04e), (392,0x33740dc06a830c17009d04401840b2049), (393,0x66e81b80d806a830c17009d04401e40c2059), (394,0x1fc0fd07803a41b00d506182e015209d04402000c203a), (395,0x25907f03f01d20dc06c03541860b804e81840b203a), (396,0x25907f03c01d20d806a830c17009d0400184074030), (397,0x9704900fe06c030c1700a004e82000c203a), (398,0x4b824807f03601860b8050027410003a), (399,0x4b824807f03601860b805002740c003a), (400,0x25c12403f81b00c305c028013a03a), (401,0x61820408203a), (402,0x30c18006001d00d4052019), (403,0x12e09201fc0d806182e013a03a), (404,0x4b824807f030c180080030810407401d), (405,0x6d98540141061830410007f034018408203a01c00d405201d), (406,0x6d985400c306082a410007f034018408203a01c00d405201d), (407,0x6f5c1d80c3060829810006f030817808203f01d00c003a008), (408,0x30c14c06f02f80fc07400f), (409,0x36cc1700a4034419a0c304001b40d006101d00c0010007), (410,0xdb30a801fc0d806183041600a9053027c110080034018408203a01c00d405201d), (411,0xa804b80fe06c030c1820a904f82000c204101d00d405201d), (412,0x6f5c1f20e906182d41520a00400184074038), (413,0x37ae25c07c830c16a0a905002000c203a), (414,0x33740fe06c03541860b805a8280110018), (415,0x6f5c4b824807f03601860b8040018408203a), (416,0xdeb6e4c1d20c305481840b2019), (417,0x4b824807f03601860b8040018408203a), (418,0x12c83f81d20d806182e016a0a00400184074018), (419,0x25c12403f81b00c305c02000c203a), (420,0xf007483601920c305481fc0de03a), (421,0x9704900fd07c036018608003f8180074019), (422,0x4b824807f036018609f0400180074019), (423,0x150030c1600a004402000fe0680300140074029), (424,0x12e09201fc0d806182e010003a), (425,0x33742480fb06601fc0f706c030c1700b5050027c132088), (426,0x12e09201fc0d806182e00c003a)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 377 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x3b29d60ea87393979c74e0a6f03699b44d646ae3569a78d3867e3399878c285f82f817b0bca5e22e51724b865ba2c115b4aba52c29593e499c4a724e12688da466229102c8063f11f28f907c43e01ab0c405a628713d89e04ee25411e08e045412f04a023c0d4010 else (if page<2 then 0x740b9f9c5ae16702b80dc04e016adb565ab0d2c68f3475a04cfd67e32b58e2c5e61c30a984cc255d8ae9572eb8c5c0add96b4b495a3ad09518a80539a9c54a4a3051728ad450a004fe27cd3d29be4bfa5d12b28a643d21c90807e43ed1f00f707923c79e34f12767 else 0x929c91e48b232911475638d1c18d8c6a23371998cc465a3271918c1c5962ab1538a9450a28113e89c44de22b109879c34219d0cc865c2ee15509d84c421e10d07b8104052016ff57f3bf1df82fa27abbd59ea6f4f7a3bcf5e0ced675abab5d58eaa74bba55d16e89)) else (if page<4 then 0xc2e610f04f7f8bc7dd52e79730b96dc56e23710b87dbf6de56dab59da92d4368cb39d9c2cc563bb1b58cec2d5faaf8d7a6bcb5cbada56a2b01572a9ad3fe907463a1ed0e286f436a19507a83b41ca0dd0067ff3e79f2cf867c13ce9914c666172f29624aba557261 else (if page<5 then 0xd9f6cf7679b31d94ec53627b12d88ec435f7af9d7c6bdf579aa9d53ea9b54ba90d466a2750ba7fd2ae9074699d3cd0e66b33197acbce567265931c9864bb25b92cc95e4ab253927c92e48f24191dc8e646b233904c7fe3f71e38edc6e63571a78bec5de25b12787f else 0x1d49ea4751ba85d41e9ff4f7a5bd12e85f4039ffcf6e7673a3933c79e20f103867c31e1770b7859c2be05f02b807c01dfc6fab7c7bbddde6ee375fbaedd66ea774dba5dcf6e73735b99dc66e2f715b89dc46e1f6c9b60daf6d77683b40))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 40, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 7234 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 360) : 0 ≤ seedRef (i) ∧ seedRef (i) < 7234 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 7234) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg360 : ∀ k : Fin 2, 7282 ≤ seedRef (360+k.val) ∧ seedRef (360+k.val) < 7327 ∧ seedMask (360+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (360+k.val)-7282) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 360 ≤ i) (hi : i < 362) : 7282 ≤ seedRef (i) ∧ seedRef (i) < 7327 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-7282) := by
  have h := origin2Pg360 ⟨i-360,by omega⟩
  rw [show 360+(i-360)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 7282 ≤ i) (hi : i < 7327) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (i-7282) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 7282+(i-7282)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt2 (i-7282) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg362 : ∀ k : Fin 2, 7367 ≤ seedRef (362+k.val) ∧ seedRef (362+k.val) < 7409 ∧ seedMask (362+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (362+k.val)-7367) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 362 ≤ i) (hi : i < 364) : 7367 ≤ seedRef (i) ∧ seedRef (i) < 7409 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-7367) := by
  have h := origin4Pg362 ⟨i-362,by omega⟩
  rw [show 362+(i-362)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 7367 ≤ i) (hi : i < 7409) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (i-7367) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 7367+(i-7367)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt4 (i-7367) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg364 : ∀ k : Fin 5, 7409 ≤ seedRef (364+k.val) ∧ seedRef (364+k.val) < 7457 ∧ seedMask (364+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (364+k.val)-7409) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 364 ≤ i) (hi : i < 369) : 7409 ≤ seedRef (i) ∧ seedRef (i) < 7457 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-7409) := by
  have h := origin5Pg364 ⟨i-364,by omega⟩
  rw [show 364+(i-364)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 7409 ≤ i) (hi : i < 7457) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (i-7409) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 7409+(i-7409)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt5 (i-7409) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg369 : ∀ k : Fin 8, 7457 ≤ seedRef (369+k.val) ∧ seedRef (369+k.val) < 7498 ∧ seedMask (369+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (369+k.val)-7457) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 369 ≤ i) (hi : i < 377) : 7457 ≤ seedRef (i) ∧ seedRef (i) < 7498 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (i)-7457) := by
  have h := origin6Pg369 ⟨i-369,by omega⟩
  rw [show 369+(i-369)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 7457 ≤ i) (hi : i < 7498) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) (i-7457) := by
  simpa only [show 7457+(i-7457)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt6 (i-7457) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7498, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State6) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs362 : i < 362
  · by_cases hs360 : i < 360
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
  · by_cases hs364 : i < 364
    · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin4Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs369 : i < 369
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 50 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 50, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State7]
  by_cases h : i<7498
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7498 < 50 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7498) hj
    change Sat f (wantedMask (i-7498))
    rw [q]
    exact outGood f good _ hj
