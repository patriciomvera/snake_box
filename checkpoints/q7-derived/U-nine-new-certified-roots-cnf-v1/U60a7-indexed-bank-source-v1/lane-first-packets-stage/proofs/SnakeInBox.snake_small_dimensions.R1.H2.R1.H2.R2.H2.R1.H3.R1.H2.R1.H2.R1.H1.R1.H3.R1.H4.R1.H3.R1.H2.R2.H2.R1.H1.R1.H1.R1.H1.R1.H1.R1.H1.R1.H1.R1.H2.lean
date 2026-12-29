import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x66e800c004, 0x1bd7cc7013c09a0300100074010004, 0x34280ae05100a404e004, 0x6f5c09e04d0178080010005, 0x6f5c49005502680d4010005, 0xb401a005, 0xd0a679c2580ac03600f0052005, 0x6f5c0a002f0100030010007, 0xbc01e007, 0x37ae0ad05401a00a004701680a4040007, 0x690337412805b02a014408601c00d405a007, 0x36cd9e80a403a810c06a03401840ae04901d0048014008, 0x23009802c00dc06a0220100064014008, 0x6f5c0a00300100038018008, 0xdeb813c09a030010007c018008, 0x37ae0e003081700b0050018007c018008, 0x83009e0490178080018008, 0x6f5c0c204f0178080018008, 0xe003401840b80570278124040008, 0x69033ce12805b02d015c06801c00b4052008, 0x1b660a4030c0d00580268124074008, 0x5200d0058028012408c008, 0x6f5b6cbb0a0fc05502a414808003e41de0e806c02e00c20580278134092008, 0xc30248048014009, 0x66e8052009, 0x1bd7cdd030c0c2009, 0xcdd026010c009, 0x112009, 0x35359e80e403e4186009, 0x361400b, 0xb403a00d, 0xcdd00b403c00d, 0x13405a00d, 0xcdd03601aa0c3056826405a00d, 0x52018606802c013c09200d, 0x6f5c0fe06101b807c02c00e, 0xd0a679c25c0ae03700f804c00e, 0xa703380dc05e028013c08c00e, 0xbc03e00f, 0x13c03e00f, 0x11e00f, 0x3614013, 0x6601700a004c82200b2017, 0xcdd026010c018, 0xcc03601700a004c8250110018, 0xcc03601700a004c8258110018, 0x19bacc686601ae0d505c0264110018, 0x19bacc686601ae0c905c02d4132018, 0x492018, 0x37ae05c01a80b403a019, 0x6f5c0aa04d02080b403a019, 0x6b202c00f107003440fa061028013003e019, 0x4a015006801a80b4052019, 0x1c80d4052019, 0x1c80dc052019, 0x2080e4052019, 0x19ba12e04601c00980430160080019, 0x308164092019, 0x3081640aa019, 0x3c81840b2019, 0x1a9acdd00e803c01c, 0xcdd021803c01c, 0xcdd663413801c, 0x37ae06102a80d405a01d, 0x30817409a01d, 0x3081740aa01d, 0x13a01d, 0x3535a3f05d027807401e, 0xcdd663413c01e, 0x17c07e01f, 0x30817c09e01f, 0x30817c0ae01f, 0x8741fe0f106181840be01f, 0xb0038010006102f01540a0020, 0xb003800c205e02e01600a0020, 0xb003800fe06102e01600a0020, 0xb003800fa06102f01600a0020, 0x1a9acdd0184074021, 0xd2066343500e805c02c015a0a204400d0050022, 0x186023, 0x19e8054028810c028, 0x6a01d00b80548298110028, 0x2000fd07c83a01b00b505682a4110028, 0x6a01d00b80548298148028, 0x4b2028, 0x1c80dc06a029, 0x1e00c30348124074029, 0x36cc0c30348124074029, 0x1b66cf466e82900ea04301a80c2058027812408e029, 0x9702000ff078834019a0c305682a40e0029, 0x7482a414a029, 0xd0a679c3580bc055029011802c, 0xd0a679c15802c, 0x4ba02c, 0x1bd708003f41f20e806c03541860b805000e806a02d, 0x7682b414a02d, 0x97015a02d, 0xd0a679c15c02e, 0xa804c8258124033819802e, 0x6202f, 0x7782bc14e02f, 0xdebe6e813008602c0140070030, 0x82031, 0xcf4030c150031, 0x69034262480e004001c00c105c0280080034, 0x30c168034, 0xd20684c168034, 0x4ca034, 0x34800ff06082fc138036, 0xd20684c16c036, 0xd4d690016c036, 0x4a01860a803801a0074038, 0x2a012e03800f2039, 0xe004001c00c306082e015a07902c014008003a, 0xd4d07002000bc05c028008003a, 0x6a684901c008003f41c00c105c028008003a, 0x7381fe0d0061823809c03a, 0xd8507381dc0de065031809c03a, 0xd85033809c03a, 0x6181c00c003a, 0x40a07e03e01c80d403a, 0xdb3830c0e003a, 0xd4d66ec17403a, 0xd4d690417403a, 0x38418603a, 0x2040fa03d, 0x60010207e03e01e00e0040, 0x1bd607c83c81e20e006c03241860c105c02800e0040, 0x37261c008003e01820b705a82800f0040, 0x1b930e003c41820bc05c02800f0040, 0xd4d030010c040, 0x7002000c105a8274132040, 0x2480e004001c00c105c0274132040, 0x7f83e41d00d806082dc140040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0x8802000d8068032418c0c406082f0170040, 0x4081fc0c2041, 0xf006182040c2041, 0x1bd606182040c2041, 0x1b9307c02040c2041, 0x6f5b7260e60720380102041, 0x6a68190048, 0x1840a2049, 0x3081640aa049, 0x3c81840b2049, 0xe603fc1f20f106c033c19a0c304e81c009c04c, 0x8003c41dc0cd06182b40e004c, 0x12c04001e20e806182b40e004c, 0x2000ff07883b019e0cd06182c00e004c, 0xe603701a00cd065031011804c, 0x66e84420d006182f413c04c, 0x8841b80d0066830c13c04c, 0x3980ec068030c15a04c, 0x358c1cc078830c15a04c, 0x6b183980ec06e032818804c, 0x6b1819804c, 0x1840a204d, 0x3081740aa04d, 0x3e81840ba04d, 0x97019a04d, 0x7c41fe0ee068033c18c09c049023811404e, 0x88439c0ee06f035c1a00cf063028812404e, 0x7381ae0d0067830c13e04e, 0x7381bc0d0067830c13e04e, 0x358c1ce078830c15e04e, 0x6b1839c0ff078837818604e, 0x6b1819c04e, 0xfc078038018607003081780b0050, 0x7f8360186051, 0x1a2051, 0x6c281a8054, 0x3c81840b2055, 0x6c281ac056, 0xc304c01840b2057, 0x510218100058, 0x1b2059, 0x2040fa05d, 0x1ba05d, 0x1be05f, 0x4081fc0f2061, 0x1f00f006182040fa061, 0x1bd6dc983e0102061, 0xff06182e015e061, 0x1d2069, 0x18606b, 0x2040fa06d, 0x1de06f, 0x6d941f00f207801e00e4070, 0x3fc1e00e607201f00e4070, 0x3781b6507903c00e4070, 0x1bd607903c010c070, 0x22c07f83e41e20e806c0340170070, 0x38210007f83e41e20ec0740360170070, 0x8b02000f207883a81d00df06e8340174070, 0x10007f83c41d00d806b8324186070, 0x9702000f10770324186070, 0x7c02000ff07883a019e070, 0x1bd6dc987c01f20f107603a01a0070, 0x7c02000f107603a01a0070, 0x7c02000f107703a01a0070, 0x7c02000f107703b01d0070, 0x36ca0fe07e03c81e0070, 0x542070, 0x6d98186073, 0x1b9307c01f80f8078, 0x36ca0fe07a835416a078, 0x1b9308083c4182078, 0x36ca0fe07e03e01e4078, 0xde06e4c1f0078, 0x1f2079, 0xdeb6e4c0fc07c, 0x1fa07d, 0xdeb6e4c1fc07e, 0x6f041fc07e, 0x1fe07f, 0x202081, 0x11083d01b80d806a8288114086, 0x32c0b604f026012e086, 0x21d06f03601ae0d20630278130086, 0x34c0e605b02b814e086, 0x353422107f03f0174086, 0xdc967a01d4086, 0x186087, 0x88c1a00b00500238118088, 0x3900d80680324186088, 0x11e089, 0x2a4132089, 0x324132089, 0x142089, 0x1a2089, 0x18608b, 0x27412a08d, 0x2f413a08d, 0x33415a08d, 0x186093, 0x3a80fd06c0354186094, 0x19406a02d0138095, 0x6a82d413a095, 0x7581ec0d806b834818c096, 0x6b827c132097, 0x6b82dc132097, 0x492098, 0xcdd6634142099, 0x3900f106c0324186099, 0xcdd663413c09c, 0x3b80fc070037419809c, 0x13e09d, 0x6082f415a09d, 0x6082f416a09d, 0x7e830417a09d, 0x37417a09d, 0x7f830417e09f, 0x39c0ff078833c18609f, 0x6f835c19e09f, 0x30c1820a1, 0x1a20a1, 0x1860a3, 0x7a01e00e907303901900a8, 0x4b20a8, 0x15007c02000fd078832415a0a9, 0x3c41620a9, 0x3900f906c03241860a9, 0x1c807883241860a9, 0x7883a41920a9, 0x7c83c41d20a9, 0x6a815c0ab, 0x3d80fc07683901980ac, 0x4ba0ac, 0x3c41620ad, 0x6082f416a0ad, 0x7e830417a0ad, 0x7883b419a0ad, 0x7e83b419a0ad, 0x7e83c41da0ad, 0x3dc0fe07783981a20ae, 0x4ca0b4, 0x7e830417a0b5, 0x3ec0fe07c03dc1cc0b6, 0x7f830417e0b7, 0x12c83fc1f20f106c03241860b8, 0x10007f83e41d00de06c035c1860b8, 0x7e01fe0f907783a01b00b8, 0x7e02000f907b03a01b00b8, 0x1860bb, 0x10007e83d01d80d806a83341860bc, 0x3f41ba0bd, 0x3f41da0bd, 0x3f41ea0bd, 0x3fc1be0bf, 0x3fc1de0bf, 0x18a0c3, 0x18e0c3, 0x3900f907883601920c3, 0x54025c0e403c41920c3, 0x1960c3, 0x7581fe0f906c035c19e0c3, 0x1a60c3, 0x8841f80f806e03601aa0c3, 0x44210107f03601aa0c3, 0x8741fc0f806f03601ae0c3, 0x7581fe0f906f03601ae0c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1e60c3, 0x33180c3, 0x33cc0c3, 0x35ea0c3, 0x36160c3, 0x36c80c3, 0x3900e806c032418c0c4, 0x7501e80dc06c03541a40c4, 0x7581ec0de06c035c1a40c6, 0x34419e0c9, 0x3c41a20c9, 0x7c83c41d20c9, 0x34419e0cd, 0x3c41a20cd, 0xa803e010007e83c41d00cd, 0x3c41a20cf, 0x7f83c41de0cf, 0x7e83e41ea0d5, 0x7f83e41ee0d7, 0x3f41da0dd, 0x3fc1ee0df, 0x4041fe0df, 0x3f41ea0ed, 0x4041fe0f7, 0x1fe0fd, 0x37ae119, 0x428129, 0x37ae129, 0x37ae12d, 0x37ae12f, 0x41a149, 0x422149, 0x42a149, 0x37ae149, 0x37ae14f, 0x41a153, 0x41a155, 0x418161, 0x420161, 0x37ae161, 0x408181, 0x442195, 0x43a197, 0x440199, 0x462199, 0x4521a7, 0x4521a9, 0x4521ab, 0x4521ad, 0x4381c1, 0x4401c1, 0x4501c1, 0x4621c1, 0x4381c9, 0x4401c9, 0x4441c9, 0x4521c9, 0x45a1c9, 0x4601c9, 0x4381cd, 0x4421cd, 0x4521cd, 0x45a1cd, 0x4401cf, 0x4521cf, 0x4421d5, 0x4501d5, 0x43a1d7, 0x4401d7, 0x4501d7, 0x4421dd, 0x4521e9, 0x4421ed, 0x4521ef, 0x4461f1, 0x4521f1, 0x43a1f7, 0x4601f9, 0xa804b8258, 0x353598f, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3615ac7, 0x35e9ac9, 0x37adbc1, 0x1f20c305c01c00b203a, 0x30c17009903801640ae03a, 0x1c807c030c13207203801840b2019, 0x11083541860b804c81c00b203a, 0x6a830c17009f04c81c00b203a]
def ts : List Step := [⟨0x3541860b804c81c00b203a,54,0x528061004e0098021818d001a00840c4010c00ba034405e017f0122023c0338103011c038c072001b005c062c0b8016702b806300988132026c060c0c0813301bc06080c2007b01be04c0065804d00ee01e808e0185030c033003c80b0031202b40c50135⟩, ⟨0x1bd715009203980f106182d815005501d00d405a008,21,0x400000268005010c00aa05fc028010301be040403d018203080530037007b030a061809a811c⟩, ⟨0xde0888c43a0f107003601ae0c906182a414008c04401c00c205501b808003e016,14,0x6c00490186012005480d6004600a00700108020a04ec0ac0188⟩, ⟨0x1860b804c81c00b203a,64,0xba05fc0c78103032001b802180e801e203c003500ed005a00a8017802c02ba05b40ad001902d005ac0b30167031003d007200d10178023801800ac012000e8055818e015a06280798131026404d80c18181026603780c1018400f6037c098007c0196013403b807a023806140c30135019801e40580189⟩, ⟨0x10e83e01b00d706182d813c098,12,0x28a045807780db01b4037c0920129025e05d00ad817d⟩, ⟨0xa804421f007e83c41b00d5064830c15a0a9,3,0x4ac0820149⟩, ⟨0x3e01e20d806b83541920c304c01c007402c,34,0x6d814601ee030c07b00dd0254064c050009a02f605dc0b6810802d005980b38103024c05fc02e005d01be04900948133030801ec0c28186026a047003e00cb⟩, ⟨0x3ac10107f83601ae0c3,5,0x139028c05200920129⟩, ⟨0x7241fe0f806c035c1920c303c01c0074019,39,0x20007f806d00d2020801b0035006e014003781080170030c0ca8101030204cc05e00cc00f204c409b014c0310034406f0182030801ec0c28186026a047006f813002e805980b2816b⟩, ⟨0x38010007c03a41920c303c01c0074019,33,0x8001fe01b40348082006c00d401b805000de042005c0101030204cc05e00cc00f204c409b014c0310034406f0182030801ec0c28186026a047006f8130⟩, ⟨0x7241f00d806b83541920c303c01c0074019,27,0x3640a380c2018e065c096012b01a006580bd816502d405a00b5816602ce037c07381010260047009d80bc019801e40988136⟩, ⟨0x132096049021d0ea04001fc0f806c035c1aa0c305e02d415a07803800e8018008,34,0x8806200ec03f807a811d01dc044807600ce0258034009900cb009a01dc03d00bc019801e409881360310034406f0182030801ec0c28186026a047006f8130⟩, ⟨0xc305c01c00b203a,77,0x1100c201d005b8199004002680b8816d02e405880b2008801000438067806d010401a40358036006e00d003780e501c404300280103017003840930107026e06600ca014c031004ec06880bc01560238056803b007400e4057001a005603c80c881890160048c0808124026204d80c0813301bc06080c2007b01be04c0065804d00ee01e808e0185030c04d40660079⟩, ⟨0x6f5f3741c107f83c418606102f80bc05a020,11,0x4400f80a6009005c40b10164030c04d400c80b3⟩, ⟨0x3fc1f00f106182e0130078030817c0b003a,40,0xd8003007c008700d002040cd810c00ba00e001580f2009e060400e807c009a036003080b70266052800c80b600f403fc041008c01bc06080c2007b023804c0057810101be06140c30135⟩, ⟨0x7001fe0f8078830c17007803081600a003a,56,0x12c0270019816c004001700180048001e03a407c008401f6010c07a80fc010e020409181270264061c09a0183030203600318061016e04cc00c80ff01040230058819c0098033406b8158016c02bc08080de0304061003d80df026001f0026807a023806140c30135⟩, ⟨0x1fe0f8078830c17007803081600a003a,41,0x3000200f4053009a00b801200b8816d033605880b20163033a02cc02600cd030001f002680d700c6018405b813302b0006405b00af020203780c1018400f6037c098007a023806140c30135⟩, ⟨0xdeb87041e20c3038016007402c,26,0xa0057011c015004d012602fe017002e8133030801ec065807902a4006403d011c030a061809a807702da058c0b48164⟩, ⟨0x3820ff07c03c41b00c3038016007402f,35,0x3dc04c013e007c0270020809e015604a8059004a0336067c0b1813200f8013403d01490152056005b0077015e040406f0182030801ec0c28186026a047006f8130⟩, ⟨0x7f83e01e20d806182e00e003a,50,0x9805701060238032805401ea0310038017f01f8048808b805c0218021c03881a0033c03fc04100190298023005b013200f403780c1013000f8032c03c80d8015e066806f81010152018c03080b700ee061003d8185030c04d408e0133⟩, ⟨0x12c85201fe0f106c030c17009d038013007400d,19,0x248053802202de015c060008e021204600818054030a01e40cd01a1027c02700c30135⟩, ⟨0x37ae0ff07883601860b804e81c007402d,51,0x24028002500ec012008480b8017602540b600940126044004d010d021805fc0d1000001380014010000d004c00f002101820196013406c00af0334037c08080a900c6018405b818400f604cc0d0815202a6006403d011c030a061809a8077⟩, ⟨0x1bd707f83c41b00c305c01c007402d,53,0xb015a0238094013c017005d80628171014203f40a08140014e00a0008800d003c03d401f01a30032054807380eb024804c009900b9005200740c1004d00f401e406c00af0334037c08080a900c6018405b8077030801ec0c28186026a047009981a1⟩, ⟨0x1c007f83c41b00c305c01c007402d,59,0x2c0a880ad02960464009810900aa015c081805402fe01a808600f901f0005c07a806e011c048407e011700fe021c04080ff0104022c0d20131026402e40c081330052007403d00de0304061003d8185030c04d408e013000f8032c03c80d8015e066806f8101016e01dc06901a1⟩, ⟨0x38010007f83c41860b805681e008003a,19,0x3d407e00f8010e020407f8082026401e806f0182030801ec0c28186026a047006f8130⟩, ⟨0xe003fc1e20d806182e00e003a,40,0xb204f804e001402a402340d30057011c006008c010300a805fc02e005d034a04b8097813300f403780c1018400f606140c30135023804c003e00cb00f20360057819a01be040406901a1⟩, ⟨0x7f83c41b00c305c01c007402c,51,0x2b4009014300ec046c062810900ae027c081805401a602680bf819f00b8017409980de026001f0065804d00ee01e803c80d8015e066806f810101ae05b40b1817c02fc059400e0182030801ec08e008e024a05a40b201a7034206140c30135⟩, ⟨0x7382920ff078838018607d03081600a00490178080018008,9,0xb3014c01300080157029e05400c30135⟩, ⟨0x7f83c41b00c305c02b40e003a,55,0x14c06e005f00a002140608057017000500d48020013404bc03e004d00f401e406c00a900c202dc099816d02c605780af817100380238092816902c8069c0d080d301bc06080c2007b023804c006b80ff0104022c0d201a8015e0668080807701be06140c30135⟩, ⟨0x3fc1e20d806182e00e003a,26,0x9f00c8021604680608109020605fc08601aa02fc05f00bc816502c8058c0d381a1025c032c06c00af0334037c0808149⟩, ⟨0xdeb83fc1f20d806182b8158070036017c07803a,45,0x171014405d80ba80bb025004f401200ad014e011402380460138007c0100008000e0008000000600a805fc02e010c01d6040409200cb009a02a4030818400f604cc0a6814e003201e808e0185030c04d403b80b3⟩, ⟨0x12e08a41fe0d806182e00e003a,68,0x12e016c051813d02ea0168053812d023203a802c00ad01380054005801400ac0238083010300a801800bf8130026602e4014801d0304061003d80cb01b0054800c807a023806140c30135016606b005d007d016a02f409780cc00f204b8057810101500524054819a00f802fc0d5813101be05a40b081710214058005b8077⟩, ⟨0x45210007f83e41e00d806182e015006102f813808003a,32,0x148011009d0047020402b408d012d02fc05d00b28162010e048803a80a7025c0490093812f026401e808e00b301fe020806f8185030c04d40b88178⟩, ⟨0x1bd7cdd01840be04f01780b4040008,3,0x7c0230011⟩, ⟨0x8a41fe0d806182e00e003a,63,0x2c05c00ad023404b40bf017402ca05880470087020c04880d70075035e01740d6817102d204900938130017200a400e8182009a036003080b7030801ec0998152003202fc098807a023802d405e812f019801e409700b301500524054807c01fe020804501ab015e0668080807701be06140c30135⟩, ⟨0x1fe0d806182e00e003a,39,0x3d407e00f8010e02180b201b0035803fc05d007d016a020805400bd011402fc0d580a9016e0524097012f026204c803d011c030a061809a807c00ee033003c80d8015e066806f8101⟩, ⟨0x37ae22808003f41b00c305c018408003a,29,0x3f015600f8035013800b8047807d01150240043c043017302c8048c0948132030204cc03d018400f6047007f808201be06140c30135⟩, ⟨0x37ae1cc0e004001fa0c305c018408003a,30,0x200031013600f8035005c023c03e808a811f021e00c004300730246049c0990181026601e80c2007b023801f007f808201be06140c30135⟩, ⟨0x9644421ce0e403c01b00c303f81c00b003a,46,0x4c00a3027a029c04e0058015a02c800a00150016012c02b008f011c04180818054026002e4014801d0304061003d807c009a05480ac0019017e01e808e0185030c04d405e00b4015e037c0808077019801e40988136⟩, ⟨0x3980fd06e030c15a04c,7,0x44404d809c0246049c0c30135⟩, ⟨0x4421cc0b003f41f20e006e03601860ad03f81840b0020,11,0x50806c80ab013c012c04e81b501be039c0808135⟩, ⟨0x2210e605801fa0f907003601860ad03f81840b0020,7,0x26404e80aa0096051005901b6⟩, ⟨0x1e00d806182e00e003a,37,0x1b7021805fc0da0163036605c40b70169036402f005a00d602b0032804500be017e04c409b007c0196013403b807a023806140c30135019801e406c00af0334037c08081b1⟩, ⟨0x8843980fd07c83601860b805681fc0e003a,51,0x1d800b01400192031805c017e02f8005000b816502c80238039007f02aa05500a7810f01fe05600ab0082036e022409881360052007406f0182030801ec098007c009a01dc03d011c030a01e406c00af0334037c0808112013406e00c30135⟩, ⟨0x8a41fa0f906c030c1700ad03f01c009a03a,71,0xc801e80ab001c00c002f002000c4045002e806400ec0148028804e02fe044c0a0010001cc014002a00c9018e04fc02b80b800280238092817c02f4057c0b4812f0264013c065804d01b0043408901b802a4006406a81b101bc06080c2007b026001e808e0185030c04d403b806600fc056403c00b9019801e406900af0334037c08080d4⟩]
def os : List (Nat × Nat) := [(398,0x3541860b804c81c00b203a), (399,0x1bd715009203980f106182d815005501d00d405a008), (400,0xde0888c43a0f107003601ae0c906182a414008c04401c00c205501b808003e016), (401,0x1860b804c81c00b203a), (402,0x10e83e01b00d706182d813c098), (403,0xa804421f007e83c41b00d5064830c15a0a9), (404,0x3e01e20d806b83541920c304c01c007402c), (405,0x3ac10107f83601ae0c3), (406,0x7241fe0f806c035c1920c303c01c0074019), (407,0x38010007c03a41920c303c01c0074019), (408,0x7241f00d806b83541920c303c01c0074019), (409,0x132096049021d0ea04001fc0f806c035c1aa0c305e02d415a07803800e8018008), (410,0xc305c01c00b203a), (411,0x6f5f3741c107f83c418606102f80bc05a020), (412,0x3fc1f00f106182e0130078030817c0b003a), (413,0x7001fe0f8078830c17007803081600a003a), (414,0x1fe0f8078830c17007803081600a003a), (415,0xdeb87041e20c3038016007402c), (416,0x3820ff07c03c41b00c3038016007402f), (417,0x7f83e01e20d806182e00e003a), (418,0x12c85201fe0f106c030c17009d038013007400d), (419,0x37ae0ff07883601860b804e81c007402d), (420,0x1bd707f83c41b00c305c01c007402d), (421,0x1c007f83c41b00c305c01c007402d), (422,0x38010007f83c41860b805681e008003a), (423,0xe003fc1e20d806182e00e003a), (424,0x7f83c41b00c305c01c007402c), (425,0x7382920ff078838018607d03081600a00490178080018008), (426,0x7f83c41b00c305c02b40e003a), (427,0x3fc1e20d806182e00e003a), (428,0xdeb83fc1f20d806182b8158070036017c07803a), (429,0x12e08a41fe0d806182e00e003a), (430,0x45210007f83e41e00d806182e015006102f813808003a), (431,0x1bd7cdd01840be04f01780b4040008), (432,0x8a41fe0d806182e00e003a), (433,0x1fe0d806182e00e003a), (434,0x37ae22808003f41b00c305c018408003a), (435,0x37ae1cc0e004001fa0c305c018408003a), (436,0x9644421ce0e403c01b00c303f81c00b003a), (437,0x3980fd06e030c15a04c), (438,0x4421cc0b003f41f20e006e03601860ad03f81840b0020), (439,0x2210e605801fa0f907003601860ad03f81840b0020), (440,0x1e00d806182e00e003a), (441,0x8843980fd07c83601860b805681fc0e003a), (442,0x8a41fa0f906c030c1700ad03f01c009a03a)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 398 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x37f1bc0dae6d33591ab4d3c68e31a18c4c5a62b30297c4be05ec2f29728b865ba2c114ac8fe46d21f10ec85a41c2068fe47e83f11f30f8872836e1b60da46c83561a20c7c6383051798b4851e28d1430a084f026b133093847e22910a05b012206a02e8090028010 else (if page<2 then 0x711b885bdcd5b6acb561a8cd3a691b479a3ad1c67eb3f19decec64831c58dcc6c615309984abc05d3ae7570ab7b5afad756b4b0b5822a85524a8c536a8ad4469dd4dea6f131e9594a5a4c525c9104202004fb47bd3dd9ee8f707663b19d84eb874139c9cbce4671b else 0x99a4ca664d3249914c5e6172f2930c96649d2498cdc64631f1838b2c55a2a513e89bc4562270c184c4246121088843c2120ed045812c08e03f014805bfd9feafee7f6bf55f6efb57da3e39eacf4f7a33cf5d82ea37503a7dd36e787313985cb8e3f71f38b5c54e29)) else (if page<5 then (if page<4 then 0xbaa5cc2e5f72cb87dc3ae17708b7edbeade56deb59da7ece7670b31d8eac6d616b0556fab635a9aca5606ae9573ab955aaaaf51ea7fd20e8ef474a2fd16a8a943da1c50de86d432a17508683d418a08d0368033ed9e2cef67733b19d7ceba74939b9cd4e4271f38d else 0xcd3e67b33598ccbf65eb2b3935c9964c726192fc9764b725992bc9564a7251927c92e493247922c90647f23d91ac8ce3fb1fb8f5c7a63cf1d58dcc5e62df1598abc50e26311987fc2de1530a184fc25610b07f83ec1de0d705d826c0c605effd7fcbfc5fcef1f75a) else (if page<6 then 0xe08700f7f1befdf76fa77c3bddde4ef0377dbbdddd6ee375dbacdd4eea374dba5dcf6e77739b9bdcd6e67719b8adc46e1f6bbb57da8ed2f683b3dd9b6cc7655afbd7c6bdf5afad1d67eaf3575ab9d5c69f34eba68d336957485a3ed1567c73e19eccee674f3699ad else 0x38e3c70e34718b8c3c41e1a70cf863c2ee16f0b3857c26))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 7234 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 9, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 7234 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 393) : 0 ≤ seedRef (i) ∧ seedRef (i) < 7234 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 7234) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg393 : ∀ k : Fin 5, 7234 ≤ seedRef (393+k.val) ∧ seedRef (393+k.val) < 7282 ∧ seedMask (393+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (393+k.val)-7234) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 393 ≤ i) (hi : i < 398) : 7234 ≤ seedRef (i) ∧ seedRef (i) < 7282 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-7234) := by
  have h := origin1Pg393 ⟨i-393,by omega⟩
  rw [show 393+(i-393)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 7234 ≤ i) (hi : i < 7282) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (i-7234) := by
  simpa only [show 7234+(i-7234)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt1 (i-7234) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7282, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State1) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs393 : i < 393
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
theorem osLen : os.length = 45 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 45, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<45) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<45) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State2]
  by_cases h : i<7282
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7282 < 45 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7282) hj
    change Sat f (wantedMask (i-7282))
    rw [q]
    exact outGood f good _ hj
