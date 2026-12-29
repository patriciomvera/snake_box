import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0xa3009002800c004, 0x198e009002800c004, 0x65023805c014004, 0xdeb89700a002d0100038010005, 0x1bd6d4d046017009804301600a00490148080010005, 0x11401a005, 0x11402a005, 0x5200ca06102480a4032005, 0x11404a005, 0x2a812408a005, 0x29006802b8134092005, 0x29006802c0134092005, 0x5200d006502c0140092005, 0x2900680308154092005, 0xd6305201a20680338160092005, 0x7203501980c8056027011c044006, 0xdeb6b181e20b8058026010c06102480a4010007, 0x11c01e007, 0x11c02e007, 0x11c04e007, 0x27812408e007, 0x2b812408e007, 0x33812408e007, 0xa703380dc05e02b814009e007, 0x36cd9e80a403a810c06a03401840ae04901d0048014008, 0x331c14803401840b004900b8054014008, 0xdeb81c40c202d0100038018008, 0x6f5c0a00300100038018008, 0x8c016007002000c8058028008, 0x8c02600b00380100064028008, 0x8c02600b0038010006402c008, 0xdebe6e813008602c01400920380148080032008, 0x1bd707c03c01cc0e403c01c40c806102c0124052008, 0x5200ae0550278124088008, 0x5200d00580280124088008, 0x5200d006102c012408c008, 0x5200ae0550278134092008, 0x5200d005802a8134092008, 0x5200d006502c0134092008, 0x5200d006102b813c092008, 0xd4d05200d005702a8140092008, 0x35359e607002000d006102b8154092008, 0x5200d0067030815c092008, 0xdeb83c01000710338160092008, 0x198e0248048014009, 0x29006803281600ae05002480a402400a, 0x14803401940c2057024811c02400a, 0x361400b, 0x4b015803c01680a804800c, 0x4b015806c01e00b404800c, 0x353412c05601ac04800c, 0xcdd00b403c00d, 0x5681b405a00d, 0x11a00d, 0x6f5c0fe06101b807c02c00e, 0x4b80dc03e01780a804c00e, 0x342412e05701ac04c00e, 0x5801c0080030816003e00f, 0x13c05e00f, 0x3614013, 0x6f5c0b8035016808003a014, 0x37ae07d03080b403a014, 0x12a015, 0x12e017, 0x33cc22d06c03541a00b80580230110018, 0xcc02e014009904b0250110018, 0xcc03601700a004c8250110018, 0xcc03601700a004c8258110018, 0x19bacc686601ae0d505c0264110018, 0x6a68130018, 0x492018, 0x37ae05c01a80b403a019, 0xd4d050018003e01e00dc040019, 0x3e414605702480e4040019, 0x37ac0a302b8124040019, 0x1c80d4052019, 0x1c80dc052019, 0x2080e4052019, 0x3c80e4052019, 0x1bd605180e4052019, 0x3c80e406a019, 0x3c80e406e019, 0x1b67d4d07002000ff04c81e4072019, 0x308164092019, 0x5801c007903881840b8019, 0x920132019, 0xcdd663413801c, 0x1e80d405a01d, 0xcdd663413c01e, 0x17c07e01f, 0x3f81840be01f, 0x679813801f, 0x16007001e40e206102e0140092020, 0xb003800c205c02b815409e020, 0xb0038010006102f01540a0020, 0xb0038010006102e01600a0020, 0xb003800fa06102f01600a0020, 0xb0038010006102f01600a0020, 0x1a9acdd0184074021, 0x4c02180c2021, 0xcdd02180c2021, 0x3f01f00e406a0330190074022, 0x41a07203501980c8022, 0x42207203501980c8022, 0x3534023, 0x19408a025, 0x19e608003a01820b8056828c080028, 0x6a01700a90530290110028, 0x4b2028, 0xdeb04041820b8051810005a029, 0x5480e4062029, 0x3c80e406a029, 0x3c80e406e029, 0x3c8104072029, 0x5481a4072029, 0x25c07001e4072029, 0x6f5f6140b8054826010c0650308124074029, 0x6f5f6140f106402e01520980430184074029, 0x290067030815c092029, 0xdeb6c281e00980430184092029, 0x36cc0a303501a4092029, 0x3881a4092029, 0xf005181a4092029, 0x960152029, 0x72033019005c02b, 0xd602b, 0xcdd096014602c, 0x6a6815802c, 0x4ba02c, 0x97006202d, 0x5c010007103701a009a02d, 0x3e81c40da02d, 0x6b81dc0af055029811c02e, 0x92415e02f, 0x10007103581a0092030, 0x2580b803c010007103401940a0030, 0xb802000e206e03601a00a0030, 0xa800e2031, 0x7e83e41820b50518280080034, 0x68f81f80f806082f81780b80518280080034, 0xda030416a0b205682a4128034, 0x1b405c02d41640ad0520274132034, 0x347c1b406a83041700b20568290132034, 0xd4d6900168034, 0x3c80e406e035, 0xd4d690016c036, 0x5e0100079032816008a038, 0xdeb82000f206702c0140092038, 0x6f5c0f20710338184092038, 0x1bd7db383c00f207103401600a0038, 0x2f007903981a00b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0xd4d67982800c005a02b0100038, 0x35341f40ea07002000f807203601aa0cd06203041700a904c823c08003a, 0xdb367a01d408603501980c803a, 0x41807e03e01c80d403a, 0x1a3f07c028c0f003a, 0x6a6b37603a, 0x6a6b47e03a, 0x198d0e004001820b8056828008003b, 0x19bb07501980c803b, 0x1a9acdd81980c803b, 0xd603b, 0xdb283c00e003b, 0xe603b, 0xdc983e00f003b, 0xfa03b, 0xfe03b, 0x66e810c03b, 0x1b64d4d67a010c03b, 0x6f5810c03b, 0x1b9308083c418203b, 0x36ce03b, 0x17a03d, 0x17e03f, 0x1b930e003c41820bc05c02800f0040, 0xd4d030010c040, 0x7002000c105f02e0140040, 0x19e60d483f01e20c105c02b4146040, 0x1fe0f906082dc146040, 0x6a68180040, 0x4081e40c2041, 0x1b9307c02040c2041, 0x960182041, 0x328154092045, 0x1b40ca045, 0x18a045, 0x33813c092047, 0x1bc0ce047, 0x1dc0ce047, 0x18e047, 0x6a68190048, 0x1840a2049, 0x3c81840b2049, 0x6f5c1e0079038819c0c2049, 0x5e010007903981a00c2049, 0x3881a40ca049, 0x3c81a40ca049, 0x3881a40ce049, 0x3c81a40ce049, 0x3c81c40d2049, 0x2c4152049, 0x8c01dc0ec06f037019e0cd063031009c04c, 0xe603b01b80d0066831011804c, 0x4420fd06a034019a0c805802b414604c, 0x7301e20dc066831015a04c, 0x6b1819804c, 0xd85663419c04e, 0x6b1819c04e, 0x30817c0ae04f, 0xf003881ac0d0050, 0x5c01e008003881b00d0050, 0x12c05c01e007d03c81c40d0050, 0x1b0a06c82640ac054, 0x6c281a8054, 0x3e81840ba055, 0x1aa055, 0xdeb035810c056, 0x6c281ac056, 0x600218100058, 0x1b2059, 0x1f40ea05d, 0x1ba05d, 0x1fc0de05f, 0x1be05f, 0xa802e007903881b80d0061, 0x7803981c808103c81c80e0061, 0x4081fc0e2061, 0x1b9307c02040e2061, 0x1bd6dc982040e2061, 0x4081f40f2061, 0x1bd6dc983e0102061, 0x7002000e106082f8170061, 0x9601c2061, 0x1b6605181a80cc064, 0x1e00e607201c00cc064, 0x6cd81c8064, 0x366e0f807301e00d4066, 0xd6067, 0x1d2069, 0x1b6407503981c806a, 0xde06b, 0xfa06b, 0xfe06b, 0xdc983f81f806b, 0x37ac06b, 0x1da06d, 0x1de06f, 0x6d941e40f003f01f00e4070, 0x1f00f007303900f0070, 0xdeb03c010c070, 0x7c02000ff07883a019e070, 0x7c02000f107703a01a0070, 0x542070, 0xdb381f80f8072, 0x1b9307c01f80f8078, 0x1b9307e03e00f8078, 0x1b9308083c4182078, 0x1bd607c03981c8078, 0x6d9c1f0078, 0xdeb03f8146079, 0xdeb6e4c0fc07c, 0xde06e4c1f807c, 0x1fe07f, 0x202081, 0xcc60248114086, 0x6a68144086, 0x6a681ca086, 0x6a681ce086, 0x6a681d6086, 0x1a9a11083f81f8086, 0x3724086, 0x8b41a00b00500238118088, 0x2a012c088c1a00cd054828011c088, 0xcc03601700a004c8258128088, 0x19806b83541700b5050026412c088, 0xd403a01700b00548298148088, 0x2a4132089, 0x353408b, 0x88c1b80bc050027412808c, 0x33413a08d, 0x33415a08d, 0x88c1bc0be050027c12c08e, 0x33c13e08f, 0x33c15e08f, 0x3534093, 0x8b41e80f206e0354188094, 0x5a8274132095, 0x6a8274132095, 0x6c8354132095, 0x4500fe07c03981bc0d806b831816c096, 0x8c01ec0f206f035c18c096, 0x5b827c132097, 0x6b827c132097, 0x6b82dc132097, 0x6c835c132097, 0x2fc13e097, 0x6d81fe0b805b828c13e099, 0xd4d66e8142099, 0xfd07c8364146099, 0x7083641aa099, 0x7c83641aa099, 0x7083641ae099, 0x7c83641ae099, 0x7c83841b2099, 0xcdd663413c09c, 0x679813c09c, 0x6082f416a09d, 0x6e835419a09d, 0x7d81f00f7073030417e09f, 0x6f835c19e09f, 0x12487001fa0f106082e016a0a0, 0xd4d03041460a1, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x19e612c087438010006082e015a0a3, 0x35c0f106782f815e0a3, 0x1660a3, 0x1e60a3, 0x6f5b47e0a3, 0xd603c419a0c105a82b41540a9, 0x7c83c41d20a9, 0x4ba0ac, 0x6082f416a0ad, 0x7883bc19e0af, 0x3e80fc07c03d41c80b4, 0x19bacc6892438010007e83041700b7, 0x7f830417e0b7, 0x3f41da0bd, 0x1b6708083c81e20c1, 0x8083f41e20c1, 0x3c41a20cd, 0x7e83741aa0cd, 0x3c41a20cf, 0x7f83c41de0cf, 0x7c83641ae0d5, 0x23007f03f01e40ea, 0x5420f0, 0x8083fc1f20f1, 0xdb383f81f80f2, 0xdeb6e4c1fc0fc, 0x1fe0fd, 0x420119, 0x42a119, 0x37ae119, 0x37ae12d, 0x37ae12f, 0x37ae141, 0x422149, 0x42a149, 0x37ae149, 0x37ae14f, 0x420161, 0x37ae161, 0x37ae171, 0x428179, 0x37ae179, 0x45a199, 0x4381a9, 0x4401a9, 0x4441a9, 0x4521a9, 0x4581a9, 0x4621a9, 0x4461ad, 0x43a1af, 0x4421b5, 0x4441b5, 0x4501b5, 0x4581b5, 0x4441b7, 0x4461c1, 0x4421cd, 0x4421d5, 0x4461f1, 0x4421f5, 0x43a1f7, 0x9704b0248, 0xa804b8258, 0x542259, 0x353598f, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3535a41, 0x358da9b, 0x3615ac7, 0x37adb67, 0x37adbc1, 0x6c2b37598d0cc02e01320880308164092018, 0x331c14807501a00c205502480ec02400a, 0x4200e004001f40f20680308124070019, 0x37adb93cc703e01cc0e405181840aa04901c00a402400a, 0x8a41f00f007303901900b805802a4146088, 0x6d9b31c14805181a80d006102a812402400a, 0xd8503601900b805482180c2029, 0x37afb3707c03981c006a03401980c806102c015c0a004701d00e0044020, 0x1bd7d850a801b20d506402c01320880430184070029, 0x37afb3707c03981c006a03401980c806102c01540a004501d00e0044020, 0x37afb0a12c83e01b20c805c02c01320880430184070029]
def ts : List Step := [⟨0x37afb0a06402e01520990430184070029,49,0xf8002e03f4000814d0012033c06900210048034007e015402f0043c0b50169022a01e403d00f00050036c098012c0326035c0c881160214047808b813a0276042c065002c005e00ec0bf00c1018006140c3017d00f6063c0b00161⟩, ⟨0x1bd7d8503201700a90430184070029,24,0xf002b40518019013c007800e801f00c601140ca010b005800bc01d817e018203000c2818601ba063c0ad0160⟩, ⟨0x3727b3707c03980f0066,4,0x20003d007980ee⟩, ⟨0x6f5f6140f806a83201700a904c82180c2029,47,0x5080c6816e02e205c804601440162023c039807100de0658067800a000003b400a802d00ec0358096812201b204400c2010c021a04f009f810b019403040118072032a00b0017803b02fc03000c2818601ba063c0b00116⟩, ⟨0x37afb0a07c03201700a904c82180c2029,59,0x59c0b98041011a048002d8033028802000478073009c01bc00d8180032c04a00978011002c04ac0c100ed01b60004031009e013e02e4014000d0314035c0cb811003080438086010d027404fc085806e004403040118072032a00b0017803b02fc03000c2818601ba063c0b00116⟩, ⟨0x1bd7d8503201700a904c82180c2029,18,0x1400db01ae04c00970198005800bc01d817e018203000c28186031e05800390195⟩, ⟨0xdeb83e01e00e607201e00c806102c0124052008,2,0x7d0020⟩, ⟨0x1bd7d8503e01900b805482180c2029,20,0x33401d403a00a602200430086802c018000bc01d817e01ba063c0270045033206140c30195⟩, ⟨0xdebec281900b805482180c2029,34,0x6b818e02a2055407a80db011402d0024819b027202c40478091009a012c0260063008a0664039019502c0044001d802f030805f80a0010b018006140c3018f⟩, ⟨0x37adb0a07c03641320860308124070029,39,0x37802f809702c405940af015f025a006006b80d6031804380c08183030800b0017803b02fc030406e80ab00c805fc03c00f6030e03a00830108020a040c086810c021606140c30110⟩, ⟨0x37adb0a07c03641700990430184092029,38,0xba80e902e801b4039812a00fe051009901450268022c0a48091011e01c4038006f033a055c08280dc020603a0088018402180434085011e022e03740a0810b025605fc0c28186⟩, ⟨0x37adb0a06c82e01520990430184092029,45,0x17802d403f008a80d10286017407d816201cc04240af002901b0063806d810702ac035c098012c025c04c40cf0116022004e809d80ca005800bc01d817e031001900bf807801ec061c0c001820282042c0c28186⟩, ⟨0x6c281900b805482180c2029,44,0x130040c07400be02a203ac06b8007004606380b2815e02b20560002000001b40040025004f00ee01140cf807800c803d80bf8187033803740c781100218042c08680ca005800bc01d817e018203000c28186⟩, ⟨0x6e4f61598d0cc03e017009904401840b2049,7,0x2780c480a600a603080c28186⟩, ⟨0x1bd7dc9eb1b31a258118088c3ec1cc0cc03e01e20e606c035c1aa0b8054828c132078034019c0c205802480e002400a,53,0x9901c803f809b00ce0200044808d812401be00f408e013700780158099008f02420450089803f0038033c00700060016034400000bc002c06100a0015a02ba02ec01100c1017e008c016017e02c0018803f012b0300060804e8044013c02980c28116⟩, ⟨0x37afb93d6366344b0230116888c3ec1f40e603e01e20e607203601ae0d505c02a414609903c01a00c205802480e002400a,56,0x9004d002c814700c0052805701000198047c08c0036023204d402c0133012204980938113007c00440a6801c0002033c001000c004c03b40cb01a2008806100a000ea02b405740b1811602ce008c05d8022005805f80b000c100c404ac04f01850300060804e80a6⟩, ⟨0x37afb93d8566344b0230116888c3ec1f40e603e01e20e607203601aa0b8054828c1320780340184092038,17,0xed032c00b801500db0346008c016002f007605f80c281860342059c08b0160⟩, ⟨0x6f5f6140f806c03541900b8054826410c079034019c0c2038,49,0x9a0140044809c8144019e02c40be000e001602d808480fe0000024c04a0016021801b00bb817902d205d40b5002301760088016002f007605f80b000c10342059c0b6006b0276068009d010b022c042808f0117022003000c28186⟩, ⟨0x1c007e03c81c80d406803301900c204901d00e0044019,4,0x316039c0328067⟩, ⟨0xdebeb1b37598d0d706601e20e006c035c1700aa053026411007903401980c806102c01240740380100064010007,32,0x108051808e80850070069801b0058012204980938113007c034400e00140022004c0090068030805680ae002302c002580b3012b00aa060804f8185⟩, ⟨0x6f5f6159ba12c073035c19807883601aa0b804c822010c07903401980c806102c0158092038,55,0xe803e000f000600c00190144019c037c02b804700ac023c0908114022600fc00e00cf000a0020003000b0000069c022012b00fc019005480680308042808f0117027604f008580ea02b4056c01180bb004400b0017803b02fc06140c30160018202580b300db⟩, ⟨0x37afb0a12c073035c19807883601aa0b804c822010c07903401980c806102c0158092038,6,0x50809e035004380c28186⟩, ⟨0x37afac612c088c3e81d407c03c41b00d505c02a413208603c81a00ca06102c0124070008,29,0x9a014004480a2013902f802c407f014d016c039408480cf01240098088010c0216042808f0117030a059808b0175017600880b000c1⟩, ⟨0x37afb37d4d663445a1cc07c03c41cc0e006a833c19a0c4058026411006803301900c205802b814009804701d00e004800c,14,0x99011c026a0444067011a006406400958062013c01a00ad814f⟩, ⟨0x37afb0a07c03c41b00d506402e015209904301a00c2038,55,0x28805481ab019e0014004000a0000034400a8027035203b40d501a50348043008680ca01d401b00b5016d02ee05d80bc816902de05e80b4002301760088016002f007605f80b000c10342059c0b6006b0276068009d010b022c042808f0117022003000c28186⟩, ⟨0x37afb9312c03e01e00e6072028c0f00680308160092008,11,0x3ac015808701ca034c04480fa020803040b20153⟩, ⟨0xdeb83c01cc0e405181e40d006603201600a0038,4,0x1d6025406980ec⟩, ⟨0x1bd7d8503e01b00d506402e015209904301a00c2038,35,0x38c0728092035c069404b01ad03580088086010d005800bc01d817e018201b00b001660342059c0b6006b0276068009d010b022c0300085011e022e06140c30110⟩, ⟨0x37279e612c06a41e20c105c02b4146078,5,0x13d020405a00ba816a⟩, ⟨0x35340f806002180c2058,4,0x16e037005a8110⟩, ⟨0x1b9312c06a41f00f107303901820b805181e00d2049,12,0x1da065806280c701fc05f00a201b00300060804e80a6⟩, ⟨0x19e60d483c41d00c105c02b4146028,5,0x14c016601a805c006c⟩, ⟨0x35341a907c03c41820b804301a4092028,19,0x288054809f030406000d9814402f803f806400c6019206c8088010c0216043403600f0⟩, ⟨0xdc983e01e00e607201e00d2049,5,0xed032c031406380fa⟩, ⟨0x6e4c1f00f007303900d2049,5,0xec0190031806481b5⟩, ⟨0x1a9a0d483e01820b804301a4092028,5,0x1b603680440086010d⟩, ⟨0x6f5f6140f806c03201700a904c82180c2038,64,0x6e02bc0420146027c047403e80f2035c034401c0192032c0050008801600260608076800100c4027804f80b9001a062806b81af00d00438086010d027803a8036015c02de05a001100c1004606dc0d8802c005e00ec0bf01a102ce05b0035813b034004e808581160180042808f0117030a06180880160⟩, ⟨0x6f5f727ac6cc689704921a907c03c41cc0e006c035c1820bf05c028c0f0071034019c0c205802480b402400a,44,0x252048c02c014802a000e408080cb0006033c04180f7000003440410088002c02f005e816402da05ac0ba816a0176008805f8023005805f80b001020102038403080df00be03940b180c100c402780530185⟩, ⟨0x1bd7d8503e01e20d806a83201700a904c82180f0061,75,0x44404d014d006a033c0188069004c02e807581b901b6006004300e501fc02040be017b028806c00c0007e015c02c80c1009e01600408082009d014c0438086010d0302060c0c200ca01d4056c0bb817902d205d40b500b800d804e405d8022036e06c4016002f007605f80b000c10342059c0b6006b0276068009d010b022c042808f0117022003000c28186⟩, ⟨0x6a683300d706a82e014009904401e4072019,7,0x49c08a0091011e01440280184⟩, ⟨0xdc9ea6b31a2580e006601e20d706a83041700a004c82200f2039,9,0xa00158051004f017b008801180dd80b8⟩, ⟨0xd1f08b43680d806a834019a0c105c02c015a0a304c82200f2039,8,0x80014008d008e027404fc0c00182⟩, ⟨0x1bd7d85096046022d0e006d01e20d806a83341820b8058026411008603c81a00c204901d00e404800c,38,0x9c0152011e0148028014b008c00600bd8032028806f404f810e028006040c1818402b6053c068802701b606f009c810b02ce042808f011702200580016002f007605f80c28186⟩, ⟨0xdebec281f00f106c03541900b8054826410c061,49,0x2e014402a40df00cf000a00200050000002a00a806d81bc03740328036016d02e005a40ba816a027200880608023036e06c4016002f007605f80d0816702d801ac09d81a00274042c08b00c00214047808b8185030c04400b001b8⟩, ⟨0x19e60d483c41a80cd06403041700b0056828c098040,4,0x16603340b4814d⟩, ⟨0x6f5f6140f807883601900b8054826410c061,70,0x4e006600b4036002f0086018800cc02e00e5003603f8040817c028807000cb01800022005803f018201da033c0008062013c027c05c8025001a062806b81bf00d00438086010d019403a80b18166017001b001100c1004606dc0d8802c005e00ec0bf01a102ce05b0035813b034004e808581160180042808f0117030a06180880160⟩, ⟨0x6f5f61598d0cc03c01d40e607203541700a004c82200f20680338184092039,16,0x8802780dd80a401b603c4061802a01de00b0017803b02fc06140c30160⟩, ⟨0x1a9acc686d03300d806a83041700b2056829014009904401e4074039,12,0x26404940908091008601080480050011c027804f8184⟩, ⟨0x6f5f6142580e006d03300f006c03541820b804c822010c0790340184092039,36,0x10e022408480eb01f2028005500ad014a028c05400a703860708087010c021a042808f0117027404fc0a00181030606100608164017004e40858185030c05100be0153⟩, ⟨0x37afb0a07c03601900b8054826410c061,57,0x3401a8039400d00ec002200580008062013c02e4006818a01ae07100a2008002f806b40a981c103700438086010d00d805900b8016902ea05a801100c1004606dc0d8802c005e00ec0bf01a102ce05b0035813b034004e808581160180042808f0117030a06180880160⟩, ⟨0x1a9a04301980c803b,2,0x5100a9⟩, ⟨0xcf306a41e20d506683101820b8056828c098040,5,0x14e016603380bb0169⟩, ⟨0xdebec284b01a907c03c41b20d505c02c013208804301a00c2049,67,0x4e00a9008f00a401400a58046013605ec0190144038e06000c101ab013e07180678005001000280cb000001da034400a802e004e00a806b00d9021c043008681400302060c0c200ea02b605b40bb016902ea05a805c01390362042c01180bb004400b0017803b02fc058006081a102ce05b0085011e022e06140c30110⟩, ⟨0x6f5f6142580d483e01e20d906402e016009904402180d0061,63,0x3fc02d018e00bc031006c0033010c039402a001b01fc0118040817c02f605100e00180032c004400b007e030403b4067800100c4027804f80b9004a00340c500d703900438086010b021a03a80b18166017006c401100c1004600b0017803b02fc06840b3816c0180042808f0117030a06180880160⟩, ⟨0x6f5f61425807c03c010c06803081600ae049,38,0x7f80e000c2031004d8062013c035407100e501a60718076002e005404380c0818303080304075016302c80598011816002a606b4016002f007605f8086810b021806140c30110⟩]
def os : List (Nat × Nat) := [(404,0x37afb0a06402e01520990430184070029), (405,0x1bd7d8503201700a90430184070029), (406,0x3727b3707c03980f0066), (407,0x6f5f6140f806a83201700a904c82180c2029), (408,0x37afb0a07c03201700a904c82180c2029), (409,0x1bd7d8503201700a904c82180c2029), (410,0xdeb83e01e00e607201e00c806102c0124052008), (411,0x1bd7d8503e01900b805482180c2029), (412,0xdebec281900b805482180c2029), (413,0x37adb0a07c03641320860308124070029), (414,0x37adb0a07c03641700990430184092029), (415,0x37adb0a06c82e01520990430184092029), (416,0x6c281900b805482180c2029), (417,0x6e4f61598d0cc03e017009904401840b2049), (418,0x1bd7dc9eb1b31a258118088c3ec1cc0cc03e01e20e606c035c1aa0b8054828c132078034019c0c205802480e002400a), (419,0x37afb93d6366344b0230116888c3ec1f40e603e01e20e607203601ae0d505c02a414609903c01a00c205802480e002400a), (420,0x37afb93d8566344b0230116888c3ec1f40e603e01e20e607203601aa0b8054828c1320780340184092038), (421,0x6f5f6140f806c03541900b8054826410c079034019c0c2038), (422,0x1c007e03c81c80d406803301900c204901d00e0044019), (423,0xdebeb1b37598d0d706601e20e006c035c1700aa053026411007903401980c806102c01240740380100064010007), (424,0x6f5f6159ba12c073035c19807883601aa0b804c822010c07903401980c806102c0158092038), (425,0x37afb0a12c073035c19807883601aa0b804c822010c07903401980c806102c0158092038), (426,0x37afac612c088c3e81d407c03c41b00d505c02a413208603c81a00ca06102c0124070008), (427,0x37afb37d4d663445a1cc07c03c41cc0e006a833c19a0c4058026411006803301900c205802b814009804701d00e004800c), (428,0x37afb0a07c03c41b00d506402e015209904301a00c2038), (429,0x37afb9312c03e01e00e6072028c0f00680308160092008), (430,0xdeb83c01cc0e405181e40d006603201600a0038), (431,0x1bd7d8503e01b00d506402e015209904301a00c2038), (432,0x37279e612c06a41e20c105c02b4146078), (433,0x35340f806002180c2058), (434,0x1b9312c06a41f00f107303901820b805181e00d2049), (435,0x19e60d483c41d00c105c02b4146028), (436,0x35341a907c03c41820b804301a4092028), (437,0xdc983e01e00e607201e00d2049), (438,0x6e4c1f00f007303900d2049), (439,0x1a9a0d483e01820b804301a4092028), (440,0x6f5f6140f806c03201700a904c82180c2038), (441,0x6f5f727ac6cc689704921a907c03c41cc0e006c035c1820bf05c028c0f0071034019c0c205802480b402400a), (442,0x1bd7d8503e01e20d806a83201700a904c82180f0061), (443,0x6a683300d706a82e014009904401e4072019), (444,0xdc9ea6b31a2580e006601e20d706a83041700a004c82200f2039), (445,0xd1f08b43680d806a834019a0c105c02c015a0a304c82200f2039), (446,0x1bd7d85096046022d0e006d01e20d806a83341820b8058026411008603c81a00c204901d00e404800c), (447,0xdebec281f00f106c03541900b8054826410c061), (448,0x19e60d483c41a80cd06403041700b0056828c098040), (449,0x6f5f6140f807883601900b8054826410c061), (450,0x6f5f61598d0cc03c01d40e607203541700a004c82200f20680338184092039), (451,0x1a9acc686d03300d806a83041700b2056829014009904401e4074039), (452,0x6f5f6142580e006d03300f006c03541820b804c822010c0790340184092039), (453,0x37afb0a07c03601900b8054826410c061), (454,0x1a9a04301980c803b), (455,0xcf306a41e20d506683101820b8056828c098040), (456,0xdebec284b01a907c03c41b20d505c02c013208804301a00c2049), (457,0x6f5f6142580d483e01e20d906402e016009904402180d0061), (458,0x6f5f61425807c03c010c06803081600ae049)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 404 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x24911588003fb1f78f187683921c28e0c6f236b1ae8d0067432f1880bfc5f82cc1620b0457c2bc15d0adc56a2ae1568a8c53e28e12e094048223410688143fc1fc0fb07bc3dc1ed0f1074438c1b70c5859c2c615d0ad05602920e905b82781000550210054006002 else (if page<2 then 0x4b9259526292b492a38d1c08de46ca3551628ae45622a914088c44221e10ca8544172040f707723ab1d54e927283939c30de46f13779ba8dcc6e034d9a60d1e67631f98c0c2e6032f29718b5c5a32c29610b0457f2be1574ab455529f94e8a5e51d28b9438a16507 else 0x6c7b639b1ad7c6bb35cdabad40684b4019d8cdb66cb35194eca4643b1d18bec4861d30dd86cc3161830b9856c296133049822bfa5f92fc57bebcf5e0ae4d6d2b615b02d756a8b525a82d3963eae4570ab2558aaaa5412a054d4a5d52da955496a114e5a6c1302975)) else (if page<5 then (if page<4 then 0x90747ae3ad1c78b5458e2b31568a6451228313a89cc4ce25912588043aa1a50a9850c27211f08883c41da0e506d8334191f82fbe7de3ee9f62f977c23e01efcf787b7bd7de26f0e7853b81db0ed5731b939c98e356fbb791bb0dcf6e7372db94dc86e3b6f1b5ada6 else 0xad0d67eb3b59aac75636abf553aa5d51ea5b528a88d442a1750aa84d422a0f4e2a6d53429574a8a52d28a94349ca49d19a8c3460a2650fa84341ba01cfbe7c33c89e2ce926f53739b8cdb26bb2af956caaa5532a894b49ea4d126192c495e49724992048ee45b22b) else (if page<6 then 0xd0668233fd9fccfb67933bf9dacd2664b2eb961caee5732b795aca6e52728193fc9f64f727993bc97645f22b903c75639f17d8abc54e2a313186bc326113085841c18e0c304381ec0de02ef4178abc1dddeee9705b81db9ad5d6a8b46d9caca564eb20582eb5b5ab else 0xd49ea4351da8ad44ea034dda6cd34e977485a23d11685b429a12d08e84341fa0e))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6692 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 9, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6692 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 393) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6692 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6692) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg393 : ∀ k : Fin 1, 6692 ≤ seedRef (393+k.val) ∧ seedRef (393+k.val) < 6743 ∧ seedMask (393+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (393+k.val)-6692) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 393 ≤ i) (hi : i < 394) : 6692 ≤ seedRef (i) ∧ seedRef (i) < 6743 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-6692) := by
  have h := origin1Pg393 ⟨i-393,by omega⟩
  rw [show 393+(i-393)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 6692 ≤ i) (hi : i < 6743) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh1) (i-6692) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 6692+(i-6692)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt1 (i-6692) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg394 : ∀ k : Fin 10, 6743 ≤ seedRef (394+k.val) ∧ seedRef (394+k.val) < 6804 ∧ seedMask (394+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (394+k.val)-6743) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 394 ≤ i) (hi : i < 404) : 6743 ≤ seedRef (i) ∧ seedRef (i) < 6804 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6743) := by
  have h := origin2Pg394 ⟨i-394,by omega⟩
  rw [show 394+(i-394)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6743 ≤ i) (hi : i < 6804) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh2) (i-6743) := by
  simpa only [show 6743+(i-6743)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt2 (i-6743) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6804, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State2) j)) : ∀ w ∈ ws, Sat f (val w) := by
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
  · by_cases hs394 : i < 394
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 55 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh3) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 55, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh3]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State3]
  by_cases h : i<6804
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6804 < 55 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6804) hj
    change Sat f (wantedMask (i-6804))
    rw [q]
    exact outGood f good _ hj
