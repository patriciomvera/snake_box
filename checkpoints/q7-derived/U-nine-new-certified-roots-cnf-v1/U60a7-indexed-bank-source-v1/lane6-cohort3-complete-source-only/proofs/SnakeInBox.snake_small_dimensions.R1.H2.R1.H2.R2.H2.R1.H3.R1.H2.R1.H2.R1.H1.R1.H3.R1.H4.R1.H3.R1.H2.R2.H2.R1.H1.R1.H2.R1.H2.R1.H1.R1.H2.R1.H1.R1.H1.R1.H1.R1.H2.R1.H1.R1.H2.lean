import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x22805400e006002a004, 0x4b018207d036010405a005, 0x19ba08c026010c05801c00dc014008, 0x8c02600b0038010006402c008, 0x9401a00700300148098048008, 0x6a68052009, 0x6a68130009, 0x361400b, 0x4b815c06e01f00bc04c00e, 0x13c05e00f, 0x46013007903080a4032014, 0x12a015, 0x40a07601f00dc04c016, 0x12e017, 0xcc03601700a004c8250110018, 0x66eb31a2480cc03841b00b705a8264110018, 0x19bacc686601ae0d505c0264110018, 0x6a68130018, 0x492018, 0xcdd046013008602c00dc052019, 0x2080e4052019, 0x1bd605180e4052019, 0x8c83c010007903881a80d006702c00e8052019, 0xa802320a904001e40e206502c0140052019, 0xbc02000f20740340160052019, 0xbc02000f20760340160052019, 0x66e82300980308154070019, 0x6f582000a304c8100072019, 0xb0038010007903081700a0019, 0x3c81840b2019, 0x920132019, 0xcdd663413801c, 0x12e09202580e003600b404801d, 0x3e810407a01d, 0x3e81840ba01d, 0xa0030010004101a80b4052020, 0xa0030010007d02080d4052020, 0x50010004101f00f0070020, 0x50018008002080f0070020, 0x50018008002080f8070020, 0x6a682800c004000f8078020, 0xb0038010006102e01600a0020, 0x35359ba12405001800b604302000fa020, 0x184082021, 0xcdd02180c2021, 0x42807203501980c8022, 0x3534023, 0x1a80b4052025, 0x1b80bc052027, 0x6a01700a90530290110028, 0x4b2028, 0xdeb04041820b8051810005a029, 0x15005c00e2065030810405a029, 0x15005c0100071033814005e029, 0x2080e406a029, 0x3c80e406a029, 0x2080e406e029, 0x3c80e406e029, 0x3c8104072029, 0x25c07001e4072029, 0x1b66cf403a810c07903501a4074029, 0x1f00a303881a4074029, 0x500180079030810407c029, 0xb802a410007d03881940a0029, 0x15005c010007f038819c0a0029, 0x36cc0a303881a80d2029, 0x960152029, 0x7703b01a20af056828c05c02c, 0x68f81700a304e826406802c, 0x2000c105e02e015a0a3050023008002c, 0x10006082e015a0a3050027408002c, 0x4001fa0f907403601700ad054828c11002c, 0xd4d06b01d80b0055029011802c, 0x37ac1ac07602f014602c, 0xcdd096014602c, 0x6b01d80bc05682a814802c, 0x6a6815802c, 0x684816202c, 0x4ba02c, 0x3e810407a02d, 0x3e81c40da02d, 0x97015a02d, 0x34241ae07f828c13e02e, 0x6a6815c02e, 0xcf3050018008003e810407002f, 0x3f81c40de02f, 0xa800e2031, 0x6f582000f806082f015a0a90518260080034, 0x1a9ad1f06d01820b8056828c128034, 0x6d01e80b805a828c128034, 0x4420f805e02e016a0b0056828c130034, 0x1b406a82e016a0b2056829013a034, 0x6a683680f405e02e0146034, 0xd1f08841f80f805e02e0146034, 0x1a9a0da03d01820b805902b4148034, 0xd4d6900168034, 0x66e823009804301e40c2035, 0x3e81e40ea035, 0x99016a035, 0xd4d690016c036, 0x970492140040010407c038, 0x66e823009804301840ae038, 0x5e010007903a01a00b0038, 0x9240b2039, 0x1a9a0e004001f20be050026408003a, 0xdb367a01d408603501980c803a, 0x1b66cf403a810c07903881a80d203a, 0x6a6b37603a, 0x6a6b47e03a, 0x2800c0040018408203b, 0x6f5810c03b, 0x82410007d03a01b00b803c, 0x84010007d03a01b00b803c, 0x1f40da03d, 0x17a03d, 0x684b3741ae05181fc08203f, 0x35341ae05b028c08203f, 0x1fc0de03f, 0xcdd09702300e004c02180b0040, 0x1b930e003c41820bc05c02800f0040, 0x7001fe0c105e02e0140040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0xcf307002000ff06082e015a040, 0x4900fd070030417a040, 0x6a68180040, 0x26412e09201c0040, 0xb003800fe06102c015c0a0041, 0x1b9307c02040c2041, 0x7083040c2041, 0x80830417a041, 0x924182041, 0x960182041, 0x974182041, 0x994182041, 0x6b1819804c, 0x1840a204d, 0x3881b40ca04d, 0x5c01e008003e81c40d004d, 0xd85663419c04e, 0x6b1819c04e, 0x3f81c40de04f, 0x5c01e008003881b00d0050, 0x5c01e008003881b80d0050, 0xf004001c40d6050, 0x1c40c2051, 0x1b0a06c83240ac054, 0x6c281a8054, 0x3c81840b2055, 0x3e81e40ea055, 0xdeb035810c056, 0x6c281ac056, 0x3c81840b2057, 0x1b2059, 0x1f40ea05d, 0xdeb6e4c2e00f003881b00d0061, 0xa802e007903881b80d0061, 0x1bd6dc982040e2061, 0x1bd6dc983e0102061, 0x9741c2061, 0x1b6605181a80cc064, 0x1b6407503981c806a, 0x37ac06b, 0x1da06d, 0x1de06f, 0x1f00f007303900f0070, 0xdeb03c010c070, 0x10007883241700af05682a4146070, 0x7c02000ff07883a019e070, 0x7c02000f107703a01a0070, 0x542070, 0xa801e2071, 0x6f5b726073, 0x1ea075, 0x1ee077, 0x1b9307c01f80f8078, 0x1b9307e03e00f8078, 0x1bd607c03981c8078, 0x1b9307f03f01f0078, 0x6d9c1f0078, 0xde06e4c1f0078, 0xdeb03f8146079, 0x1f2079, 0xdeb6e4c0fc07c, 0xde06e4c1f807c, 0xdeb6e4c1fc07e, 0x6f041fc07e, 0x1fe07f, 0xcc60248114086, 0x32c0d605b027812e086, 0x6a68144086, 0x38c0e606b033818e086, 0xdb303501a2086, 0x6a681ca086, 0x6a681ce086, 0x6a681d6086, 0x1a9a11083f81f8086, 0x3724086, 0x3b01a00cd05e02c015a0aa052028011c088, 0x12406601b00b8050026412c088, 0x7201d00d8068032418c088, 0x324152089, 0x353408b, 0x9703580bc05682a814808c, 0x33415a08d, 0x33c15e08f, 0x3534093, 0x6a82d4132095, 0x6d81ec0b805b82c814c096, 0x5b827c132097, 0x2fc13e097, 0x7b82fc16e097, 0x7b835c18e097, 0x492098, 0xd4d66e8142099, 0x708364192099, 0x7c8364192099, 0xcdd663413c09c, 0x679813c09c, 0x4b81ac06082b414609d, 0x6082f415a09d, 0x6082f416a09d, 0x7f830417e09f, 0xe004001820be05c02d415a0a0, 0x7002000c105f02f01700a0, 0x92438010006082f01700a0, 0x7002000f906082f81780a0, 0xd4d03041460a1, 0x14a0a3, 0x14e0a3, 0x15003c41b00c906202e01520a3, 0x15004001e20ec06482e01520a3, 0x3500f906483041520a3, 0x1560a3, 0x19e612c087438010006082e015a0a3, 0x1660a3, 0x1e60a3, 0x6f5b47e0a3, 0x6a01e20c905c02a414c0a4, 0x6d81ec0be05c02dc1640a6, 0x15007c02000fd078832415a0a9, 0x3900f106c032418c0a9, 0x7883a41920a9, 0x7c83a41920a9, 0x4ba0ac, 0x6082f416a0ad, 0x7e830417a0ad, 0x7883b419a0ad, 0x7f830417e0af, 0x7f83c41de0af, 0x1820b1, 0x4ca0b4, 0x7f830417e0b7, 0xfc04001fe0f907403601ae0b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x3f41da0bd, 0x3f41ea0bd, 0x4041fa0bd, 0x3fc1de0bf, 0x3fc1ee0bf, 0x4041fe0bf, 0x37adb6508083c81c20c1, 0x8083fc1e20c1, 0x37adb6508083e41e40c1, 0x1c407203501980c5, 0x3c41a20c9, 0x7c83641ae0c9, 0x7c83841b20c9, 0x3d80fc07803b41c80cc, 0x3d810107803b41c80cc, 0xa803e010007e83c41d00cd, 0x3e80fc07c03d41c80d4, 0x7e83e41ea0d5, 0x22107f03f01e40ea, 0x3f41ea0ed, 0x3fc1ee0ef, 0x5420f0, 0x4041fa0f5, 0x4041fe0f7, 0xdeb6e4c1fc0fc, 0x1fe0fd, 0x41a115, 0x41a119, 0x420119, 0x42a119, 0x432119, 0x41a129, 0x43212d, 0x41812f, 0x41a135, 0x408141, 0x418141, 0x432141, 0x37ae141, 0x418161, 0x42a161, 0x430161, 0x418171, 0x422171, 0x428171, 0x430171, 0x37ae171, 0x410179, 0x41a179, 0x420179, 0x428179, 0x430179, 0x43a197, 0x438199, 0x440199, 0x450199, 0x45a199, 0x4381a9, 0x4401a9, 0x4441a9, 0x4581a9, 0x4621a9, 0x4381ad, 0x4421ad, 0x4521ad, 0x4581ad, 0x4621ad, 0x43a1af, 0x4401af, 0x4521af, 0x4421b5, 0x4501b5, 0x43a1b7, 0x4401b7, 0x4381c1, 0x4401c1, 0x4461c1, 0x4581c1, 0x4421c5, 0x43a1c7, 0x45a1c9, 0x4421ed, 0x4461f1, 0x4601f5, 0x4601f9, 0x9704b0248, 0x9744b2249, 0xa804b8258, 0x542259, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3535a41, 0x358da9b, 0x3615ac7, 0x37adb67, 0x37adbc1, 0x684835c14005182000fa04101c00dc06a020, 0x6f5b5341ac0b803c016008604001f40da068, 0x35340f806002180c2058, 0xd4d096038010006082f81700a3, 0x35359e611087002000c105c02b410c040, 0xd4d09603520f906082e015a086, 0x1bd6d4d09603520c105c02b410c08003c81a00c2050, 0x36140c805c02a410c061, 0xd4d08741820a304f826408203f, 0x36cdac612c88802e00f0064830415a08804302000fa07103781a00c203a, 0x1a9a0db06b81ae0b8051826408203f, 0x1b9312c85c01f00f0073039014608003c018407402d, 0x1b0a0e403a01920a904c81f40c205d, 0x36159bacc6866017009904401e40c2059, 0x6b1b3cc2a012c03041700a904402180c2051, 0x8843f010007c83c81de0ed07503a01b00b8, 0x6d975359e6cdd663435214008003e41e00ea07403901920c105c02b414609904a81c80c2018, 0xd4d04d016807402080b4052014, 0xd8566e84421f80e004601f20e806483041700980430184082029, 0x8843f010007c83c81d40e806c02fc17a0b8, 0x6f5f6140c105c02a410c061, 0x6c2b4259bacc689642000ff07883241820b8054828c13208003e81e40c2020, 0x1bd6d85070035810007c03c01820b805682641100860340184082038, 0xdeb6c2838010007c03c01820b804c822010c06102080c005a029]
def ts : List Step := [⟨0x1a9acdd663443a0c105e82b414609904001f40f206802c0104070020,12,0x24a04cc012806602d6018406c805f01b803d4039015e⟩, ⟨0x6f5b6141c008003e01e00c105c02641100860308104060029,49,0x130024801980b180610088036803180de01f803800bd81700270050c0a0813e02f201300bd003a0178033806500e3005805640ad015c01da027805b80bb016a02f8062803c01620308060806e02c202880ad815d02bc030c0af8160⟩, ⟨0x37adb0a0e004001f00f006082e01320880430184060029,45,0x4023e00bc095005f01360374018003900a0036802980630098037807c00fc00f601e803c817c01c605680ae00ed016e02ec05a80be018a001401e00b10184030403701610144056c0ae815e0186057c0b000a6⟩, ⟨0xdeb6a6b31a21d0f606b01e00e406082b414609904001f40f206802c0104070020,12,0x1980434065804902f6014407200e902b2046405a8085⟩, ⟨0x1bd6dc9ea6b31a21d0f606b01e00e4060828c13208003c81c40d006102c0104052020,17,0x9a005201980940130025804a804d8050009805f801d0081016e02ec05a8091⟩, ⟨0x37ada9a0d603c01820bd056821810007903401700b0038,17,0x16400de04ac097813100cc018402f80f500e4057807d00b7017602d405f00c5⟩, ⟨0x1bd6d4d07b035810007c03c01820b805682180d006102c010007002c,23,0x330086804500920600011001f008c02f006700ca01c6056404f0119016e02ec05a80b10184030405f00c5⟩, ⟨0xdeb6a683d81ac08003e01e00c105c02b410c0680308160080038,25,0x9a005201980940130025804a804d809f00a001440c0802c02b2027805b80bb016a02c406100c1017c031404880a6⟩, ⟨0x37ada9a11084001f00f006082e015a0860308160080029,22,0x7a805d00be00dc0c100ed023202d405f003c01620308060806e02c202880ad815d02bc030c09f8151⟩, ⟨0xd8506d01700a304c81f40f2075,10,0x6780590126017c04a8061015a05780af8160⟩, ⟨0x361425908003e01820b8054826410c061,62,0x780d700c6017c009003b007200dc00c0066030804c0095009b00a0013007a018302fe05c009c0151028c04fc0a6814a029605f402b00a602f002f006700ca019205a8016015902b803b404f00b7017602d405f00c502b000f001900b1018403040370161014405dc0ad815d02bc030c0af8160⟩, ⟨0x1bd612e08842020f007202f015a0a3,9,0xcc021c032c0248151027e03900748051⟩, ⟨0x37adb93cc686b01e00c105e02b414608003e81c40d006102080f8070020,12,0x24a009409680210136007c05180db009205640288085⟩, ⟨0x37adb0a12c84041f00c906082e015a09904402180c2041,51,0x5b004e012b026201980c201470280061c03a00ef02e005240a20136030c02f006700ca01ca03ac0160159013c02dc05d80c502b000f003701610144056c0ae815e0186041408b80a6020e02d405f0085007402c406100c102be05800190082⟩, ⟨0x6c2b47c26412e092044217809a04b02280fc07c03801780b8051826410007d03c81b00d006102080b4052004,14,0x94004005d0033002f00c4061002e814602be058001d001e⟩, ⟨0x1bd6d8509642020f8064830417009904402180c2041,57,0xef00e805240a20189004a0004092812002440468098012d0254026c027805000980620041003a0106021404300e501d603b40160159013c046405b80bb018a00f0019006e02c2056c0ae815e020c028405100c301d8041408b80a6020e02d405880c2018202f80af8160⟩, ⟨0xd4d66eb31a25c070030417a0ad04001f40f20680308140080038,15,0x4c00330127003a0070009002200c201f800f805f01f6037007a815e⟩, ⟨0x1b0a12c83e01820b8054826410c061,44,0x29601e00c3018b007601300270033031402440530106020e061401e00320178033806500ec02b605740af00c902d4038c0b0815900dc028405100c3013c02dc05d80b50162030806080be02be05800628177⟩, ⟨0x1b0a08003e01820b8054826410c061,62,0x37812f02de0198079005000d4006c08a80aa0024055c0aa80f400f6030c0ad815d02bc0584051006e02b40570076809e009405400c20146027402dc05d80c502e004e009e015901780338065007200f0053009d803100840394064816a01c8038c05a80b10184030405f015f02c005dc042018c⟩, ⟨0xd8503e01820b8054826410c061,36,0x2d203d0035017102ae029808a8107031a00c4021018c01860390072815b02ba0578064816a02c20288037015a02b803b404f00c5016a02c406100c1017c057c0b00177⟩, ⟨0x1b0acdd09642000ff07883241820b8054826010c058,42,0x8d812100260020018007400c60024029807a01de022c07c81030228029005400a902a405300a40143027604e4055810a01dc03c80af00bc019c032807200e501d6038c05f001102be05800ac0032⟩, ⟨0x1bd6d4d09703801ac08003c01820b8056821810007903401840b0038,17,0x18001c0008806f001f01b2036c05e00ce0194038c0ac80b7017602d405f00c5⟩, ⟨0x66e813008604001f40f206803080d4052019,6,0x990018023a0184030001d⟩, ⟨0x6f5b53425c08003e01e00c105c02b41300860340184070034,33,0x11000b6017806d014702a603780a0014201be06400a5805a01ea039007580fa01c605680ae00ed013c031408c80b5017c007400880b10184030402f815e⟩, ⟨0x37ada9a08003e01e00c105c026010c0680308104070034,28,0x13400a40330128026004b0095009b00a001300c90085010200b00ac809e016e02ec05a80be018a007400880b10184030404880a6⟩, ⟨0x6f582000f806082d415a0a90518260080034,2,0x7a8057⟩, ⟨0x1b0a12c84001f00c105c02a410c061,58,0xa3014900b2034005700ad001a002c031801900cc000c00500020260046c095009b00a001300ca019300be0644053018f002a00f0019000701860394075815b02ba05780b50161014401b80160159013c02dc05d80b5017c0314003001d0022063805880c202ee03040af8160⟩, ⟨0xd8504001f00c105c02a410c061,22,0xa600ea027604e407a003102aa01080ca80e401ca03240b5015a02b803b40bb80be02be058006a818e⟩, ⟨0x4641e00a904001e40e407103501a00b005001d00a4044019,5,0x2d002c005c08e8115⟩, ⟨0xd8503e01820b805482180c2029,56,0xec03d0041005800ba05180a480ef0016018c0050002032e064400a8007005c03940758159015803b404f0119016e02ec0628006003a00440c70106014203b00828117012201a80530107032c02d405f016100dc02c406100c1014405dc0ad815d02bc030c0af8160⟩, ⟨0x6c281f00c105c02a410c061,34,0x7a016902aa00c4019019800d402440530107032c03540c700b50162027806280c30182030807200e5017c056c0ae815e02be0580064816a02c202880370177⟩, ⟨0x2a011087e03e010007c83c41d40d806482e01520a3,7,0x5c805480e70156042807600f3⟩, ⟨0x1bd6d4d03e41e00c906082e015a0a904c82180c2029,55,0x30091803000c605cc029016b02300344006800e01b2011c063801e01b60144041808502ce057805e00ce019403240718159015803140ad015c01da04fc09d0143027204e009e014c027602b807f80d801e6042007600a10144030c06100c102a804f407400be⟩, ⟨0xdeb6e4f6141c80e004001fe0f907b83c01920a905002640e8071034018407402d,14,0x9580700136013c028016f00d002dc08200bb02be0580079809d⟩, ⟨0xd8509641820b8054826410c061,55,0x2f406a00d301a4032006380c001c20388088810102300670026019b008202980cd00ad01fc03fc06c00c50192038c0b0806e01e6042007600a1014405dc06180c2018204e809a013902a004e009e014c02a404ec0aa013d01d006640b500be02be05800ac0032⟩, ⟨0xd8509641e20c105c02a410c061,48,0xfe02200948077010e0478080010f00ca02e408c0097031e043008580990334039c06280e302b202d8079810801d8028405100c30184030409d014c02a404ec0aa013d01d006640b50158002a00440ce8177017c057c0b00032⟩, ⟨0xdeb6c284421f80e003e41e00e806483041700ad04c02180c2029,37,0xf60170012c0b200a3011c04ac08e005102ea02140b380e401d203e80b1015902b40570076810801d8028406180c2018204fc048809d018a010405300be02be05800b080a2⟩, ⟨0xdeb6c283f010007f83e41e00e806482e0130086034018407002d,17,0xfd0124025800d0065023604a804d8050016e02ec06281590022057c0b000a6⟩, ⟨0x6d9b6159ba15008843f01c007c83a01920c105c026010c08003f81c40d406102080e805a029,13,0x69008000d0095811c02ea030c0ad815d02bc057c0b00091⟩, ⟨0x6c284b20c105c02a410c061,46,0x86007c02ec01e403d01a1017204600d0004c033e010404e80a6033c005400880d5033a00c80ac00c501c605840ac806e01e6042007600a1014405dc06180c2018204e80a6013b02a804f4074019902d402f80af8160⟩, ⟨0x36140c105c02a410c061,31,0x35406c015502ec03d003c816802cc02100d10154029804f409d813a021003a00798199014202880bb80e30186030406100ec017c057c0b0016a⟩, ⟨0x6a6b3cd9ba12c85002000f8078832418e0c506002e015a0a904c8218100078,37,0x10002802fc02a00a8021202c0062005301ee03c005380c50182030805e00ce0194032403e803201e402ac0738158029c04e80a78139027004f00a9013b01dc039007280be⟩, ⟨0xd4d679b3741b60a003fc1f00f1077830017008604001e00b2020,15,0x19c015005400a603bc05780f90228040c05d80c501ca03ac05f007d⟩, ⟨0x6c284b214008003e01e20b8054826410c061,52,0xb8044c0800112034a008c02601a4015205c00788152027005400a40146027604f009c813a01cc039c055810a01dc03c806180bc019c032807200e501d802f8064816a005602640b2806b02b40570036006d0100031403e81a302be05800ac0032⟩, ⟨0x1b0acdd66342800c005c028c13208803c81840b2029,12,0x2da05200a28097026a04dc04c0170007c01f40af8160⟩, ⟨0x358c2590b805001fe0f807803001700a904c821810007802800e8058020,43,0x4fc0a2004800a4033001a80d9010e01a4022008a007e009005780bb018a030c05e00ce01940390074815b02ba057803e806b02b002cc048004d02b801b002600a3011c00f405280c2018200c805f015f⟩, ⟨0x1bd7d6309641f00f006002e015209904402180f0061,48,0x18c021c03900cd00860224046002800a60280046807500aa010005d01a80148028c047804c009a0238048003d012205b805280c10184039007480be005604b80ae006c02b000c806b006b00da0498040007d02be02d006280b3⟩, ⟨0x6a6b3742590db06b828010107f83e01800b804302000f0020,18,0x320156007001d0015006301de02bc08b8105017603140af00e501d602f803e8032⟩, ⟨0x1bd7d8509641f00b8054826410c061,41,0x36004e01700398116020402e805901aa0290050c0a301390274069807701a90168069c05e00ce0194039007280be019205a8015816500d60570036006d024c0200062807d0346057c0b00032⟩, ⟨0x3535a12cdd0a8028010007c03c41920c005c02a410c08003c016407e020,20,0x34a02e8054807302a405200a1813b027202ac08500ee01e4039007280be00fa056805a00c5⟩, ⟨0x372617007c03c01cc0e405182000f006101f80f4074029,8,0x15e01d4038808f011c00f404880a5⟩, ⟨0xdebec284b20f805c02a410c061,38,0x5d01aa00e605200a18139035803b80d68026004e02d000a001d002206ac01901580182030807200e5017c05a80158165025c01ac0ae006c00da049804000c500fa068c0af8160⟩]
def os : List (Nat × Nat) := [(379,0x1a9acdd663443a0c105e82b414609904001f40f206802c0104070020), (380,0x6f5b6141c008003e01e00c105c02641100860308104060029), (381,0x37adb0a0e004001f00f006082e01320880430184060029), (382,0xdeb6a6b31a21d0f606b01e00e406082b414609904001f40f206802c0104070020), (383,0x1bd6dc9ea6b31a21d0f606b01e00e4060828c13208003c81c40d006102c0104052020), (384,0x37ada9a0d603c01820bd056821810007903401700b0038), (385,0x1bd6d4d07b035810007c03c01820b805682180d006102c010007002c), (386,0xdeb6a683d81ac08003e01e00c105c02b410c0680308160080038), (387,0x37ada9a11084001f00f006082e015a0860308160080029), (388,0xd8506d01700a304c81f40f2075), (389,0x361425908003e01820b8054826410c061), (390,0x1bd612e08842020f007202f015a0a3), (391,0x37adb93cc686b01e00c105e02b414608003e81c40d006102080f8070020), (392,0x37adb0a12c84041f00c906082e015a09904402180c2041), (393,0x6c2b47c26412e092044217809a04b02280fc07c03801780b8051826410007d03c81b00d006102080b4052004), (394,0x1bd6d8509642020f8064830417009904402180c2041), (395,0xd4d66eb31a25c070030417a0ad04001f40f20680308140080038), (396,0x1b0a12c83e01820b8054826410c061), (397,0x1b0a08003e01820b8054826410c061), (398,0xd8503e01820b8054826410c061), (399,0x1b0acdd09642000ff07883241820b8054826010c058), (400,0x1bd6d4d09703801ac08003c01820b8056821810007903401840b0038), (401,0x66e813008604001f40f206803080d4052019), (402,0x6f5b53425c08003e01e00c105c02b41300860340184070034), (403,0x37ada9a08003e01e00c105c026010c0680308104070034), (404,0x6f582000f806082d415a0a90518260080034), (405,0x1b0a12c84001f00c105c02a410c061), (406,0xd8504001f00c105c02a410c061), (407,0x4641e00a904001e40e407103501a00b005001d00a4044019), (408,0xd8503e01820b805482180c2029), (409,0x6c281f00c105c02a410c061), (410,0x2a011087e03e010007c83c41d40d806482e01520a3), (411,0x1bd6d4d03e41e00c906082e015a0a904c82180c2029), (412,0xdeb6e4f6141c80e004001fe0f907b83c01920a905002640e8071034018407402d), (413,0xd8509641820b8054826410c061), (414,0xd8509641e20c105c02a410c061), (415,0xdeb6c284421f80e003e41e00e806483041700ad04c02180c2029), (416,0xdeb6c283f010007f83e41e00e806482e0130086034018407002d), (417,0x6d9b6159ba15008843f01c007c83a01920c105c026010c08003f81c40d406102080e805a029), (418,0x6c284b20c105c02a410c061), (419,0x36140c105c02a410c061), (420,0x6a6b3cd9ba12c85002000f8078832418e0c506002e015a0a904c8218100078), (421,0xd4d679b3741b60a003fc1f00f1077830017008604001e00b2020), (422,0x6c284b214008003e01e20b8054826410c061), (423,0x1b0acdd66342800c005c028c13208803c81840b2029), (424,0x358c2590b805001fe0f807803001700a904c821810007802800e8058020), (425,0x1bd7d6309641f00f006002e015209904402180f0061), (426,0x6a6b3742590db06b828010107f83e01800b804302000f0020), (427,0x1bd7d8509641f00b8054826410c061), (428,0x3535a12cdd0a8028010007c03c41920c005c02a410c08003c016407e020), (429,0x372617007c03c01cc0e405182000f006101f80f4074029), (430,0xdebec284b20f805c02a410c061)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 379 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x47823111668b2456228111888b442220d0ea866432a15105c7d43cf1dc8eae72838b9bf8dde6d93639b0cd7c6a5350998cca063e318185cbf85f22dd16d8b265922c89624b0a5822c014e8a5e51d28d143892446122b0fd478c38c1880bb85bc2721280808252019 else (if page<2 then 0x679b3b59d8ce8670b3519a4cd1652323d908c8163fb1d18dec63630b0e97fabf25f8af25782b965c12d816aeb4958fac41600afb570ab615aaad45662b01542a9f53f29a9484a34516a8913c49cb4ce25d52e89724b325952c49564a8250928093a49a24952088f1 else 0x9514a5a50d27a930c9824bf25892bc93249724a924c91e48122d915c89e449220906c7ae3ad1c78c345aa2c71568a645122590a184ec2220ed064831bee9f62f877c23e01efaf757b7bd91e54f167883c39ddaed876ab9f9ceee6f731b509a82d4069fb4f1a18d09)) else (if page<4 then 0xb665b2ad836aeb4759faced66fb2f596aca564eb1cd8e2c5b60eaf156ceb5b5abad0d676b35599acbd65ab1d58daafd562aad555aa8d522a51526a91d446a21505a82536a99b4b9a5ad2ae943489a31d0fa8433ef9e84f167533949bacd9a55f2ad9554aa65512a5 else (if page<5 then 0xca4651f28193fc9ee4f327792ec96e4af255924c8b6457229913c89640f205901c8063ff1d38e8c73626312f894c4961d30cf863c29e10f085841c2060d3063830c1660af037819c0be01ef5379ebbeddbaedb75abacdd52e43708b835bf2de56f1b785ba2dcf6e6 else 0x6e1b709b82dc0edfb6fbb73db96dbf6adb53da56c8762fb07d816c035edaedd6feb4b563a77d38e88f445a16d0a684b423a10d07e83b4199fecfe67e33ed9efcf1e76b39b989cbfe5eb2ef975cba65cf2c195fcae656b2a194eca6e53329794a))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 35, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6692 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 355) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6692 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6692) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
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
theorem origin2Lift (i : Nat) (hl : 6743 ≤ i) (hi : i < 6804) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh2) (i-6743) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 6743+(i-6743)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt2 (i-6743) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg357 : ∀ k : Fin 1, 6804 ≤ seedRef (357+k.val) ∧ seedRef (357+k.val) < 6859 ∧ seedMask (357+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (357+k.val)-6804) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 357 ≤ i) (hi : i < 358) : 6804 ≤ seedRef (i) ∧ seedRef (i) < 6859 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-6804) := by
  have h := origin3Pg357 ⟨i-357,by omega⟩
  rw [show 357+(i-357)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6804 ≤ i) (hi : i < 6859) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh3) (i-6804) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 6804+(i-6804)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt3 (i-6804) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg358 : ∀ k : Fin 7, 6859 ≤ seedRef (358+k.val) ∧ seedRef (358+k.val) < 6921 ∧ seedMask (358+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (358+k.val)-6859) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 358 ≤ i) (hi : i < 365) : 6859 ≤ seedRef (i) ∧ seedRef (i) < 6921 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-6859) := by
  have h := origin4Pg358 ⟨i-358,by omega⟩
  rw [show 358+(i-358)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6859 ≤ i) (hi : i < 6921) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh4) (i-6859) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 6859+(i-6859)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt4 (i-6859) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg365 : ∀ k : Fin 3, 6921 ≤ seedRef (365+k.val) ∧ seedRef (365+k.val) < 6990 ∧ seedMask (365+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (365+k.val)-6921) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 365 ≤ i) (hi : i < 368) : 6921 ≤ seedRef (i) ∧ seedRef (i) < 6990 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (i)-6921) := by
  have h := origin5Pg365 ⟨i-365,by omega⟩
  rw [show 365+(i-365)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6921 ≤ i) (hi : i < 6990) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh5) (i-6921) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 6921+(i-6921)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt5 (i-6921) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg368 : ∀ k : Fin 11, 6990 ≤ seedRef (368+k.val) ∧ seedRef (368+k.val) < 7047 ∧ seedMask (368+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (368+k.val)-6990) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 368 ≤ i) (hi : i < 379) : 6990 ≤ seedRef (i) ∧ seedRef (i) < 7047 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-6990) := by
  have h := origin6Pg368 ⟨i-368,by omega⟩
  rw [show 368+(i-368)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6990 ≤ i) (hi : i < 7047) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh6) (i-6990) := by
  simpa only [show 6990+(i-6990)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt6 (i-6990) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7047, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State6) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs358 : i < 358
  · by_cases hs355 : i < 355
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs357 : i < 357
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
  · by_cases hs365 : i < 365
    · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin4Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs368 : i < 368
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
theorem osLen : os.length = 52 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh7) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 52, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<52) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<52) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State7]
  by_cases h : i<7047
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7047 < 52 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7047) hj
    change Sat f (wantedMask (i-7047))
    rw [q]
    exact outGood f good _ hj
