import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x1b806402e007, 0x1780a404e007, 0x1b80a404e007, 0x1b80bc04e007, 0x3380dc04e007, 0x6f5c0a002f010007c018008, 0xdeb813c09a030010007c018008, 0xdeb897009e04d016808003e008, 0xdebea6b4800b4054021808203801b80b4052008, 0x679823009803c8154070008, 0x112009, 0x8240b803c010007402800c, 0x6f5c10207d010007402800c, 0x1ac8d4d853019806c02e014009400c, 0xb403a00d, 0x1680ac04a00d, 0x13405a00d, 0x33409a00d, 0x4b815c03e01780a804c00e, 0xd0a679c25c0ae03700a804c00e, 0x4b815c06e01f00bc04c00e, 0xbc03e00f, 0x11e00f, 0x13405a01d007803701a8090032014, 0x13405a01f40f203801a80b4048014, 0x9a02d00e803c01c00d4048014, 0x13405a01e40ca03c01c00d405a014, 0x4c806402e015, 0x1a8074032015, 0x2a8074032015, 0x2a80d4032015, 0x4c8164032015, 0x2a80d403a015, 0x12a015, 0x4d80ec03e01c00dc04c016, 0x1b807c032017, 0x1c80dc032017, 0xfc03e017, 0x12e017, 0xcc03601700a004c8250110018, 0xcc03601700a004c8258128018, 0xcc03601ae0b804f8264128018, 0x6a68130018, 0x492018, 0x37ae05c01a80b403a019, 0x37ae05e01b80bc03e019, 0x68f82500b405401a005a019, 0x690016c0b405400e4068019, 0x2080e406a019, 0x2080e406e019, 0xd85828c100079034016006e019, 0x3c8104072019, 0x4c8164072019, 0x1af4d4d85201fe0e106f81a0092019, 0x3c81640ae019, 0x35e9ac706b03500b2019, 0x5c8264112019, 0x5c826412a019, 0x6c82e4132019, 0x920132019, 0x13a01d, 0x2080fc05e01f, 0x2080fc06e01f, 0x3481a130a003e417209902080bc05a020, 0x347e0ff07c83401800b805b828c10006002080f005a020, 0x96028008002080f006e020, 0x50018004101f00f0070020, 0x50018007d02080f8070020, 0x50018008002080f8078020, 0x1a80b4052025, 0x5680b4056025, 0x5680f405a025, 0xdb302a010c028, 0xd4d02a0146028, 0x6798150028, 0x6f5b534129060021807003701a80c005a029, 0x1a9a08c82a00e406a03400e005a029, 0x28c0d2029, 0x2080f406a02d, 0x3e80f406a02d, 0x3e810407a02d, 0x3e81b409a02d, 0x37ac0c0054028c0f202d, 0x114834017a0ad050023811002d, 0x97015a02d, 0xd0a679c35c0be055029811c02e, 0x68533ce1ae07702f814602e, 0x68533ce1ae078833c14602e, 0x6b81dc0be05782a814c02e, 0xd0a679c15c02e, 0x6a6815c02e, 0x2080fc06e02f, 0x82031, 0x1ac70da02e016a0a304a01e00a8034, 0xdb302d010c034, 0x11082f01700b605a8290128034, 0xd0986d01700ad0518274132034, 0x1a40d0986d01e80bc05c02c8148034, 0xd20684c168034, 0x68f8168034, 0x4ca034, 0x3c80e406e035, 0x3c8104072035, 0x3e81e40ea035, 0xd20684c16c036, 0xd85828c1000790340160070037, 0x3c81dc0ae037, 0x3c81dc0ce037, 0x5e00f207603a01a00b0038, 0x5e010007903b01d00d0038, 0x25c03c81800b2039, 0x172039, 0x6f5c10007d03a01b00b803c, 0x17a03d, 0x34819e705b02b808203f, 0x17e03f, 0xff070836018209f04c82240c0040, 0x1b670e003f01e40c105c027c0f0040, 0x1b930e003c41820bc05c02800f0040, 0xe004001f20c105a82b4140040, 0x7001fe0c105e02e0140040, 0x7002000c105f02e0140040, 0x7002000c105f02f0140040, 0xdb387842000c105c02b4146040, 0xdb387c42000c105c02b4146040, 0x1fe0f906082dc146040, 0x1b0b05182040e2041, 0x1b6704081e40e4041, 0x36160e607202040f2041, 0x1bd6dc983e0102041, 0x960182041, 0x18a045, 0x14409a049, 0x1c40a2049, 0x4c825812402b80a2049, 0x3c81640aa049, 0x3c81640ae049, 0x1b0b05181c40d2049, 0x6781bc09e04b, 0xd646a6c19804c, 0x14409e04d, 0x1c40a204d, 0xa804c8258124033015c04e, 0xd646a6c19c04e, 0xd7a6b1c1a8054, 0x6c281a8054, 0xd7a6b1c1ac056, 0x6c281ac056, 0x600218100058, 0x35e9ac706b03500f2059, 0x1b2059, 0x1f40ea05d, 0x2040fa05d, 0x1ba05d, 0x1be05f, 0x1fe0f907883a01c20d805c02800e0060, 0x22d08003841b80d80680248114060, 0x1fe0f907403841b00d005f82e0140060, 0xf004001c20de06a8340140060, 0xf003fc1c20dc06c0340140060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0xf004001c20de06e0340140060, 0x1b6711684001c20d806a8340146060, 0x9601c2061, 0xd85828c0cc064, 0x6cd8146064, 0xd6065, 0x3727b3707c03980f0066, 0xd6067, 0x353412807c8304172068, 0x1b0b12e028c0f2069, 0x1d2069, 0xfa06b, 0x37ac06b, 0x1da06d, 0x1de06f, 0x7c02000f1077033415a070, 0x6d9c4c825812407c02000f2074034015a070, 0xd8589904b02480f804001f20f20788324160070, 0x26412c09203e00ff07c83c4192070, 0x7c02000f107703b01a0070, 0x542070, 0x4081f40f2071, 0x1b0b05182040f2071, 0x7883b41d2071, 0xa801e2071, 0xfa073, 0x6f5b726073, 0x1ea075, 0x1bd607c03981c8078, 0x6d9c1f0078, 0x1f2079, 0x1b0b07303900fc07c, 0xdeb6e4c0fc07c, 0xde06e4c1f807c, 0x1fe07f, 0x32c0d605b027812e086, 0x1bd607c82e416a086, 0x38c0e606b032018e086, 0x3724086, 0x146087, 0x324132089, 0x14608b, 0x8841b80bc050027412808c, 0x8b41b80bc050027412808c, 0x6b01d80bc05802b414608c, 0x2b413a08d, 0x27c12e08f, 0x36c1b207b03c81820be05b829812c092, 0x146093, 0x5a8274132095, 0x37413a095, 0x6d81ec0b805b82c814c096, 0x6b82dc132097, 0x2fc13e097, 0x10e83fc1f20d605c02dc146098, 0x6e01f00b905b02d0150098, 0x492098, 0x6d81fe0b805b828c13e099, 0x12c07801fe0f9078838413e099, 0x5c82dc16a099, 0x7c82e416a099, 0x6082e416e099, 0x7c82e416e099, 0x7c8304172099, 0x38010006082f8178099, 0x708364192099, 0x7c83841b2099, 0x13e09d, 0x6082f415a09d, 0x6082f416a09d, 0x37417a09d, 0x70837419a09d, 0x7083741aa09d, 0x7f82fc16e09f, 0x7f830417e09f, 0x7f83841be09f, 0x12c07001fe0f106082e015e0a0, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x1660a3, 0x10007f83e41d00d805f02e016e0a3, 0x6d81fe0f905f02e016e0a3, 0x1ca0a3, 0x1ce0a3, 0x1d60a3, 0x1e60a3, 0x33180a3, 0x6f5b47e0a3, 0x34820a3, 0x35ea0a3, 0x6d81ec0be05c02dc1640a6, 0x7a01f00e907303901900a8, 0x4b20a8, 0x4ba0ac, 0x6082f416a0ad, 0x7883b419a0ad, 0xa804c825812403381980ae, 0x7f82fc16e0af, 0x7f830417e0af, 0x7f83c41de0af, 0x1820b1, 0xdb389201e20b1, 0x4ca0b4, 0x7c82e416e0b5, 0x7c83041720b5, 0x6082fc1720b7, 0x7c83041720b7, 0x7f83dc1ae0b7, 0x7f83e41ee0b7, 0x7e02000f907b03d01b00b8, 0x12e03e41820b9, 0x9741da0bd, 0x3fc1be0bf, 0x3fc1de0bf, 0x3fc1ee0bf, 0x7c83c41d20c9, 0x7281980cb, 0x7f83841be0cf, 0x7f83c41de0cf, 0x3c41c20d1, 0x3e80fc07c03d41c80d4, 0x7c83841b20d7, 0x7f83841be0d7, 0x3fc1de0df, 0x1b66d8583a81cc0e4, 0xdeb6c2c1cc0e4, 0x37ae119, 0x410129, 0x37ae129, 0x37ae12f, 0x412135, 0x37ae135, 0x37ae137, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae179, 0x43a197, 0x45a199, 0x462199, 0x4421ad, 0x4521af, 0x4581af, 0x4581b3, 0x4421b5, 0x43a1b7, 0x4581b7, 0x4581b9, 0x4381c1, 0x4401c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4521c7, 0x4421cb, 0x4521cf, 0x4381e1, 0x4401e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x4521e9, 0x4381f1, 0x4521f1, 0x4581f1, 0x4421f5, 0x4581f9, 0x9704b0248, 0xa844ba249, 0xa804b8258, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x37adb67, 0x663413801c, 0x663413c01e, 0x6a68180040, 0x21803c01c, 0x26010c018, 0x663413c09c, 0x92009, 0x218082021, 0x218042019, 0xd4e68fc190048, 0x3535a3f, 0x32009, 0x66341c20a1, 0x26010c009, 0x46013008601c008002c014, 0xc00540218080028, 0xdb3030010c040, 0x23009804301e40b0035, 0x2300980430160070035, 0x52009, 0x69034260b605a006402e015, 0x5b02d01580a805181a0068019, 0xdebea6c15a0a304681f406a019, 0x1bd605c826010c041, 0x96014602c, 0xd6383e41b20c00518104070020, 0x6a6c2000e806c03401800ad05182600fc070030017008203f01c00d405a008, 0x1bd7db389741fe0c8060028c13008602080e006a015, 0x3617a130a003601800b8056828c13208003f012008203601a00b4040018, 0xdb3ec2c3e00f907403601a00b805182800e0060, 0x1ac8d4d87381fe0ee070832811204e, 0x6a68168034, 0x6a6816c036, 0x2900710340160092044, 0x2500a803400e0052024, 0x2500a803400dc052024, 0x2300980430160070037, 0x36160a805180e005a029, 0x37ae04f02480bc04000c, 0x36160a303c816009e049, 0x460130058010006402c014, 0x4a015006801c00c0052026, 0x46013005801c0080032016, 0x4600b0038010006402c014, 0x46013005801b80d4040019, 0x4a015006801c00b4052017, 0x46013005501c0080032016, 0x97023009804301800b0040, 0x6b1c2300f90708364146049, 0xdeb81a00b004d02480bc05a020, 0xe703fc1e20e1067831811c04e, 0xd8588b42000d806a8340146060, 0xa804001a008203c01c00a4048020, 0x1b67cc68500180080039010407002d, 0x10007603841b00cd06202740c004c, 0x1af4d1f85201ac0d40670330190008, 0x45a10007f83841b00d004e0248114060, 0x6f5c1800ad05402000d004101c00b4052020, 0x4001d80e106e036019c0cd05002300c004c, 0x6c2c1f20e806c03001700a30380104078038, 0x6f075340e106c034016c0a3040818008203f, 0xff07083601a00c105c026412408a0440180080018, 0x23010007083701a00bc04e826011806001c0080032016, 0xb401a006, 0x1680a404a006, 0x1a806402a006, 0x2a80d402a006, 0x1a80b404a006, 0x23009804301e40ae038, 0x46013003701a807c032014, 0xcf307802000e106b83541a0060, 0x13405a01d007803801a80b4028006, 0x4041e20e1, 0x1b66cf404a015006a03400e005a029, 0xfe07e03c41c20a3, 0x6d981f80f107082e01500a3, 0x6a6c3c00ff07883841b00a304e81a00c0049, 0x3f01e20e105c02a0146029, 0xfc07c03c41c20b805b82a0146040, 0x36cfac7d1f87a02000f807083641820b8054028c080037]
def ts : List Step := [⟨0x1c107e03e01e20e105c02a0146040,62,0x14002d02ce015804a8061018a0564089811e023a026808d80e801a8039401e00a10138028c0c701a5025a0508096014402600520099813a026e04e409c011a033c03d406580d201de03c807e016201f205400d000a401fe04840aa81510092053c0b280c9017e068403401a401f6053402501a3⟩, ⟨0x7e03e01e20e105c02a0146040,51,0x29400d006b003e01b403480b7016c0368015806700ca02ac0a6014a00c4040007380e602b601c4076007800f2069803401a4017e067807d816201f205b807f8126025605540d0814d009403040a98151009203d806201a001ea05940d180c9⟩, ⟨0xdb3e79c4b01c007e03e41e20e106c03041700b4051810007803801a8080028008,53,0x12001e000c002819d0032021405e80b6022005300a4810002be05080730015022c02840ad8157013a0454089807300b201d403b007901dc04680cf00f8019003240b100f902a005480aa00fc014805b8092012602aa053c060006800fa068007d814d⟩, ⟨0x36cfac711683fc1e20e105181800b2019,11,0x47401b80a10146050808d019e01f8058807c8096⟩, ⟨0x1f80f107082e01500a304c8164080019,37,0x1a802d6039c07300ac02b601c404e807500ec01e409d01a9003e00d00af01610234067807c00c802c403e405200ff034201280a88049018001f40d381a002ca068c0648096⟩, ⟨0xfc07883841700a805182640b2040,38,0x4d80890158068803d815b02be040003a00ca0294064c01581aa0234067806580d202c403e40a9015401f8068005200ff0342054c0a88049029e05340250165034603240d38096⟩, ⟨0x7e03c41c20b8054028c0b2040,25,0x113014201e403d813a020006a40a5015a01b406ac04b011a033c058807c81a0014803fc0d08151009205940d180c9⟩, ⟨0x1a4008c04001f20c105c02d81500a4050026010c06002c010006e019,13,0x5f004204e00bf007702020400012002f030406140bd015e⟩, ⟨0x1b67d85e8fc4b024907f83e41e20e106c03041700ad0518264080008,25,0x116031a03a40b980ea023004740ad80ba0140028406e014b00f801ec02a011a033c03f00b100f9014805b80948155⟩, ⟨0x37afa9b12e09603c00ff07c83c41c20d80518264040008,18,0x3808b011e03a408c015b02ae028005080dc023406780b100f902a803f0052016e⟩, ⟨0x36cfa9bcf389604920fc07c83c41c20d806082e014609902c0100040008,42,0x41818c011605dc0c3815f01720458056015b013a016403a807901dc04ec0a181af016c053008001ae0234067807c016201f2054007d815202a803f00d000a402dc04a40aa815302a2053c0a680c0⟩, ⟨0x1b67d4de79c4b024907e03e41e20e106082e014609902c0100040008,2,0x7201b0⟩, ⟨0x7e03c41c20b8054028c080019,26,0xd8803b035a05780b0819e01de058807c80a401fe04840aa81a1009201a003e81a70340059406480fb029a01280d181ac⟩, ⟨0x3f01e20e105c02a0146040,39,0x63407480ea023004740ad80a0014201d0065000a00f6064c08000e40294056801581b2034e059408d019e0192032c06900fc02c403e40d000a401fe04a40aa81a1029e053402501a3⟩, ⟨0x1bd7d4d89603c00ff07c83c41c20a304c80c0040008,20,0xc0040045808f01d204600ad81570140028406e011a033c058807c815401f802900b700e4⟩, ⟨0x37afa9bcf389604900ff07c83c41c20cc05c02c014609d04c80c0040008,44,0x21202cc0af80d3011a0210013800502e8015c08c808f000c004008b808b033c03e00b100f902a003ec0a9015401f805b80a98151029e0534072013d028004c009f0146028204b80a181b40076056401e00c9⟩, ⟨0x6c2f3ce2290a004001fe0f106783341800ad051810407801f,12,0x8801f801e80b100ae04640a800fb02ba03240980146⟩, ⟨0xdebea6f3ce25812403fc1f20f107082e01600a304e8264082008,35,0x440030190011e06d808100e9036a0564067803c033c058807c815401f80290094008200a003040a9815101ec031007a816e01c805040da015d01920170080014a⟩, ⟨0x36cfa9bcf389604900ff07c83c41c20b80518264082008,61,0x188011e05f002a80d001ae031c0af8028005204580108173001801f8020806801b600380ad8156036e042001d811a01e003c40b100f902a003ec0a9015401f80290094014f029a0140060815302a203d806200f502dc039009e0130027c05180a08134027e04b80a181b402ba032402e0155⟩, ⟨0x37afac7d09896036c1b407f82e014609c04c81e0082019,25,0x5d00c40074010802c00180260020806801b600380ad815601f203ec094015d01920140060815301ec031007a816e⟩, ⟨0x1a130db03fc1f20b8051810407e01f,5,0x6801e800f803980fb⟩, ⟨0x1b67d4de79c4b00ff07c83c41c20b80518264082008,35,0x53008000b600c001f80180044008406e80ac803c037200ac0dc0134026604fc0a001b4025005540a6805c02ba032404100500182054c0a880f6018803d40b700c0⟩, ⟨0xdb3ea6f3ce25807f83e41e20e105c028c132041,34,0x20806800fc03cc04e809b022c057c0ae01bb01c804680cf00fb02c403e40a9015401f802900940155029e05340ae80c900a003040a9815101ec031007a816e⟩, ⟨0x6d9f5379e712c03fc1e20e105c028c132041,45,0xd5026a043806b018901240240044008702e4040001a006600d001b804b018b0082025004000bf037804680cf00f001e403e407e00fb014804a00aa814d01760574064808200a003040a9815101ec031007a816e⟩, ⟨0x1b67d858300146079039010405a019,8,0x31600cc04000f501ec03e40940155⟩, ⟨0xd0989602800ff07c83401700a3040018008203c,9,0x680080010407d816e029e05740648082⟩, ⟨0x1b67d63e79c1fe0f1070830016c0a304c018008203c,20,0x20c0158098807200b601cc0d4804202f400c4034015001f604840940155029a05740ad00c9⟩, ⟨0x3537a3f0a405001fe0f907883841800b805b828c0e006002080f0070019,23,0x2840a10035026a057c07a0116015801cc0c8804202de04680cf016201f205480aa00fc02a605440ae80c9⟩, ⟨0x36cfa9bd1f89904b024811687c01fe0f90788384146070,22,0xc701a2030c02b00af80b2016804680cf00cb01a403e00a9015401f80290090815502a204000a50142⟩, ⟨0x6d9f537a3f132096045a0ff07c83c41c20b805b828c130070,13,0xa1023a047006c01450384050808d019e02c403e405200da⟩, ⟨0x1f80f107082e01500a3,66,0x800050116021802c81570162057c08200eb022802d007e8147026a070c03200300382043c0e0007e037e02fc0df01000294058c0ad00da037a0140041015d036602ec060814f02a605340a8804a0092068c094812802aa068408d019e01ea032407800f201ec03e40a800fb02a4055007e00c4034002900b700ff⟩, ⟨0x36cfa13cf389741fe0f107083001720a304c018008202d,40,0x2c805c4012811602b205c00160062021407000b1815a0234067807d812100a0010c03f009802de02fc03f818b0250055407c80bb0182054c07b00c401ea05440b0014f00de05740648100⟩, ⟨0x1b67d0983fc1e20e105c82a0146041,48,0x31c04c401e005602b2041801f007200d000fc07001c502de053005f80b600fe01f8039818b0094010c05d817b0182054c0a88160029e04680cf00f50196034807b00f902a003ec06200a402dc01bc0ae80c9010403fc0940155⟩, ⟨0xdb383fc1e20e105c82a0146041,45,0xa3012204c404b000900b0060001500bf0208041806e810a00b405d80ba800100040544022819602a605e00c1817b02fe01340b4804a029a0718090812302aa04680cf00f001e202900b700ff00de01700ae80c9⟩, ⟨0x3f01e20e1054028c130041,69,0x19c0284024c098819a00b002a0083010a00b4064803980010122025805300c3008406580c20180014e02a40568047031e00b80bc018302fe067c08001280242048c0a5016d0054036808d019e01e003c4064014e02a003ec052016e00de01700ae808201fe013402400c9029a053c0b0015102a6047c0e381c4034003d407b00f7⟩, ⟨0x37260f805401a008203801a80b4052020,6,0x408123031405e0022804e⟩, ⟨0x1bd607c03001500a3,6,0x5f005201ea03d80b700ff⟩, ⟨0x6d981f00b9054028c132041,26,0xcb000202f005fc09181ca02ec037402f01c9019005b8037805c02ba020807f804d009003240a88153023e03d407b00f7⟩, ⟨0x1f80f107082a0146041,30,0x258179001001140bb006301c003780e581c802c00544026816902a6012008f81c70104017007a80c901ec03dc07d81a002dc03fc03781c4⟩, ⟨0x104846016809804301f406e0350168090032006,10,0x5809702b2005c0cd8197032a013c0af0125⟩, ⟨0x1bd607c83c41c20b9054028c0fc040,49,0x19401d4033c0730156012200700c20164000007340af0122009805d8080002a033e01140a8810d02220384026806302a6059802400c6017803e80610120015c055408d019e01ea03d807c80c8019205380a800fb014805b807f806f⟩, ⟨0x4a01f20b9054028c080029,9,0xaa02b005440a9817b009a05b807f806f⟩, ⟨0x1ac708c03c41c20c1056828c13008c03000e006a016,15,0x65007500e602ac024000e018402c804680cf00f901f805780ad00c9⟩, ⟨0x7c83c41c20b9054028c0fc040,39,0xb004b8159002e0664011816a00000740027816c018201a0031010002b4054c086810b022203840a6815102ca012802481cf024c048409181ce01ea032407b00fb014805b807f806f⟩, ⟨0x37afb67d4d83fc1f00f107083041720b4054028c130035,34,0x688026021c04300e800d902d804d809a8132020006a4049014a02d006680ad00da0192034807800f801f8029007f806f024202fc060815302a203d806200f5⟩, ⟨0x4d016809903a00f007003701a80b4032017,3,0x67400d8000⟩, ⟨0x13405a01d007803801a80b4032006,2,0xce8197⟩, ⟨0x1a14cf389744922290f804b82000ff078834017a0a004400b404c025,11,0x4c08300b0002c02d405d0053008c04480a58100⟩, ⟨0x37afb67d63e79c4b024907f83c41c20d806082d014608803c81d008003801b806402c014,48,0x16e01b405b00ab0298075403d014100e60284011011d000801ac04901470274029401b01a9003400600c0811a033c03f00b100f902a002900908124024e04ac0af00c903a8013c060815301ec031007a8062029a03ec093016e⟩, ⟨0x1b0b12e096014607d03c816006e019,5,0xb7006402d8055814c⟩, ⟨0x1bd7db3ea6f3ce25807f83c41c20c105c82d014609903c81d0080019,39,0x330073016c0200075c0a0009f01d40558048001c003c007c0eb01d3007600e001d0039023403f00b100f9014801bc093004f00c403040a9815101ec031007a816e00d0037c07d814d⟩, ⟨0xdebea6f3ce26412c09203c210007f83841820bc056828c13207903a00dc06a015,51,0x34045008c002802380818003016c00400cc00b80116024003800af01d203a804c80ce01980054067805902b6055c08280ec00e6038809d812f028605000b100f902a803f00a800fb024804a8083804f0182054c0a880f6018803d40b70021⟩, ⟨0x1b0bd1f8a804c825812407801fe0f107083301820bf05182640f2058,15,0x57c0be80e3011c02840828113023406780b100f902a4055007e00a4⟩, ⟨0x37ae26412407801fe0f807883841ba0bc05682a014609d04c81d00b004001e00e006e028,46,0x8e8092014201a8071806c01fc02b00590146028804e403d01da016c02e00380051011603a404c811a033c03e00b100f902a803f0052016e01fe04ac0b280bf009003240a7814d009403040a98151009203d806200f5⟩, ⟨0x6f5c4c82480f003fc1f00f107082f015a0a8051827413209404601d00b004001e00e006e028,14,0x7101130274028806681db023406780b100f9014803fc0b280c9⟩, ⟨0x358e1e007f83c41c20a304e018006a015,11,0x27804800ed0040056c0ab011a033c03f00b100f9⟩]
def os : List (Nat × Nat) := [(422,0x1c107e03e01e20e105c02a0146040), (423,0x7e03e01e20e105c02a0146040), (424,0xdb3e79c4b01c007e03e41e20e106c03041700b4051810007803801a8080028008), (425,0x36cfac711683fc1e20e105181800b2019), (426,0x1f80f107082e01500a304c8164080019), (427,0xfc07883841700a805182640b2040), (428,0x7e03c41c20b8054028c0b2040), (429,0x1a4008c04001f20c105c02d81500a4050026010c06002c010006e019), (430,0x1b67d85e8fc4b024907f83e41e20e106c03041700ad0518264080008), (431,0x37afa9b12e09603c00ff07c83c41c20d80518264040008), (432,0x36cfa9bcf389604920fc07c83c41c20d806082e014609902c0100040008), (433,0x1b67d4de79c4b024907e03e41e20e106082e014609902c0100040008), (434,0x7e03c41c20b8054028c080019), (435,0x3f01e20e105c02a0146040), (436,0x1bd7d4d89603c00ff07c83c41c20a304c80c0040008), (437,0x37afa9bcf389604900ff07c83c41c20cc05c02c014609d04c80c0040008), (438,0x6c2f3ce2290a004001fe0f106783341800ad051810407801f), (439,0xdebea6f3ce25812403fc1f20f107082e01600a304e8264082008), (440,0x36cfa9bcf389604900ff07c83c41c20b80518264082008), (441,0x37afac7d09896036c1b407f82e014609c04c81e0082019), (442,0x1a130db03fc1f20b8051810407e01f), (443,0x1b67d4de79c4b00ff07c83c41c20b80518264082008), (444,0xdb3ea6f3ce25807f83e41e20e105c028c132041), (445,0x6d9f5379e712c03fc1e20e105c028c132041), (446,0x1b67d858300146079039010405a019), (447,0xd0989602800ff07c83401700a3040018008203c), (448,0x1b67d63e79c1fe0f1070830016c0a304c018008203c), (449,0x3537a3f0a405001fe0f907883841800b805b828c0e006002080f0070019), (450,0x36cfa9bd1f89904b024811687c01fe0f90788384146070), (451,0x6d9f537a3f132096045a0ff07c83c41c20b805b828c130070), (452,0x1f80f107082e01500a3), (453,0x36cfa13cf389741fe0f107083001720a304c018008202d), (454,0x1b67d0983fc1e20e105c82a0146041), (455,0xdb383fc1e20e105c82a0146041), (456,0x3f01e20e1054028c130041), (457,0x37260f805401a008203801a80b4052020), (458,0x1bd607c03001500a3), (459,0x6d981f00b9054028c132041), (460,0x1f80f107082a0146041), (461,0x104846016809804301f406e0350168090032006), (462,0x1bd607c83c41c20b9054028c0fc040), (463,0x4a01f20b9054028c080029), (464,0x1ac708c03c41c20c1056828c13008c03000e006a016), (465,0x7c83c41c20b9054028c0fc040), (466,0x37afb67d4d83fc1f00f107083041720b4054028c130035), (467,0x4d016809903a00f007003701a80b4032017), (468,0x13405a01d007803801a80b4032006), (469,0x1a14cf389744922290f804b82000ff078834017a0a004400b404c025), (470,0x37afb67d63e79c4b024907f83c41c20d806082d014608803c81d008003801b806402c014), (471,0x1b0b12e096014607d03c816006e019), (472,0x1bd7db3ea6f3ce25807f83c41c20c105c82d014609903c81d0080019), (473,0xdebea6f3ce26412c09203c210007f83841820bc056828c13207903a00dc06a015), (474,0x1b0bd1f8a804c825812407801fe0f107083301820bf05182640f2058), (475,0x37ae26412407801fe0f807883841ba0bc05682a014609d04c81d00b004001e00e006e028), (476,0x6f5c4c82480f003fc1f00f107082f015a0a8051827413209404601d00b004001e00e006e028), (477,0x358e1e007f83c41c20a304e018006a015)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 422 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x1514527148c50512f44bc12cc4af129849a124046c11a045c116044d11204460fe83ef0fa43de0f583d40f0034c0ce43320cc031d0c482f50bcc2ef0ba42e80b902d30b282c10ac82ab09f025f097825b092c24008e023108ac1f807c01ce060c16e052c10103fc0d303440ce03340c1 else (if page<2 then 0x2b8cad82a6ca9a2a64a972a44a8f2a14a61297ca4828dca322880a1226bc99f2624980257095a253494724b491c2448910243890c24248f023588c8230089621ac8652188860217c85c211c81a202c8071fb87d21ef87bd1d5c6ba1ac06a91a786841890621185857b15a8563157c54f else 0x405500c3fb8fea3f7cfd73f44fba3ee0fb63e94f8d3db0f623d78f193c40f083bfceee3ba8ed53b20eba3a88e943a04e6537fcdfd37ecdf937e0df63780dc836a4d873608d813600d7735d4d5e352cd4934d4d333274c9930d4c2a309cbb32e80b812dfcb792dd8b6e2ce4b052be0ae8)) else (if page<5 then (if page<4 then 0x4f7d3db4ed537d4df137b4de93794ddd3764dd536f4db936d4d953614d813294c9d31f4c713074c153024bfd2fd4bd12e44b752d74b512d04b3d2cd4b212af4aad2a74a7d29c4a21282499124848ed20c48191f446dd1a5468519e466117c43c107b41b5068413502d40910234075018 else 0x5e697755d9d75d5d4d7525d4574f5d397425cfd73b5cd97335cb572c5c9170c5c2d7015bd16955a216755971655594164858d162f58855bb56e55a1563558b55f557055a5566551954153454d0533d4c552c14aa523948a521548351c14685199458515944c511544450f14335099422) else (if page<6 then 0x7239c8c7225c677189c5f7169c54712dc2970a1b116c119e466f99ae66b1954654594f64f991f645590364098d663558ae627d890620d87d61e987661a98666195861613d84d60dd8365fe97ef5fb97ed5fb17e95fa17e75f997d55f497cf5f1d7b85ed97b55ec97a35e7d79e5e7579b else 0x809e025808e01f8009feb7fa1fdd7d51edf7b1deb27a41e8a7a25e8479d9e5e7961e3078b1e107835dd476c1da37665d8975add61743dd017309cc172a9ca97249c91))) else 0; (w >>> (14*(i%64))) &&& 16383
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
theorem origin0Pg320 : ∀ k : Fin 22, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6140 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 342) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6140 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6140) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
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
theorem origin2Pg342 : ∀ k : Fin 27, 6176 ≤ seedRef (342+k.val) ∧ seedRef (342+k.val) < 6576 ∧ seedMask (342+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (342+k.val)-6176) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 342 ≤ i) (hi : i < 369) : 6176 ≤ seedRef (i) ∧ seedRef (i) < 6576 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6176) := by
  have h := origin2Pg342 ⟨i-342,by omega⟩
  rw [show 342+(i-342)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6176 ≤ i) (hi : i < 6576) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-6176) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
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
theorem origin3Pg369 : ∀ k : Fin 2, 6576 ≤ seedRef (369+k.val) ∧ seedRef (369+k.val) < 6658 ∧ seedMask (369+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (369+k.val)-6576) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 369 ≤ i) (hi : i < 371) : 6576 ≤ seedRef (i) ∧ seedRef (i) < 6658 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-6576) := by
  have h := origin3Pg369 ⟨i-369,by omega⟩
  rw [show 369+(i-369)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6576 ≤ i) (hi : i < 6658) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3) (i-6576) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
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
  simpa only [show 6576+(i-6576)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt3 (i-6576) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg371 : ∀ k : Fin 2, 6893 ≤ seedRef (371+k.val) ∧ seedRef (371+k.val) < 6993 ∧ seedMask (371+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (371+k.val)-6893) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 371 ≤ i) (hi : i < 373) : 6893 ≤ seedRef (i) ∧ seedRef (i) < 6993 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-6893) := by
  have h := origin8Pg371 ⟨i-371,by omega⟩
  rw [show 371+(i-371)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6893 ≤ i) (hi : i < 6993) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8) (i-6893) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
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
theorem origin12Pg373 : ∀ k : Fin 24, 7188 ≤ seedRef (373+k.val) ∧ seedRef (373+k.val) < 7588 ∧ seedMask (373+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (373+k.val)-7188) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 373 ≤ i) (hi : i < 397) : 7188 ≤ seedRef (i) ∧ seedRef (i) < 7588 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (i)-7188) := by
  have h := origin12Pg373 ⟨i-373,by omega⟩
  rw [show 373+(i-373)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 7188 ≤ i) (hi : i < 7588) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12) (i-7188) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  simpa only [show 7188+(i-7188)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt12 (i-7188) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg397 : ∀ k : Fin 16, 7588 ≤ seedRef (397+k.val) ∧ seedRef (397+k.val) < 7988 ∧ seedMask (397+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh13) (seedRef (397+k.val)-7588) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 397 ≤ i) (hi : i < 413) : 7588 ≤ seedRef (i) ∧ seedRef (i) < 7988 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh13) (seedRef (i)-7588) := by
  have h := origin13Pg397 ⟨i-397,by omega⟩
  rw [show 397+(i-397)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 7588 ≤ i) (hi : i < 7988) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh13) (i-7588) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  simpa only [show 7588+(i-7588)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt13 (i-7588) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg413 : ∀ k : Fin 1, 7988 ≤ seedRef (413+k.val) ∧ seedRef (413+k.val) < 8077 ∧ seedMask (413+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh14) (seedRef (413+k.val)-7988) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 413 ≤ i) (hi : i < 414) : 7988 ≤ seedRef (i) ∧ seedRef (i) < 8077 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh14) (seedRef (i)-7988) := by
  have h := origin14Pg413 ⟨i-413,by omega⟩
  rw [show 413+(i-413)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 7988 ≤ i) (hi : i < 8077) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh14) (i-7988) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  simpa only [show 7988+(i-7988)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt14 (i-7988) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Pg414 : ∀ k : Fin 3, 8128 ≤ seedRef (414+k.val) ∧ seedRef (414+k.val) < 8177 ∧ seedMask (414+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh16) (seedRef (414+k.val)-8128) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Eq (i : Nat) (hl : 414 ≤ i) (hi : i < 417) : 8128 ≤ seedRef (i) ∧ seedRef (i) < 8177 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh16) (seedRef (i)-8128) := by
  have h := origin16Pg414 ⟨i-414,by omega⟩
  rw [show 414+(i-414)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Lift (i : Nat) (hl : 8128 ≤ i) (hi : i < 8177) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh16) (i-8128) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  simpa only [show 8128+(i-8128)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt16 (i-8128) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Pg417 : ∀ k : Fin 5, 8177 ≤ seedRef (417+k.val) ∧ seedRef (417+k.val) < 8232 ∧ seedMask (417+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh17) (seedRef (417+k.val)-8177) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh17]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Eq (i : Nat) (hl : 417 ≤ i) (hi : i < 422) : 8177 ≤ seedRef (i) ∧ seedRef (i) < 8232 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh17) (seedRef (i)-8177) := by
  have h := origin17Pg417 ⟨i-417,by omega⟩
  rw [show 417+(i-417)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Lift (i : Nat) (hl : 8177 ≤ i) (hi : i < 8232) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh17) (i-8177) := by
  simpa only [show 8177+(i-8177)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt17 (i-8177) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<8232, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State17) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs373 : i < 373
  · by_cases hs369 : i < 369
    · by_cases hs342 : i < 342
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
    · by_cases hs371 : i < 371
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs413 : i < 413
    · by_cases hs397 : i < 397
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
    · by_cases hs414 : i < 414
      · obtain ⟨lo,hi,eq⟩ := origin14Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin14Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs417 : i < 417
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
theorem osLen : os.length = 56 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh18) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 56, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh18]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<56) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<56) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State18]
  by_cases h : i<8232
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-8232 < 56 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-8232) hj
    change Sat f (wantedMask (i-8232))
    rw [q]
    exact outGood f good _ hj
