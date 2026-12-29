import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x83408802400a0030010006, 0x84408802400a0030010006, 0x86408802400a0030010006, 0x1a9a07002000c2058028013c09a0300100038010006, 0x84408802d0148050010006, 0x7401a006, 0xb401a006, 0x13401a006, 0x6c281f20e006b0264100068030814001a006, 0x8440a0030010005401c006, 0x7802000e4071035014009e04d014808001c006, 0x1a9a06601c80d4050027813409202d0148080028006, 0x2a807402a006, 0x19805c0280132096044007402a006, 0x2a80d402a006, 0x1a9a06602000d006102c014009e04d02480c0040006, 0x4900e002000a404a006, 0x11404a006, 0x26812408a006, 0x2a812408a006, 0x2a813408a006, 0x6c2b53419806602e016a09904b022008a006, 0x29006802c0134092006, 0x53019806c030815409a006, 0x10e007, 0x3c010007103701a00a00300100038018008, 0x8440a00300100038018008, 0x8540a00300100038018008, 0x8640a00300100038018008, 0xf004001c40d004f0178080018008, 0x2920e006601840b8058028013c09a0490180080018008, 0x52009, 0x1a9a09602b00e40700330190098030013809001e00c, 0x38010006102e01600a003c010007402800c, 0x8300b803c010007402800c, 0x4b015803c01680a804800c, 0xd0904b015806c01800a804800c, 0x10603300d8050027013408800c, 0x11a00d, 0xbc03e00f, 0x13c03e00f, 0x9500ac04e00f, 0x13c05e00f, 0x11e00f, 0x2a807302c0154088014, 0x6c282000f9070030417008702000d4030015, 0x12a015, 0x1b0a11682e01400880438164092018, 0x6c283300b80438164092018, 0x33181f108003c41d00e506683241820b805482640e0018, 0x4620d806802e01600a004c823010e018, 0xcf3035c1920b8053023810e018, 0x19e60cc02e016a0a004c823c10e018, 0x6c03181700a604f826410e018, 0x6601aa0b804f826410e018, 0x3920d806802e01600ad050026410e018, 0xcc035c1920b8050026410e018, 0x10007c83a01ca0d505c026410e018, 0x8b41f20d505c026410e018, 0x67983300d806a82e010e018, 0x3601a00b805802801320940470230110018, 0xcf306601700a004b0250110018, 0xcc03601700a004c8250110018, 0x23105c02d014009c04c8258110018, 0xcc03541700a004c8258110018, 0xcc03601700a004c8258110018, 0x6a68130018, 0x3a01ca0d806803241700b00548280132018, 0x3e41e60e806a82e0132018, 0x6798142018, 0x492018, 0x6a6803c01c, 0x679813801c, 0x4b824807000f405a01d, 0x3534248070030007a01d, 0x5801c0080030816009a01d, 0x30817409a01d, 0x3081740aa01d, 0xcf3028813c01e, 0x85419c06e030813c09801f, 0x361416007c83801ac09904001840a001f, 0x1bd6d0906b81e00eb054821c1000500278134052020, 0xb00380100079030815c09e020, 0xb0038010006102e01600a0020, 0xb0038010006102f01600a0020, 0x6a680c2021, 0x4a00d003801800a404c024, 0x4001e40e406a034019c0c204901c00c0052024, 0x2e012807802000e206702800e0052024, 0x1a9a04c821c05a025, 0x1dc0ce027, 0x6798170028, 0x1bd6d4d02640e2064030816005e029, 0xbc02000f206802c015406a029, 0x1bd60a403981c80580280124088029, 0x29007102c0124088029, 0x2900790308124088029, 0x348194092029, 0x34819c092029, 0x1bd607801a4092029, 0x2c4092029, 0x12405c0152080038819409a029, 0x5c01e0080038819409a029, 0x54829c14a029, 0x7482a414e029, 0x2e016c07802000fe07c03881a00ce02c, 0xd4d06b01d80b0055029011802c, 0x6a6815802c, 0x6a684620e6072030416a02c, 0x4ba02c, 0xcf3050018008002080e005e02d, 0x5c01e008003881a009a02d, 0x37ac0f007201b409a02d, 0xd0906b81dc0aa054823810e02e, 0xd0906b81dc0c1054827c10e02e, 0x34241ae07582a410e02e, 0x6b81dc0be057829811c02e, 0x684815c02e, 0x3881bc09e02f, 0xa800e2031, 0x1bd6078833410e031, 0x6848158031, 0x3c41a2031, 0x6a68168034, 0x4ca034, 0x19406a02f412a035, 0x4b221407801e40e206a03401840b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x2f008003c81cc0d0038, 0x3520ff07883a01a00c105c021c0e0040, 0x4580ff07883a01a00c105c02800e0040, 0x8a02000c105f02e010e040, 0x2480e004001c00c105c0274132040, 0x6a6838010007c82f8132040, 0x6a6838010005e02e0140040, 0x4900e507002a414a040, 0xf907403941820b805782b4152040, 0x4900fd070030417a040, 0x6a68180040, 0x26412e09201c0040, 0x4081e40c2041, 0x1bd607802040c2041, 0x1bd6dc982040c2041, 0x3e41e6041, 0x29006702c0140092044, 0x2900710340160092044, 0x18a045, 0x2900680308160092046, 0x18e047, 0x6a68190048, 0x1bd612c85201cc0e403301600a0049, 0x1840a2049, 0x1a9acf30380100068030815c0aa049, 0x3081640aa049, 0x3c81840b2049, 0x10007883a01a00cd06402e015a0a9050021c0e004c, 0xe607101d60d0066832011804c, 0x22107f03f01e40d0066832011804c, 0x6b1819804c, 0x1840a204d, 0x3081740aa04d, 0x3881b40ca04d, 0x5c01e008003e81c40d004d, 0x96419a04d, 0xe703b81ae0cf065027c10e04e, 0x6b1839c0eb06f034010e04e, 0xe703b81a00cf065031811c04e, 0x6c2819c04e, 0x1840a204f, 0xcf305801c0080030815c0aa050, 0x1b0acf305801b20c904c82000c2050, 0x5c01e008003881b80d0050, 0x1c40c2051, 0x1a2051, 0x6c281a8054, 0x6c281ac056, 0x3c81840b2057, 0x3c81dc0ce057, 0xd85072019a0c904381e40c2059, 0x36140f906b02640c2059, 0x1b2059, 0x1f40ea05d, 0x36159e6047821c0c205f, 0x1fc0ee05f, 0x1be05f, 0x3534060, 0x6c281f20d904c82000d0061, 0x4081f40e2061, 0x4081fc0e2061, 0x6f581e00e607202040e2061, 0x1bd6dc982040e2061, 0x4081f40f2061, 0x4081fc0f2061, 0x37ac0fe07e02040f2061, 0xd8567982c00f906c8264100061, 0x1bd607c03c0102061, 0x1bd6dc983e0102061, 0xd8503e4192061, 0x1bd607303900cc064, 0x162064, 0x1ca065, 0xe6067, 0x1d2069, 0x20503f01f00e406a, 0x37ac06b, 0x2040fa06d, 0x1b0a047821c0e206f, 0x11484001e20e50648318110070, 0x11804001f80f907903c41d00d005c02c0144070, 0x1bd60748324152070, 0x7c02000f10728334152070, 0x780380152070, 0x7c02000f107603a01a0070, 0xa801e2071, 0x1e6073, 0xdeb03f81f8073, 0x1bc007e03e00f8078, 0x1bd607883a4152078, 0x1bd607c03981c8078, 0x1bd607f03f01f0078, 0x6f584420e607202880fc07c, 0x202081, 0x152086, 0x8a41ae0cf0530258110087, 0x8a41a00b0050025c118087, 0x8b41a00b00538280118087, 0x27c11e087, 0x29c11e087, 0x31c11e087, 0x33c11e087, 0x4f826412e087, 0x19e6118834015a0a9050026412e087, 0xf8834019a0b0050026412e087, 0x6b826412e087, 0x29c12e087, 0x3cc1d00d70680324132087, 0x5782a414e087, 0x31c14e087, 0x1f20f106482e0152087, 0x12c02e0152087, 0x67832418e087, 0x6b833c18e087, 0x7581ec0de06c035c1a4087, 0x3ac0f306f03601ae087, 0x8c41a00b00500238118088, 0x8b41a00cd060827411c088, 0x114834019a0ad054828011c088, 0x12406601b00b8050026412c088, 0xe403541a00cd0648318132088, 0xd403a01700b00548298148088, 0x7201b00d00648318188088, 0x7201d00d00648318188088, 0x152089, 0x27412a08d, 0x2b413a08d, 0x33413a08d, 0x33415a08d, 0x1a208d, 0x8c41a00ad054827413208e, 0x12c88841fc0fc079033419008f, 0x1a208f, 0x15009903e81b407e03e01a80bc05c02d4164094, 0x4420f306c0354190094, 0x6a8274132095, 0x3ac0f306c035c18c096, 0x7201d00d50668324152099, 0x6c8354192099, 0x679813c09c, 0x6082f416a09d, 0x3bc0fe070037c19c09e, 0x7f830417e09f, 0x37c17e09f, 0x7e83e01e00e907303901900a2, 0x2a011603c81e20e807303901a00a2, 0x4580f207503981c80a2, 0x4600f207503981c80a2, 0x22107e83981c80a2, 0x22107f83981c80a2, 0x679b31a0a2, 0x1520a3, 0x6a01e20c905c02a414c0a4, 0x1a407202d01580a5, 0x3a41620a9, 0xf907983c41700a9, 0x7483941920a9, 0x7883a41920a9, 0x7883a41ca0a9, 0x7c83a41ca0a9, 0x6a81580ab, 0x1d60ab, 0x4ba0ac, 0x1e20b1, 0x1e60b3, 0x3f00f907983a01b00b8, 0x26412e09201c00c0, 0x8083e41e20c1, 0x1c407203501980c5, 0x8a41e00e006883381980c8, 0x7a01f00f007483981c80c8, 0x34419a0c9, 0x34419e0c9, 0x3c41a20c9, 0xdc903e41c00c9, 0x7281980cb, 0x7281a20cb, 0x1d60cb, 0x34419e0cd, 0x3c41a20cd, 0x3dc0fe07803bc1cc0ce, 0x3c41a20cf, 0x5401f007883ac1d00d0, 0xcf309701e20d1, 0x1e60d3, 0xdeb6c2c1cc0e4, 0x7e83c41da0e5, 0x1e60e5, 0x22107f03f01e40ea, 0x1da0eb, 0x1de0eb, 0x1fa0eb, 0x1fe0eb, 0x1ee0f3, 0x1fa0f3, 0x1fe0f3, 0xdeb6c2c1fc0fc, 0x41a129, 0x432129, 0x43212b, 0x42212d, 0x43212d, 0x418141, 0x420141, 0x408149, 0x410149, 0x41a149, 0x422149, 0x42a149, 0x430149, 0x41814d, 0x412155, 0x418161, 0x420161, 0x42a161, 0x430161, 0x41216d, 0x418171, 0x428171, 0x430171, 0x41a179, 0x420179, 0x428179, 0x442195, 0x438199, 0x440199, 0x450199, 0x45a199, 0x462199, 0x4621a5, 0x4621a9, 0x4421ab, 0x4421ad, 0x4521af, 0x4581af, 0x4581b5, 0x4401c1, 0x4621c1, 0x4601c5, 0x4601c9, 0x4421cb, 0x4601cb, 0x4601cd, 0x4521cf, 0x4601cf, 0x43a1d7, 0x43a1df, 0x4401e9, 0x4521ef, 0x4401f1, 0x4581f1, 0x4601f1, 0x4601f5, 0x4601f9, 0x542259, 0x34259e7, 0x347da13, 0x3535a3f, 0x3615ac7, 0x3725b0b, 0x37adbc1, 0x35340e1, 0x6a6810007103401540920300148090018006, 0x1c108003c81e20e80730390144070, 0x1a9a07302e0072018, 0x37ac14907303900fc07c, 0xdeb6a681e40f107303901700870408124082018, 0x37ac0e607201e40d2029, 0x1bd6d4d03e0102041, 0x1a80cc06402c015408802d0148090028006, 0x8003e41e20e807303901aa0b804c821c0e0018, 0xbc02000f206803281840aa038, 0xd8506602900b8050026412c0870340184092018, 0x1a9a07302e0150018, 0x331810007c83c41cc0e405c02a41400990308164092018, 0xd4d09202800f807303901800ac, 0x1b0a0a403301700a6050026411c0870340184092018, 0x3e01cc0e403501a4092029, 0x1bd7d4d0398170018, 0x1b0ad4d09641e00c9063821c10007903881a80d0038, 0x1b0ad4d09641e00d9064826410007903881a80d0038, 0x1bd6d856a681e00e806803241700a903c81a0070018, 0x35340f807883a01cc0e406802e0102018, 0x1bd6d4d08c01fc0fc07403981c80d00660324110087040015c070029, 0x353423007403981c80d006482e015a018]
def ts : List Step := [⟨0x6a684620e607203401700b00568238100018,40,0xd80128002002102ac0280026004b002a027c01f80480202009808180f500aa02e80c3001f00b600600c1813a032e02d407c0046005c00f4074004201be03f40c90045030006040c10165⟩, ⟨0x1a9a07403981c80d006482e015a018,40,0x2ba055402e805200f602a001a00e6033c02d405780b001f0010001c00e802ca067402a8186008c010802280df01fa04900cd819a0318016c0c001810304036c0c90189018c02e809d0197⟩, ⟨0x6a6815808003c81c80e006802b81540a004c01c00a404800c,21,0x5a004006400400056003405240ae814602ac0554055018000aa061800f80790302060805880ba⟩, ⟨0x1a9a12403e01cc0e406002b010007903401600aa029,8,0xba057403e014b024e06500c30123⟩, ⟨0x6f582f00e607202000f2068030815c0aa038,5,0xc70164064004000b1⟩, ⟨0x1a9a11803a01cc0e40680324170018,65,0xf601cc05b0083010d00f601f0024000e001800b8000815e0344068404980fc01e202a005481a0015e0428052019c016202c00760143024a035c0a20114026e05f40be0170003e011807e811801ac05fc078019b0334063002d81800302060806d8189018c02e809d019700b20108003006b033e006006f8192⟩, ⟨0xd4d09703300e607202e013808003c815c05a018,30,0x11015d009a06880578049001a00d807380480218015405d0186008c0108022818901fa04e80c6019700b606000c08182000c006006f8192⟩, ⟨0x19e60d406903300e807202e01600ac054826411e018,7,0x46807d003401c8011406f80fd⟩, ⟨0xd4d03a01cc0e40680324170018,43,0x5740d10155015e02ac08580a0007c027c07f010001ea06940d200b0007005980b38165034601ac091819f033604900cd0042008a062406f80fd0324060c0c600db018c02e809d019700b606000c08182⟩, ⟨0x6f5b615a9a06883241700a903c81a0070018,40,0x600a0058804e016000d401980ed00ea00740038199033001dc054009f01880350096812c025c04140570055030c007c02d8180030206080210118003005fc07800df019a060c06300ba⟩, ⟨0x6c2b5342590e403c01a00cd06482e014c08804382000f207103501a0070018,19,0xcc05800b7015401500ab80af00fc03e405981800302060802a8186008402b405d0198⟩, ⟨0xd856a684b20f007203401920b805802b414c08804382000f207103501a0070018,32,0x32033c015803c0210001c094809f035005bc01900fb01fe00dc02a801f00b6011400c018300ee05fc05680ba021800d40cc8198008406000c08182⟩, ⟨0x6c2b534259078034019a0c905c02c014c08804382000f207103501a0070018,13,0x170006406a00800045021800d40cc8198008406000c08182⟩, ⟨0x35340e60720324170018,48,0x52009002b001c029005280a3015c02b401c0037809f0354001802c806b035202b403b80c401a40478034011b034c069c0c600db018c015405d001f00b606000c081820084062407e801802fe03c006f8192019a060c09d0197⟩, ⟨0x25907c83a01cc0e406c034019a0c805c02c015a0a2050026410e018,9,0x114024c02740bf017302de00c808080a4⟩, ⟨0x6f5b5341ce07583981c80d0066021c10006802c0124060029,16,0xa802e40ab00a602a0003c02f0055030c026005d0012013e060c09d0018⟩, ⟨0x6a684600f907803a01cc0e40680330170018,43,0x3c805380e6015001440b5802f016806b409f8114024c04c00bf017502e4015402280fd0230026003b817f01e0037c05d8063012c06ac02d81800302060802100be01a806480c300ba013e060c09d0197⟩, ⟨0x35340f907803a01cc0e406802e015a018,27,0x1040740165035c06b002280fd023003c006f80640176018c04b01ab00b606000c081820274010805f00d4032406180cb80ba⟩, ⟨0x1a9a07c83c01d00e60720340170018,60,0x2ac054002a0094016803c804a80b9014e02980540104003a06b80ba0073028004c809f814102ca058c0b1011302d600ec022003a015e061c003005900d606bc05d8055003e010808c0018030604e804c0063012c06ac02d81800302060803b817f01e0037c05f00d4032406180cb80ba⟩, ⟨0xd4d03c01d00e60720340170018,31,0x15c0650011012e02480a8807e0136036c0d800be00ee018c06a018600b606000c08182031200600bf80f001be06480668197013002580d580ba⟩, ⟨0xd4d03a01cc0e406802e0102018,47,0x8006800501ce0548024010c00bc0214008008b02c8004c0c4018b022402bc0c9811c031e066c06f0186003e016c0230042008a03f400c0117023006000c081820274065c04c0096035602e806b01b102fe03c006f8192⟩, ⟨0xd4d03e41d00e60720340170018,37,0xea0160010405500c302ac054002f0013015e00bc01d0164022404700c3005b008401140c00181030403f408c001802fe03c006f81920274065c04c0096035602e80d881b2⟩, ⟨0x1a9a0a482000f206a03401600a0038,16,0x19802e005b005300a8020003f808102ac057c0a80151029a015405d0186⟩, ⟨0x6a681d00e60720340170018,32,0xae01e00650011013e025c02f00160368026c0cb00db036606c80d8805b030006040c1018901e0006006f8192019a060c09d0197013002580d580ba⟩, ⟨0x6c2b53419806c02e011008704001a0092018,13,0x99016002bc075003b008202e80c30042008a06000c08182⟩, ⟨0x3615a9a11488843ac0fe07e03e41e00d006683201600ad05482801320800340130060008,20,0x10006408480cf01ca00ac04f00e101ee040402a80fd0030037c04c009601a8061805d80ba⟩, ⟨0x1a9a06c02e01580a604e021c0d005802480e0060018,30,0x14802300ac00700a4014a028e054804a0095009200d4024010c00aa061800f805b030006040c10046013002e80918059008400180358018⟩, ⟨0x8841fc0fc06c03541a00cd064027413204c,4,0x13c041c0800108⟩, ⟨0x1a9a07c83c01cc0e40680334170018,59,0x1c400e8135015003c805a003501c606e008601b9015e061c0030059024201ac0db80a400aa007c022818900300190034005b030006040c1007702fe03c00b40116022a058808c016a02f2058c0bb0161036c02ec02100be01a8061805d00cb036a02580d5813a032e03f406f8192⟩, ⟨0xdeb6a684902300e703e41e00e607203401980a204381c40d005802480e0060029,26,0x638058002002880ad8147012000940a7815102a404500078016035a01540c30098017c02e80038012013e060c09d0018⟩, ⟨0xd4d03e41e00e60720340170018,64,0x220013807a007400ea00a00158114003a002802881350150038007500b40376001c04f81ba01b005d80bc817402d4045408b016502c2058c0b101b60176015400f80460084062407e8118003003340c1813a013002580d580cb00d006d402d81800302060803b817f01e0037c05f00d4032406180cb80ba⟩, ⟨0x6a681e00e60720340170018,36,0xae004406c0097012404580da0178013604ac08880db037802f803b80d4030c016c0c001810304062408c001802fe03c006f8192019a065c04c0096035602e806581b5⟩, ⟨0x6a681cc0e406802e0102018,32,0x218039c042819102da0588045818a01ba023406000c101bc02e80c30046008401140c001810304037c08c013a012c06ac06580da037a06d40cb8192⟩, ⟨0x35340e60720340170018,32,0xae01e00650011013e025c02f0016036806f804d80da037a032c0da805b030006040c1018901e0006006f8192019a060c09d0197013002580d580ba⟩, ⟨0x6f5b5340f00730390152081,4,0x17c035005d0186⟩, ⟨0x37ac0e607201a4092029,3,0x31c0308062⟩, ⟨0xd4d03e41d00e607202e0102018,42,0x50801e015e00580c7819300aa061800f8042008a045c08c00980174070404b01ab00b6037806b017f01e001e804f8134030602a009b013a000c01b409c01c0032e06fc0c001810304006006f8192⟩, ⟨0x1bd607303901020790308124088029,4,0x314018006000c1⟩, ⟨0x35340e607202e0102018,22,0xe100da01b6070c009009f0268070005d005b030006040c1001801be06480c1813a032e02580d581bf⟩, ⟨0x1b0ad4d09641e00d106682000e206802800bc010006,12,0x9e056c02380ac000a01d800e80a80266029002a80ba⟩, ⟨0x1bd6d4d03c013208003881a00b004d02480bc052006,6,0xad806602a2017000b00ba⟩, ⟨0xd4d03e41e00e80730390170018,65,0x15b00de006c035002700ce013807000a501d402d00e30051000e04a804f81c500e6048809f813e027a0498098817e02e805a808a811602e205a40b2816302c406d805d8055003e010807e81180030060c09d00980174019008101bf038202580d5819700b606000c08182038801dc06a018602fe03c006f8192⟩, ⟨0xdeb6a684b20e607202000f207102480e0052006,13,0x570194004404b80920368026c06680980174070403b817f⟩, ⟨0x1b0ad4d09644601ee0ef075835c0fe07c83c01cc0e4068833415209904001a00a0008,32,0x2b00070028000801e600a0087004e00e4022c04801390284045003981350150071409981800302060802a81180030037c03b80d4030c05fc05d80ba⟩, ⟨0x35340f00730390170018,56,0x1ba01a406380a300de01940ad815902a205380ca809f039205dc0bb017902d404580b2816102c6058803401b6038e02ec06d81c801a8061800f8046008401140c480fd023003c000c00df0324060c09d0098017404140df81c1012c06ac0cb805b030006040c101c4⟩, ⟨0x1a9a0730390170018,54,0xa60009005401b8005808b00e60360094013d022a04580c9811c02d6058806d802f0060026c00780a8013e01b409b0134027001e80e501c4038206fc04c00960356060c09d00550174016c0210045031203f400c00df022e04600c90180030206080668197⟩, ⟨0x37ada9a0780324152081,6,0x9780bf0188035005d0186⟩, ⟨0x66302000f107283341920c105c02a4132018,7,0xc4069811d01ac05fc07800df⟩, ⟨0xd4d09202000fd07883a01ca0d005c02800e0040,8,0x2dc05f004380d5011404ec0c3008b⟩, ⟨0x1bd6d4d03f01d00cc06482e01520a404081e00aa018,41,0x2e007a000007581530232059000b80820106033806e00d9003e011407e818501ac05fc078012e011600400c6804600b606000c08182030c001c00a009f0306061006280ef039802e800c00df⟩, ⟨0xdeb6a681ca0c905c02a4102018,47,0x43008780fe010800f406800e201d603b808c81640104020c06101cf039c0734057810b0110022c0c20043031a031409700ef01ac073008e80ba030c0118021004501fa045c08c0180030206080bf80f001be032006480de⟩, ⟨0xdeb6a681e00e505c02a4102018,41,0x7c011800b4091802c011205500660075029c053402e005f0134004c05781840072048004580bc017a02fc062008e01a802e80c3005b030006040c100460084006006f80cd0192037804b01d0⟩, ⟨0x353425c0e006502000d405c0254080018,10,0x3e807c010e02300c30046008a06000c08182⟩, ⟨0x37ada9a07283501a00cd05c02a4102018,50,0xa90091031c000800980af0308023c0e900b5005c01040030059007a05b80b2016000d6048c074817c02f605e804e00d30148007c02d8042008a06000c0818201fa006006680c80192037804c009603a002e806b017f01e0037c08f81d1⟩, ⟨0x6f5b617a9a12403e41e20e807283401700a20500264102070,20,0x218043c042808602dc03440a281ce0116023c0c201800302060805d01860278032006480de⟩]
def os : List (Nat × Nat) := [(414,0x6a684620e607203401700b00568238100018), (415,0x1a9a07403981c80d006482e015a018), (416,0x6a6815808003c81c80e006802b81540a004c01c00a404800c), (417,0x1a9a12403e01cc0e406002b010007903401600aa029), (418,0x6f582f00e607202000f2068030815c0aa038), (419,0x1a9a11803a01cc0e40680324170018), (420,0xd4d09703300e607202e013808003c815c05a018), (421,0x19e60d406903300e807202e01600ac054826411e018), (422,0xd4d03a01cc0e40680324170018), (423,0x6f5b615a9a06883241700a903c81a0070018), (424,0x6c2b5342590e403c01a00cd06482e014c08804382000f207103501a0070018), (425,0xd856a684b20f007203401920b805802b414c08804382000f207103501a0070018), (426,0x6c2b534259078034019a0c905c02c014c08804382000f207103501a0070018), (427,0x35340e60720324170018), (428,0x25907c83a01cc0e406c034019a0c805c02c015a0a2050026410e018), (429,0x6f5b5341ce07583981c80d0066021c10006802c0124060029), (430,0x6a684600f907803a01cc0e40680330170018), (431,0x35340f907803a01cc0e406802e015a018), (432,0x1a9a07c83c01d00e60720340170018), (433,0xd4d03c01d00e60720340170018), (434,0xd4d03a01cc0e406802e0102018), (435,0xd4d03e41d00e60720340170018), (436,0x1a9a0a482000f206a03401600a0038), (437,0x6a681d00e60720340170018), (438,0x6c2b53419806c02e011008704001a0092018), (439,0x3615a9a11488843ac0fe07e03e41e00d006683201600ad05482801320800340130060008), (440,0x1a9a06c02e01580a604e021c0d005802480e0060018), (441,0x8841fc0fc06c03541a00cd064027413204c), (442,0x1a9a07c83c01cc0e40680334170018), (443,0xdeb6a684902300e703e41e00e607203401980a204381c40d005802480e0060029), (444,0xd4d03e41e00e60720340170018), (445,0x6a681e00e60720340170018), (446,0x6a681cc0e406802e0102018), (447,0x35340e60720340170018), (448,0x6f5b5340f00730390152081), (449,0x37ac0e607201a4092029), (450,0xd4d03e41d00e607202e0102018), (451,0x1bd607303901020790308124088029), (452,0x35340e607202e0102018), (453,0x1b0ad4d09641e00d106682000e206802800bc010006), (454,0x1bd6d4d03c013208003881a00b004d02480bc052006), (455,0xd4d03e41e00e80730390170018), (456,0xdeb6a684b20e607202000f207102480e0052006), (457,0x1b0ad4d09644601ee0ef075835c0fe07c83c01cc0e4068833415209904001a00a0008), (458,0x35340f00730390170018), (459,0x1a9a0730390170018), (460,0x37ada9a0780324152081), (461,0x66302000f107283341920c105c02a4132018), (462,0xd4d09202000fd07883a01ca0d005c02800e0040), (463,0x1bd6d4d03f01d00cc06482e01520a404081e00aa018), (464,0xdeb6a681ca0c905c02a4102018), (465,0xdeb6a681e00e505c02a4102018), (466,0x353425c0e006502000d405c0254080018), (467,0x37ada9a07283501a00cd05c02a4102018), (468,0x6f5b617a9a12403e41e20e807283401700a20500264102070)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 414 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x1d48e9474839d1cd0e4471e3881c00df06f63741b98dac6b83431a10b4855829f12208ac43a21610907a83941af0d586343141810b804f427411708b045422210c070036c1a80d0067033015a0a304d81c40d606a03181580a8051028013809802a012802c012008 else (if page<2 then 0x4d926a12bc93849ba34d1a48cd46622a513288843b21c90d682d4141f98fc27e03ee9f20f7679a3ca9d50ea67513a61d14e8672f3971cb0dd86c9348197cc3a5d62e79708b6e58d2c59610a8a52128e94089e84ee27693a49bc4d12620f2c7903c51df8ef875c3ac else 0x70a3835c12e0870237e1aead736b8b5b1ac8d5a6aab4f5a72d37690b3f59c8cce6613301948ca364832158f0c60628b125886c4061c306182ebeb5caae19708b7e5bc2da1696b37599ac4d61ab025642b11576aa95542a9552ea96543a9814aea4b51c28cd37c9b3)) else (if page<5 then (if page<4 then 0x8d0c66e2e115d8ae452a29114789bc4d225d125891c45222310087f43d21db0ce85a42c215d0ad856428613f09b84cc1ea0ef06281fc07a004ffa7f93f9dfbcfd17e7bf11f1af4b7a4bd21e72f2677bbbc1dd4ed3768bac9d28e7c734b8f1c52e2570f3871c30e17 else 0xaafd57aab3538a9b54be9fd4faa7ad3ba9db4e0a6f536e9b54d7a65d30a97f4bea5e52de93347ea37d1128073fd9e24f0277b3b49d9ceb27533999c3cd3665d31898acc3a61b30c985cc166052d596a4b165712a594cc9fe481211902c7da3c11de8e4c6ee3611a3) else (if page<6 then 0xb8c5c32e036fcb7ddbe2de96e9b6edb3ed8d6c4b605aead6f6b5b54da8ed3f68bb4059fecef671b37d996cc3660b2fd976cb9654b26592ec9563cb1dd8e6c5d626b12d892c47608afcd7c2bdf5eeaf6d7b2bd75dbaed56cab615adad3d692b01577abb55d6ac5561 else 0x32bb95bcace5632af956caae4e32198f7c6963431958b5c4662030fd869c3361970b3846c0b5d0ee5b72ab91dc82e3f71e))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5934 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5934 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5934 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5934 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5934 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5934 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 6, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 5934 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 390) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5934 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5934) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg390 : ∀ k : Fin 1, 5934 ≤ seedRef (390+k.val) ∧ seedRef (390+k.val) < 5983 ∧ seedMask (390+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (390+k.val)-5934) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 390 ≤ i) (hi : i < 391) : 5934 ≤ seedRef (i) ∧ seedRef (i) < 5983 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-5934) := by
  have h := origin1Pg390 ⟨i-390,by omega⟩
  rw [show 390+(i-390)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5934 ≤ i) (hi : i < 5983) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (i-5934) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 5934+(i-5934)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt1 (i-5934) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg391 : ∀ k : Fin 1, 6147 ≤ seedRef (391+k.val) ∧ seedRef (391+k.val) < 6198 ∧ seedMask (391+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (391+k.val)-6147) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 391 ≤ i) (hi : i < 392) : 6147 ≤ seedRef (i) ∧ seedRef (i) < 6198 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-6147) := by
  have h := origin5Pg391 ⟨i-391,by omega⟩
  rw [show 391+(i-391)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6147 ≤ i) (hi : i < 6198) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (i-6147) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 6147+(i-6147)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt5 (i-6147) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg392 : ∀ k : Fin 5, 6198 ≤ seedRef (392+k.val) ∧ seedRef (392+k.val) < 6255 ∧ seedMask (392+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (392+k.val)-6198) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 392 ≤ i) (hi : i < 397) : 6198 ≤ seedRef (i) ∧ seedRef (i) < 6255 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (i)-6198) := by
  have h := origin6Pg392 ⟨i-392,by omega⟩
  rw [show 392+(i-392)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6198 ≤ i) (hi : i < 6255) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (i-6198) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 6198+(i-6198)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt6 (i-6198) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg397 : ∀ k : Fin 4, 6255 ≤ seedRef (397+k.val) ∧ seedRef (397+k.val) < 6326 ∧ seedMask (397+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (397+k.val)-6255) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 397 ≤ i) (hi : i < 401) : 6255 ≤ seedRef (i) ∧ seedRef (i) < 6326 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (i)-6255) := by
  have h := origin7Pg397 ⟨i-397,by omega⟩
  rw [show 397+(i-397)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6255 ≤ i) (hi : i < 6326) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (i-6255) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 6255+(i-6255)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt7 (i-6255) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg401 : ∀ k : Fin 3, 6326 ≤ seedRef (401+k.val) ∧ seedRef (401+k.val) < 6386 ∧ seedMask (401+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (401+k.val)-6326) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 401 ≤ i) (hi : i < 404) : 6326 ≤ seedRef (i) ∧ seedRef (i) < 6386 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (i)-6326) := by
  have h := origin8Pg401 ⟨i-401,by omega⟩
  rw [show 401+(i-401)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6326 ≤ i) (hi : i < 6386) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (i-6326) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 6326+(i-6326)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt8 (i-6326) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg404 : ∀ k : Fin 2, 6386 ≤ seedRef (404+k.val) ∧ seedRef (404+k.val) < 6445 ∧ seedMask (404+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (404+k.val)-6386) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 404 ≤ i) (hi : i < 406) : 6386 ≤ seedRef (i) ∧ seedRef (i) < 6445 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (i)-6386) := by
  have h := origin9Pg404 ⟨i-404,by omega⟩
  rw [show 404+(i-404)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 6386 ≤ i) (hi : i < 6445) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9) (i-6386) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 6386+(i-6386)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt9 (i-6386) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg406 : ∀ k : Fin 8, 6445 ≤ seedRef (406+k.val) ∧ seedRef (406+k.val) < 6494 ∧ seedMask (406+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10) (seedRef (406+k.val)-6445) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 406 ≤ i) (hi : i < 414) : 6445 ≤ seedRef (i) ∧ seedRef (i) < 6494 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10) (seedRef (i)-6445) := by
  have h := origin10Pg406 ⟨i-406,by omega⟩
  rw [show 406+(i-406)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 6445 ≤ i) (hi : i < 6494) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10) (i-6445) := by
  simpa only [show 6445+(i-6445)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt10 (i-6445) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6494, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State10) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs397 : i < 397
  · by_cases hs391 : i < 391
    · by_cases hs390 : i < 390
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
    · by_cases hs392 : i < 392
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
  · by_cases hs404 : i < 404
    · by_cases hs401 : i < 401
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
    · by_cases hs406 : i < 406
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
theorem osLen : os.length = 55 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh11) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 55, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh11]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11]
  by_cases h : i<6494
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6494 < 55 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6494) hj
    change Sat f (wantedMask (i-6494))
    rw [q]
    exact outGood f good _ hj
