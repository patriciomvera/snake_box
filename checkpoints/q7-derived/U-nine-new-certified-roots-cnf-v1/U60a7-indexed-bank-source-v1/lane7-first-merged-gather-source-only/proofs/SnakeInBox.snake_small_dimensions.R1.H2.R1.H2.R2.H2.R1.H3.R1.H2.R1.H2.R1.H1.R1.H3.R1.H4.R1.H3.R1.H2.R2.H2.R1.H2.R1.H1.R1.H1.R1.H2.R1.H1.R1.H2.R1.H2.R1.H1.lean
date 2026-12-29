import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0xb401a006, 0x2a807402a006, 0x1680a404a006, 0x6f5c0a002f0100030010007, 0x6f5c08c02600b0038010007, 0x1b0b07303900a002f0148080018007, 0x7c01e007, 0xbc01e007, 0x13c01e007, 0x6b1b4241ae078828c01e007, 0xf806402e007, 0x3380a404e007, 0x33812408e007, 0xdeb81c40c202d0100038018008, 0x6f5c0a00300100038018008, 0x8440a002f010007c018008, 0x6f5c0a002f010007c018008, 0x37ae26412c09200c204101f807c018008, 0x6f5c0c204f0178080018008, 0x52009, 0x1bd712401f40c0055010007402800c, 0x6f5c0c205c01e007402800c, 0xb403c00d, 0x1680ac04a00d, 0x5680b404a00d, 0x4b80dc03e01780a804c00e, 0x4b815c06e01780a804c00e, 0x6a6825c0ae01f00a804c00e, 0x11e00f, 0x460130058010006402c014, 0x37ae07d03080b403a014, 0x12a015, 0x4c80e4032017, 0x12e017, 0x4e00f004001c80d8068018, 0x1b00b805a82b414609d04c8220068018, 0xd8589904b00f907883241700a304e02640e0018, 0x26010c018, 0xcc02e014009904b0250110018, 0xcc03601700a004c8250110018, 0xcf306601b00b805b82d4110018, 0xcc03601700a004c8258128018, 0x22d06f036017c0b804f826412c018, 0x6798130018, 0xcc03541920b805a8280132018, 0xcc686601ae0c905c02d4132018, 0x6798142018, 0x492018, 0x6798042019, 0x4a015006803380dc052019, 0x3c80e4052019, 0x4a01f00b4054028c0f0019, 0x21803c01c, 0x679803c01c, 0x679813801c, 0x30817409a01d, 0x5801c0080030817809a01d, 0x13a01d, 0x663413c01e, 0x2080fc05e01f, 0x679813801f, 0x13e01f, 0x50018008002080f8078020, 0x6a682800a904c8218100020, 0xa2021, 0x2180c2021, 0xe407003000c8021, 0x4a015006801800a404c024, 0x2500a803400dc052024, 0x1a80b4052025, 0x1c80d4052025, 0x5680b4056025, 0x5680f405a025, 0x5681b405a025, 0x3380bc052027, 0x1c80dc052027, 0x1dc0ce027, 0xcf302e010c028, 0x6a01e20c90548298148028, 0x6798150028, 0xc405a029, 0x960062029, 0x1c80dc06a029, 0x2080e406a029, 0x2080e406e029, 0x3c80e406e029, 0x4b8128054019c06e029, 0x68f849012807002e4152099034019c070029, 0x25c07001e4072029, 0x6c2c2900a3030815c092029, 0xd6385201ac0d40518184092029, 0x28c0d2029, 0x960152029, 0x96014602c, 0x4ba02c, 0xd858300146072030810407002d, 0x3e810407a02d, 0xa804c8258124033009c02e, 0x4c825812401840a202e, 0x684835c0c104e023810c02e, 0x34241ae077028c11c02e, 0x6b81dc0af055029811c02e, 0x2e016e0af051827c13202e, 0x6a681700b7051827c13202e, 0x34241ae05f028c13e02e, 0x34241ae07f828c13e02e, 0x7f83e41e20b805b82bc14602e, 0x8741fe0b805b82bc14602e, 0x6a6835c0ff078830414602e, 0x6b81dc0be05782a814c02e, 0x684815c02e, 0x6a6815c02e, 0x3f810407e02f, 0x37819c09e02f, 0x3881bc0ce02f, 0x3f81bc0ce02f, 0x97015e02f, 0xa8415e02f, 0x1a4005b02d006c034, 0x7c82e01680ad051810407a034, 0xc005a0218080034, 0x2000f406082f01700b50518280080034, 0x68f81f80f806082f81780b80518280080034, 0x6a681fa0f905c028c080034, 0xd20684c4900e006082f4080034, 0xc805a0218090034, 0xcc05a0218098034, 0xdb302d010c034, 0xd20684c1fa0f907602e01640ad0550290112034, 0x10107e82e016a0b0056828c118034, 0xd4d06d01820b8056828c128034, 0xda02f01700b50590290128034, 0x11082f01700b605a8290128034, 0xd1f06d01700ad0518274132034, 0x1b405c02d41640ad0520274132034, 0x1a3e0da02f01700b20520274132034, 0x6d01f20d505a828c132034, 0xda03f41f20b805a82b4146034, 0x11083f81f20b805a82b4146034, 0xd0988841fc0f905c02b4146034, 0xd1f08841f80f805e02e0146034, 0xd20684c168034, 0x6a68168034, 0x4ca034, 0x3e81e40ea035, 0xd20684c16c036, 0x68f816c036, 0x6a6816c036, 0x3c81dc0ce037, 0x16e037, 0x6f5c1000790338184092038, 0x5e010007903b01d00d0038, 0x10c07903b819c0c2039, 0x6002180f2039, 0x172039, 0x6f5c10007d03a01b00b803c, 0x6f5c10007f03b01b80bc03e, 0x17e03f, 0x37261c008003e01820b705a82800f0040, 0x1b930e003c41820bc05c02800f0040, 0x1b6707c83c81d00d8068032418c0c105c0280110040, 0x10007603041780b8056828c118040, 0x1a9a08002f01700b7051827c132040, 0x10007e83341820b8056828c140040, 0xe004001f20c105a82b4140040, 0x7002000c105f02e0140040, 0xdb386642000c105c02b4146040, 0xdb387c42000c105c02b4146040, 0x1fe0f906082dc146040, 0x1b67cf307002000f206082e015a040, 0xd4e68fc180040, 0x6a68180040, 0x1b0b05182040c2041, 0x1b9307c02040c2041, 0x1b6704081e40e4041, 0x960182041, 0x29006802a8140092046, 0x1bc0ce047, 0x18e047, 0x6a68190048, 0x1840a2049, 0xa804c825812402b809c04c, 0x4420ec07483701a80d0066832011804c, 0x6b183980f106e031015a04c, 0xd646a6c19804c, 0x6b1819804c, 0x1840a204d, 0xa8419a04d, 0x1ac8d4d87381dc0de068032811c04e, 0xa804c8258124033015c04e, 0xd646a6c19c04e, 0x3f81840be04f, 0x12405c010007103701b00d0050, 0x4081840b2051, 0x1ac806603200c2051, 0x7881c40de051, 0x1a2051, 0xe006a02180c0054, 0xd7a6b1c1a8054, 0x3c81840b2055, 0x3e81840ba055, 0xd7a6b1c1ac056, 0x3c81840b2057, 0x5e010007903b01d00d0058, 0x600218100058, 0x35e9ac706b03500f2059, 0x1b2059, 0x10107903c41d40e607203040d4060, 0x1f00e607203800f0060, 0xe005181f80f8060, 0xd1f8380146060, 0xd858380146060, 0xdb30380146060, 0x1b0b05182040e2061, 0x6f5c4620e0068028011c061, 0xce065, 0xd6067, 0x3f81c40de067, 0xe6067, 0x1ce067, 0x1de06f, 0x7c02000f1077033415a070, 0x6d9c4c825812407c02000f2074034015a070, 0x12c07c02000f10740334160070, 0x1b0b07c83a4192070, 0x542070, 0xa801e2071, 0xdb381f80f8072, 0x1b6707e03c80f8072, 0xde06d9c1e4072, 0x1ea075, 0xd1f83e0146078, 0x1b9308083c4182078, 0x1b0b07c03981c8078, 0x6d9c1f0078, 0xde06e4c1f0078, 0x1b67d85828c102079, 0x1b0b07303900fc07c, 0xd8583f414607e, 0x6f041fc07e, 0x1fe07f, 0x202081, 0xcc60248114086, 0x6798144086, 0x38c0e606b032018e086, 0x3724086, 0x8b41a00b00500238118088, 0x11683a01c80d806a03401920b0056828011c088, 0x8a41e20cd056828011c088, 0x7201d00d80680324188088, 0x324132089, 0x33cc08b, 0xd603b01780b005682a814808c, 0x11483b01780b005702b414808c, 0x11e08d, 0x2b413a08d, 0x33415a08d, 0x1dc0be05c02dc1640af055029812c08e, 0xd703fc1dc0b705782a814c08e, 0x15087381dc0d0067832818c08e, 0x2bc13e08f, 0x33c13e08f, 0x33c15e08f, 0x33cc093, 0x7a835416a095, 0x7a835418a095, 0x6d817c0b805b82c814c096, 0x5b827c132097, 0x492098, 0x9203901c107f83e41d00d006482e01600ad0518280138099, 0x1b407e83e41700b5059029013a099, 0xa841700b7057828c13e099, 0x6d81fe0b805b828c13e099, 0xdb02f81700b7059029813e099, 0x7c82a4146099, 0x36c0f906b82dc146099, 0xfd07c8364146099, 0x5c82d4152099, 0x5c82dc152099, 0x7201d00d50668324152099, 0x25c1240380172099, 0x7c8364192099, 0x7c83641aa099, 0x7c83641ae099, 0x679813c09c, 0x3780fc06002f416809c, 0x3b80fc07003741a809c, 0x13e09d, 0x6b01fa0ec05802b414609d, 0x3580fd07882b414609d, 0x5e82d415a09d, 0x6082f416a09d, 0x5f82dc15e09f, 0x6f835c19e09f, 0x67981820a1, 0x14a0a3, 0x14e0a3, 0x2e01520a3, 0x1560a3, 0xd4d07002000c105c02bc15a0a3, 0xcf3096036a10006082e015a0a3, 0x43a0fe06082f415a0a3, 0x35c0f106782f815e0a3, 0x1660a3, 0x6d81fe0f905f02e016e0a3, 0x3c41c20a3, 0x1ca0a3, 0x1d60a3, 0x1b0b08083e41e20a3, 0x1e60a3, 0x11083f81f80a3, 0x35ea0a3, 0x6d9b6160a3, 0xd603f419a0b505802b41540a4, 0x7a01f00e907303901900a8, 0x4b20a8, 0x3900f106c032418c0a9, 0x7883a41920a9, 0x4ba0ac, 0x3c41620ad, 0x6082f416a0ad, 0x7883b419a0ad, 0x7e83c41da0ad, 0x6082fc16e0af, 0x7f82fc16e0af, 0x7883bc19e0af, 0x7f83c41de0af, 0xf804001e20ee07603a01a00b0, 0x1820b1, 0x4ca0b4, 0x7c83d41aa0b5, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x3fc1ee0bf, 0x1b6708083c81e20c1, 0x8083e41e20c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x1c407203501900c5, 0x6b833c1920c7, 0x3c41a20c9, 0x7c83c41d20c9, 0x7281980cb, 0x3c41a20cf, 0x4041fe0df, 0x46010107c83c81e20ea, 0x21d07f03f01e40ea, 0x22307f03f01e40ea, 0x22807f03f01e40ea, 0xdb383f81f80f2, 0x1fe0fd, 0x37ae119, 0x37ae129, 0x37ae12f, 0x420139, 0x37ae141, 0x37ae149, 0x37ae161, 0x37ae171, 0x37ae179, 0x440199, 0x450199, 0x45a199, 0x4401a9, 0x4581a9, 0x4381ad, 0x4421ad, 0x4521ad, 0x4581ad, 0x4401af, 0x4521af, 0x4581af, 0x4621af, 0x4381b5, 0x4421b5, 0x4441b5, 0x4501b5, 0x4621b5, 0x43a1b7, 0x4401b7, 0x4501b7, 0x4581b7, 0x4621b7, 0x4501bd, 0x4381c1, 0x4401c1, 0x4501c1, 0x4421c5, 0x45a1c7, 0x4521c9, 0x45a1c9, 0x4421cb, 0x45a1cf, 0x4421dd, 0x4501dd, 0x4521e9, 0x4521f1, 0x4601f1, 0x4501f9, 0x4601f9, 0x9704b0248, 0xa804b8258, 0x347da13, 0x3535a3f, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x1a41, 0xdb3033810c04e, 0x640300090040, 0xdebec2b47d9e6cc683e41700b7056828c13c09903380d0052007, 0xd4d04b817e0b704f80a804c00e, 0xcf303c010c067, 0xcf3096039a10006082e015a0a3, 0xdeb679810c067, 0x19e606082a410c067, 0x4a015006803380e005a029, 0xcf309602000f106082e015a09904300d806802e, 0x67981fe0f907883041700ad051810006c02e, 0x19e606082180ce027, 0x1bd7d85e79b31a10007c83801820ac054028c0ce026]
def ts : List Step := [⟨0x1bd7cf366342000f907003041580a8051819c05c026,25,0x181014a04d80a180a800f601bc0498194032c069409300af01340684022804300a2016c02e813b00ac04f80278160⟩, ⟨0xdebee4f3cd98d07883041580a8051819c05c026,36,0x10e048c0bb011c0302043c04f006e0124064801980e7034c043001780e8032001580c88058027c049c0978131024c02bc04d01a1008a010c0b0005100b6013c02e813b⟩, ⟨0x1bd707c03c41cc0c105c02b41460a004301e00800340180030010007,26,0x5d000e0172002409c8172011805b80c10181013e05000c90041032c01fc07380d001d203a807a8132024e04a80988148⟩, ⟨0x358c1ae078828c01e007,4,0x32606480ca0009⟩, ⟨0x33cc0c104301e40ce02e,46,0xd48196001c05c809c0062008205700a70151019e05400d1002b005e015401900d801b604c80998135002602680d08002011e011400c01a7033a03c807d810701ea017402181a402c0067c028813b00b6013c0d000f3⟩, ⟨0x353410007c83c41820b8056828c06802e,8,0xd805c80450182030204ac047006f⟩, ⟨0x6f5f6179e6cc6888435c0ff07c83c41820ad054028c0ce0340170080018007,34,0x42007c011a007c034801e007400d4003000e00c400bc01880ed034602a007800db0264049c057801300a202680d0805b00ba04ec0278160011e034c0988198⟩, ⟨0x19e606082180ce02e,53,0xfe00c602840900142025a04d804581ac02e405b80c001820302010405480d3027006580ca01ab035003a00d50018034e03d406d80f201f6041c09a8131033a052009300af002602680d08002008a010c0d20160033e014402d804f00ba04ec0d000f3⟩, ⟨0x22108003f81f20c105c02b41460a00430130080034,4,0x14601f809b008a⟩, ⟨0x1b0b12c07c02000f907882d01600860380130090034,4,0x1c0037c03e807e⟩, ⟨0x1bd7d63e7984b00f907883981820b805682180e006c02880f0068007,44,0x3a002806080250136021806400360068031800f00e60210007c03c8083028006bc07680f0035c04c8093812f026e057c0a4012600ba0104053812c030202a40a70138026a02bc05d00b401a6065809880f3⟩, ⟨0x358f98d0bc04001920c105c02d415a0a305002640f20760340100068018,12,0x19603980668079005800b40a00137014c03b009c0196⟩, ⟨0x358f9e606082b410c067,66,0x8300f8017c01f804701b101f404e805a80de005600bc04c0032035006c00c580e1017403100c1000d0006004805380a90092012000c00db01e403ec0838132032e04dc0b38126015e004c04d01a1011e011400381ad0004010c0d20160033e014402d804f00ba04ec0d0014e027004d402080d3032c04c40ce80f3⟩, ⟨0x1ac7cf3030410c067,24,0x1d401600d2813e0364053809c019601e403ec0838135026206740d0805b00ba04ec079804f034005800cf81a4⟩, ⟨0x37afa9acf309704b00f1060828c0ce03901780a404c025,37,0xa001f4055408c80d001a80310059800d00060030059001700080068010003000e4043001780e100e806400c8805801b604c809a813102c2049805780130134001c001005d⟩, ⟨0x2480e083fc1f20f106482e01600ad0518280138099,5,0x10d02aa05500c28182⟩, ⟨0x1bd712403801a808603e81a0092046016807402800c,6,0x5800400028031400f0164⟩, ⟨0x19e607c830410c067,62,0xa803701a202dc0db000c02a402cc0da811e006c0214015802f0062024c05400f0003e02280c48183029402080c0807902580678052007b029e04c80988148024c02bc04d0002032600600240140027c06d00d681a1033a02380ca01b3008a010c0d20160033e014402d804f00ba04ec0d000f3⟩, ⟨0x6a6b3cc25808003041700b7056828c132034,8,0x2380214051012c015e064c0a0008e⟩, ⟨0xcf3030410c067,44,0x36050c04e807a02a006e0049802b00aa00c80d401b70280011c00c013e036802380c981940366001c0d680450004010c0d2009a0342016c0288013015e0174027813b0340049806d80f3033a05800b0819f⟩, ⟨0x1bd7dc9ea6b31a26412c04041f00e607003601700b705182640f004101f8060018008,17,0xef02b001c0015017d00ce042c088803a002203400758132025004bc017809d⟩, ⟨0x37afb93d4d679b31a25808083c41b00c0056828c0f006701680a404a018,35,0x4440bf019b02b204d00dd009d007c012000c000201b604a00978133026a058c02101320262035c01580130134064c04780530126015005581a100b8016c0b000f1⟩, ⟨0x35359e612c040415a08603380b4052018,41,0x6b02b405d4040808601fe0470033806f0094010c0dd80ce019803c407a80f201f6041c093812f026604d409f819d0056014004d0099011c014c0498054015606e40d0805c00b603cc0b0019f⟩, ⟨0x35359e607882e016e0ad051826406802e,16,0x2b60484035816f02ee05d40bc00860238019c0378127025e04cc09a808e⟩, ⟨0x37afa9acf366341e20b805b82b414609e04c819c0820340150098010007,26,0x850144004205680020121016205e80b7801b003205d40bc003b010c00e808e0127025004bc099813502c2023800381bd⟩, ⟨0xd703fc1e20b705782a814c09f,3,0x4080a30104⟩, ⟨0x9904b02480f804b82000f105702b40ce05101780a804c00e,7,0x2f407080dd00e2030c06e001a⟩, ⟨0x1a9acf3096015a08603380b4052018,57,0x1203320340075008a037e04b80e0018c02e405f00bd810a0338042c0df0003000e011c00c0002008601280de81bc01260238047805400a602ac06d80f201f6041c094012a025e058402101320262067406b802f0056004c028009a0132068402e005b01e605800cf81b9⟩, ⟨0xdebea6c1e20b805b82bc14609f04c8080018008,17,0xbe028a0048080806602480410094012a025e065c09b80d3032c0650098810b⟩, ⟨0x9702b80fe06701780a804c007,3,0x680038073⟩, ⟨0xd09e7981fc0fd07c83b01700b7056828c068018,11,0xa00b4008001160234093812a025e04500158198⟩, ⟨0x1b67cf304b82500fe07c83c416e0ae05682a014606701a00b4052018,17,0x1c3008e0008021804a00dc07100a100ef02ba014004d01a100b6039409a80da⟩, ⟨0x67984b00b7056827c10c06701a00b4052018,50,0xcd00ac00b4033008d811a019c03e80148026003e05a800f017d01da044007801c50384005801b010b007a047c0b081640084035c017002b0026026809c00d30262067407481960328070404c81a100b8016c0b0019f0372036c09900f3⟩, ⟨0x358e14807c83641800a304c82180c2029,9,0x19a01580168066011b023404640670196⟩, ⟨0x3c41b00c005702b414609d04c82180c204001c80d806802000f8060018008,23,0x50406100fa01fa003c0bc006e004604880b10085032401e001100aa024e06540cb8137027e026804c80ff⟩, ⟨0x37afb0b12c03c41b00c005702b414609d04c82180fa03901b00d005a02000f8060018008,10,0x1f001100c002b00e40163005e034c098808f⟩, ⟨0x9402b415006803380b405200d,5,0xb0086000000c0050⟩, ⟨0x67984b00b705702b410c06701a00b4052018,39,0x3900af01c9038a036809a81610084035c0098138038e03a404c81a101b604c80698196026206740ca01c1005606e40b201ca00b8016c0798160033e025408e003a038c03c807d8107⟩, ⟨0x37afb0b12c09203680f906002e015a0a304e82640c2034010007c018008,14,0x1f0011015801dc0550086010a049c0978195032e04dc0b1808f⟩, ⟨0x33cc25805b82b410c06701a00b4052018,42,0x98014402b404840bd016f02ea05e00e601cb007404700e300f201f6041c09981350084035c017802b002602680698131033a03a40cb0194038202640d081b901b604c80e5005c00b603cc0b0019f⟩, ⟨0x6f5f5361ae07883b817c0af0518080018008,12,0x2402f8036812e025004a80cb813701a606580ca0131⟩, ⟨0x6f5f5901f008003c41dc0c805782b40c202f010007c018008,5,0xdd018403880080075⟩, ⟨0x1bd7d4d89904b02480fc07c035c0ff07c83c41b00b805782b4146030010007c018008,19,0x70007006500c4073c0aa814c029a07380a301280254065c09b80d3026204d00cb0194⟩, ⟨0x33cc25805682180ce03401680a403e018,62,0xe0000e00dc00180c90047000402a8022004b00a807240e800e402b404840c7818c02e405bc0bc817502f0073001e00da026604d40ca8197026e058402100d7005e004c028009a027004d00e380e90132068406d813201a60658098819d0328070401581b902c8072802e005b01e605800cf808f⟩, ⟨0x361626412c09203e012e09404001e20e405702b40d006701780b4052020,11,0x7000038005008e0008021804a01b601400e5005c⟩, ⟨0x3539a1306002d8072029,5,0x54015402440c90198⟩, ⟨0x3617a1213209604901f009704a02000f107202b815a06803380b4052020,2,0x3701d2⟩, ⟨0x1bd7d4d89904b02480d703c41800b6057828c13e06701700b405200c,42,0x56009c0154013004900430088000800400bf017c051406e00ef001c0274032006900c401a0021013201ae004c02800d30262039409c0196032804d406d01d30342017002d8160032a065c09b8104⟩, ⟨0x37afa9b13209604520f9078830016c0ad051827c13809903380b4052018,39,0x30800280dd0048051400100e2017c010c03a8012009407540ea018c02e4036c0b080420264035c017801300a002680698131026806580ca01ca03a6068402e005b02c006540cb8137⟩, ⟨0x6f5f53626412c03e41e20af056828c14009c04c82380ce02f01680a4040018,32,0x1ba063406100d6000a00900a281570004038805f004300ea004802500db0264065c09b801300a002680d080d3026204d00cb01940394017002d8160⟩, ⟨0xd8589204421f00ee06f036817007c83c41dc0d006683201800ad051827013206c034019c0a0034,22,0x5b011e0110047407700d9018002ec06a80e201f8051c06e81000282049c095013f01a604c409a016e⟩, ⟨0x1a9bcf309604421f00ee073838c1bc0da03e41dc0c8056827c13808e04301b00d006702700d005c018,26,0x7a0125020602f0030815603b0036c0b3019f037200ac03100d3032c0650098802f011e061c0ab80be032e04dc079819d⟩, ⟨0x67984b00af05682180ce03401680a404a018,73,0x109004e03dc0a580f901f405540ec814502ae02f800400490004065c09b813f013404d00e3816402d205e00bf818a031c0758007006201a6004c0280171030c06100c40173031a05d00ea81d7020800e401a80e9032c065004c81a101b600ac0170042026404c406b803a03a203c807d8107039a023c0e5005c00b605800e0802f0372067c0ce80f3⟩, ⟨0xdebeb1c3680f905b02b41500a304c819c0c203401680a404801d,21,0x1003c031807200880112002c03b00430088036809a813700a002680d0805b02c004e00cb0198⟩, ⟨0x19e612c02b410c06701a00b4052018,53,0xd6020a031005f018d000a00480ea006e03b400080ed817803ac074c01c803a006a07440e6808f01e403ec0838195032e04dc0b0804201ae00bc017002b0026034c098813401d202640d081b901b604c80ce8196032807040e5005c00b603cc0b0019f⟩, ⟨0xcf3096015a08603380b4052018,69,0xf6003803e80aa000e0334018802c814901920438089817802f405bc0b8016d0240050807f815d023801a8033006e009402480c9004301540118029005303b8072807480d3027006580ca01c1013202680d0805c01b6049c0978135032a065c09b816002c8067c02101b9026404c406b813f033a00bc017002b0026016c0798050⟩, ⟨0x679815a08603380b4052018,24,0x32c017c0ca00d20154064c02b809a025204ec0ee80da032a065c09b8131033a05800cf81b9005e00ac02d80f3⟩, ⟨0x248070028c13202c,5,0x1290276046002e805e⟩, ⟨0x6a6f3cc0ad04301a00ce018,66,0x1c00bf006c02f809001420170054c07180e4022e04f0048018602dc025c0b6016b01280318064813d009c024806380ca019c066803c00aa0198025802f80ec01d2034c09c01960328036806d8132024e04a009a8195032e04dc0b28167033e06e409f8112022c0454027809a009a07780ef802b005e04c40ce80f3⟩, ⟨0x35359e6054826410c067,19,0x2b806800d4015a00fc05580f501b4036c0b1819f008406e40990131033a035c08900f3⟩]
def os : List (Nat × Nat) := [(422,0x1bd7cf366342000f907003041580a8051819c05c026), (423,0xdebee4f3cd98d07883041580a8051819c05c026), (424,0x1bd707c03c41cc0c105c02b41460a004301e00800340180030010007), (425,0x358c1ae078828c01e007), (426,0x33cc0c104301e40ce02e), (427,0x353410007c83c41820b8056828c06802e), (428,0x6f5f6179e6cc6888435c0ff07c83c41820ad054028c0ce0340170080018007), (429,0x19e606082180ce02e), (430,0x22108003f81f20c105c02b41460a00430130080034), (431,0x1b0b12c07c02000f907882d01600860380130090034), (432,0x1bd7d63e7984b00f907883981820b805682180e006c02880f0068007), (433,0x358f98d0bc04001920c105c02d415a0a305002640f20760340100068018), (434,0x358f9e606082b410c067), (435,0x1ac7cf3030410c067), (436,0x37afa9acf309704b00f1060828c0ce03901780a404c025), (437,0x2480e083fc1f20f106482e01600ad0518280138099), (438,0x1bd712403801a808603e81a0092046016807402800c), (439,0x19e607c830410c067), (440,0x6a6b3cc25808003041700b7056828c132034), (441,0xcf3030410c067), (442,0x1bd7dc9ea6b31a26412c04041f00e607003601700b705182640f004101f8060018008), (443,0x37afb93d4d679b31a25808083c41b00c0056828c0f006701680a404a018), (444,0x35359e612c040415a08603380b4052018), (445,0x35359e607882e016e0ad051826406802e), (446,0x37afa9acf366341e20b805b82b414609e04c819c0820340150098010007), (447,0xd703fc1e20b705782a814c09f), (448,0x9904b02480f804b82000f105702b40ce05101780a804c00e), (449,0x1a9acf3096015a08603380b4052018), (450,0xdebea6c1e20b805b82bc14609f04c8080018008), (451,0x9702b80fe06701780a804c007), (452,0xd09e7981fc0fd07c83b01700b7056828c068018), (453,0x1b67cf304b82500fe07c83c416e0ae05682a014606701a00b4052018), (454,0x67984b00b7056827c10c06701a00b4052018), (455,0x358e14807c83641800a304c82180c2029), (456,0x3c41b00c005702b414609d04c82180c204001c80d806802000f8060018008), (457,0x37afb0b12c03c41b00c005702b414609d04c82180fa03901b00d005a02000f8060018008), (458,0x9402b415006803380b405200d), (459,0x67984b00b705702b410c06701a00b4052018), (460,0x37afb0b12c09203680f906002e015a0a304e82640c2034010007c018008), (461,0x33cc25805b82b410c06701a00b4052018), (462,0x6f5f5361ae07883b817c0af0518080018008), (463,0x6f5f5901f008003c41dc0c805782b40c202f010007c018008), (464,0x1bd7d4d89904b02480fc07c035c0ff07c83c41b00b805782b4146030010007c018008), (465,0x33cc25805682180ce03401680a403e018), (466,0x361626412c09203e012e09404001e20e405702b40d006701780b4052020), (467,0x3539a1306002d8072029), (468,0x3617a1213209604901f009704a02000f107202b815a06803380b4052020), (469,0x1bd7d4d89904b02480d703c41800b6057828c13e06701700b405200c), (470,0x37afa9b13209604520f9078830016c0ad051827c13809903380b4052018), (471,0x6f5f53626412c03e41e20af056828c14009c04c82380ce02f01680a4040018), (472,0xd8589204421f00ee06f036817007c83c41dc0d006683201800ad051827013206c034019c0a0034), (473,0x1a9bcf309604421f00ee073838c1bc0da03e41dc0c8056827c13808e04301b00d006702700d005c018), (474,0x67984b00af05682180ce03401680a404a018), (475,0xdebeb1c3680f905b02b41500a304c819c0c203401680a404801d), (476,0x19e612c02b410c06701a00b4052018), (477,0xcf3096015a08603380b4052018), (478,0x679815a08603380b4052018), (479,0x248070028c13202c), (480,0x6a6f3cc0ad04301a00ce018), (481,0x35359e6054826410c067)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 422 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x27b934c904481234116489644021f105080e3fd1f50db46d035718c0c586243101868c2c60c3021790bbc56c2b11458a244ec25e11c078037c1bb0b585a82d01480a2850820a10107182b81540a2050826c12608603b819c0c606203001780ae05602880c0044011 else (if page<2 then 0x42020c505e82d41620a504e8234102070fec7f53f59fa8fcc7e13e99f48f9c7cb3e49f20f8e7c63e21f0cf627ae3cb9e4cf2473d3961c48e026cb35e9a00cfa66232418ecc6a63431598a0c4c5f52f717a8b8e5a52c39614abe55e2ad9554aa052a2929460a2250e else 0x62ab12988ec44601af6979cbcc5ddae996b6b01571ab0157caa453028dd446a1e50027f53e89ed4f627a53c49d54e626fd3729b84d5a6a92f496d4a9252d28693e48da3f11be8db464a32118c8a8444221d10a87d43da1e10ee86f43621ad0d484e425a11d086842)) else (if page<5 then (if page<4 then 0x8d7c69e34119f8cac5de2c514189fc4ba0bd05482240be03f01880bc05200cffe7febff1fdefea7f13f45f82fbe7debef1f2cf6b7a73d01e7aef0750ba79d2ce947353855be8dbf6df36f5ad8d6b6ad34c1a58d1268734099facf267733959c2cc1656327d92ac78 else 0xa0cd0628053f89eb4f4a6fb3799bc4dd26e53719b84dba6db3699b3cd9a6cb3639b14d866c135d9ae4ce263931297d4bde5ed2f5977cbb65d32e496f4b725b32d095ecae65712b2958caaa53d29c94dca5e52b294937c956491244906c7d23e31f08f5c78a3b91bf) else (if page<6 then 0xb9ddcdae6b734b995cc6e6172eb96dcb2e57724b91dc8ae4171db8e5c6ae33711b875c06e016feb755b5ad7b67eb35d95ec7f62bb0c5816beb5deaeed76ebb559caad54fea7752da8753ca9c34e0a6fd37a9974a2a5051c28c1450a25d11a88543ea1ed0d285d41d else 0x35e9af2d76ebaf5c7ae2d6f6b27573a8fd4767470ef835bf0df82fbf7debed5f62f957c4bdedeeef597aabcc5e1ef0b76cbaedd6aeb3754ba5dd1ee8b744))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6125 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6125 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6125 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6125 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6125 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6125 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 24, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6125 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 408) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6125 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6125) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg408 : ∀ k : Fin 1, 6172 ≤ seedRef (408+k.val) ∧ seedRef (408+k.val) < 6226 ∧ seedMask (408+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (408+k.val)-6172) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 408 ≤ i) (hi : i < 409) : 6172 ≤ seedRef (i) ∧ seedRef (i) < 6226 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6172) := by
  have h := origin2Pg408 ⟨i-408,by omega⟩
  rw [show 408+(i-408)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6172 ≤ i) (hi : i < 6226) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-6172) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 6172+(i-6172)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-6172) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg409 : ∀ k : Fin 1, 6226 ≤ seedRef (409+k.val) ∧ seedRef (409+k.val) < 6310 ∧ seedMask (409+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (409+k.val)-6226) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 409 ≤ i) (hi : i < 410) : 6226 ≤ seedRef (i) ∧ seedRef (i) < 6310 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-6226) := by
  have h := origin3Pg409 ⟨i-409,by omega⟩
  rw [show 409+(i-409)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6226 ≤ i) (hi : i < 6310) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (i-6226) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 6226+(i-6226)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt3 (i-6226) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg410 : ∀ k : Fin 1, 6560 ≤ seedRef (410+k.val) ∧ seedRef (410+k.val) < 6619 ∧ seedMask (410+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (410+k.val)-6560) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 410 ≤ i) (hi : i < 411) : 6560 ≤ seedRef (i) ∧ seedRef (i) < 6619 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-6560) := by
  have h := origin8Pg410 ⟨i-410,by omega⟩
  rw [show 410+(i-410)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6560 ≤ i) (hi : i < 6619) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (i-6560) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 6560+(i-6560)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt8 (i-6560) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg411 : ∀ k : Fin 3, 6789 ≤ seedRef (411+k.val) ∧ seedRef (411+k.val) < 6849 ∧ seedMask (411+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (411+k.val)-6789) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 411 ≤ i) (hi : i < 414) : 6789 ≤ seedRef (i) ∧ seedRef (i) < 6849 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (i)-6789) := by
  have h := origin12Pg411 ⟨i-411,by omega⟩
  rw [show 411+(i-411)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 6789 ≤ i) (hi : i < 6849) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh12) (i-6789) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  simpa only [show 6789+(i-6789)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt12 (i-6789) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg414 : ∀ k : Fin 8, 6849 ≤ seedRef (414+k.val) ∧ seedRef (414+k.val) < 6901 ∧ seedMask (414+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh13) (seedRef (414+k.val)-6849) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 414 ≤ i) (hi : i < 422) : 6849 ≤ seedRef (i) ∧ seedRef (i) < 6901 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh13) (seedRef (i)-6849) := by
  have h := origin13Pg414 ⟨i-414,by omega⟩
  rw [show 414+(i-414)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 6849 ≤ i) (hi : i < 6901) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh13) (i-6849) := by
  simpa only [show 6849+(i-6849)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt13 (i-6849) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6901, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State13) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs410 : i < 410
  · by_cases hs408 : i < 408
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs409 : i < 409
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
  · by_cases hs411 : i < 411
    · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin8Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs414 : i < 414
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 60 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh14) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 60, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<60) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<60) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State14]
  by_cases h : i<6901
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6901 < 60 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6901) hj
    change Sat f (wantedMask (i-6901))
    rw [q]
    exact outGood f good _ hj
