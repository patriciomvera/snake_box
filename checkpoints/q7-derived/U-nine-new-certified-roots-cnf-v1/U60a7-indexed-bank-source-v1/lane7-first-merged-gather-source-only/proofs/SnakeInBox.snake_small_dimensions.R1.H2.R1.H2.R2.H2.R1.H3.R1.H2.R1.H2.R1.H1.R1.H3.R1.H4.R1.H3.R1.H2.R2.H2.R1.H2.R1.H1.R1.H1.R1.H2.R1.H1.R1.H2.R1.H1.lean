import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x85408802400a0030010006, 0x6f5c08802400a0030010006, 0xb401a006, 0xe806402a006, 0x1a807402a006, 0x11402a006, 0x104846016809804301f406e0350168090032006, 0x1680a404a006, 0x1a80a404a006, 0x26812408a006, 0x29006802c0134092006, 0x37adb93132096049020c10285c02b012c03c019c0b205402380f006e030013009004001f00b0038010007, 0x81408c02600b0038010007, 0x6f5c08c02600b0038010007, 0x7c01e007, 0x6b1b4241ae078828c01e007, 0x1b806402e007, 0x5200ce06102480a4032007, 0x3380a404e007, 0x33812408e007, 0xdeb81c40c202d0100038018008, 0x8200a00300100038018008, 0x8540a00300100038018008, 0x6f5c0a00300100038018008, 0x6f5c0c204f0178080018008, 0xd8503e41e20e806483041700a303800e0060008, 0x52009, 0x26010c009, 0x8240b803c010007402800c, 0x4b015803c01680a804800c, 0x4b015806c01e00b404800c, 0x3680b404a00d, 0x5680b404a00d, 0x13405a00d, 0x11a00d, 0x5801c0080030816003e00f, 0x17c03e00f, 0x2f813c08e00f, 0x11e00f, 0x460130038010006402c014, 0x37ae07d03080b403a014, 0x1b6707001f00c205802a814003a014, 0x9a02d00e803c01c00d4048014, 0x1a8074032015, 0x4c80e4032015, 0x1a80cc04a015, 0x12a015, 0x4c80e4032017, 0x4e00f004001c80d8068018, 0x26010c018, 0xcc686601ae0d505c0264110018, 0x22d06f036017c0b804f826412c018, 0x6798130018, 0xcc03541920b805a8280132018, 0x492018, 0x13405a01d0070035016809003a019, 0x4d8082037019009803e019, 0x37ac0a302b8124040019, 0x6798042019, 0x1c80d4052019, 0x4a015006803380dc052019, 0x3c80e4052019, 0x1bd605180e4052019, 0x34800b605a00e4052019, 0x9402d81680ac054028c052019, 0x68f82500b405401a005a019, 0x2300980308154070019, 0x308164092019, 0x3c8164092019, 0x3c81840b2019, 0x8903c819c0b2019, 0x21803c01c, 0x679803c01c, 0x679813801c, 0x1e80d405a01d, 0x3e80f405a01d, 0x30817409a01d, 0x3081740aa01d, 0x2bc07e02f815809c01e, 0x663413c01e, 0xb0038010006102f01600a0020, 0x2180c2021, 0x6798130021, 0x4a00d003801800a404c024, 0x4a015006801800a404c024, 0x2500a803400dc052024, 0x2500a803400e0052024, 0x4b015807102680f005a024, 0x1c80a404e025, 0x1a80b4052025, 0x5681b405a025, 0x4a00d003801a80b4052026, 0x4a015006801c00c0052026, 0x8140ec06e034019c08c026, 0x8600ec06e034019c08c026, 0x3380bc052027, 0x3380dc052027, 0x35340c105f819c052027, 0x19c08e027, 0xdb302a010c028, 0xcf302e010c028, 0x6a01e20c90548298148028, 0x6798150028, 0x6798162028, 0x4b2028, 0xdeb68f826813206082e410c07d03c80d805a029, 0x1a9a08c82a00e406a03400e005a029, 0x1b66cf404a015006a03400e005a029, 0xdeb04041820b8051810005a029, 0x960062029, 0x1c80dc06a029, 0x2080e406a029, 0x3c80e406a029, 0x2080e406e029, 0xa804b0128034019c070029, 0x6a684b00f907403241460990380100072029, 0x25c07001e4072029, 0x290079030812408c029, 0x28c0d2029, 0x4a805c02b, 0x96014602c, 0x4ba02c, 0x3e80f406a02d, 0xdeb0500180086040010407002d, 0x10c02000f8071034019c09a02d, 0x3e81c40da02d, 0x2000c105f02f015e0a3050023808002e, 0x4c825812401840a202e, 0x684835c0c104e023810c02e, 0x25d08003401820af051827c11002e, 0x34241ae077028c11c02e, 0x684835c0be055029811c02e, 0x35c0be057828c13e02e, 0x34241ae07f828c13e02e, 0x8741fe0b805b82bc14602e, 0x6a6835c0ff078830414602e, 0x6b81dc0be05782a814c02e, 0xd4d06b81fe0ee06082a814c02e, 0x684815c02e, 0x6a6815c02e, 0x3881bc0ce02f, 0xb802000e206e03601a00a0030, 0x82031, 0x1a4005b02d006c034, 0x7e83e41820b50518280080034, 0x353424811083f01f00e005c028c080034, 0x6a681fa0f905c028c080034, 0xdb302d010c034, 0xd4d06d01820b8056828c128034, 0x4420f805e02e016a0b0056828c130034, 0xd0986d01700ad0518274132034, 0xd1f06d01700ad0518274132034, 0x1b405c02d41640ad0520274132034, 0x6a683680f906a828c132034, 0x347c1b406a83041700b20568290132034, 0x11083f81f20b805a82b4146034, 0x6d01e80bc05c02d4146034, 0x1a9a0da03d01820b805902b4148034, 0xd20684c168034, 0x68f8168034, 0x6a68168034, 0x4ca034, 0x2300980430160070035, 0x3e81e40ea035, 0xa905181f80b0036, 0xdeb02d810c036, 0xd20684c16c036, 0x68f816c036, 0x6a6816c036, 0x2300980430160070037, 0x3c81dc0ce037, 0x3f81dc0ce037, 0x23009804301e40aa038, 0x23009804301840ae038, 0x23009804301e40ae038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x6a682300b605a02600b0038, 0x5e010007903b01d00d0038, 0x37ac0fe05b828c082039, 0x9240b2039, 0x172039, 0x85010007d03a01b00b803c, 0x86010007d03a01b00b803c, 0x7003000fa079030814008203d, 0x2040fa03d, 0x17a03d, 0x1b930e003c41820bc05c02800f0040, 0x4b8248070030410c040, 0x10007603041780b8056828c118040, 0x6a6838010007c82f8132040, 0x10007e83341820b8056828c140040, 0xe004001f20c105a82b4140040, 0xd4d07002000fd05c02b4140040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0x1fe0f906082dc146040, 0x4b80e006082e4152040, 0x1b67cf307002000f206082e015a040, 0xcf307002000ff06082e015a040, 0x4900fd070030417a040, 0x6a68180040, 0x6f5b7260e60720380102041, 0x1bd605c826010c041, 0x960182041, 0x290068028012408c044, 0x29006802c0140092044, 0x28806402a0130090045, 0x29006802c0140092046, 0x2900680308160092046, 0x33813c092047, 0x1bc0ce047, 0x18e047, 0x1b0acc683200ce048, 0xdeb032010c048, 0x6a68190048, 0x1840a2049, 0x3081640aa049, 0xdb3052014606a03401840aa049, 0x3081640ae049, 0x29006803381840ae049, 0x3c81a40ce049, 0xdeb033010c04c, 0x1ac60e603f41b80d5068032415a04c, 0x6b1819804c, 0x12405c0100079038819c09e04d, 0x1840a204d, 0x3e81840ba04d, 0xe703fc1a00cf065031811c04e, 0x6b1819c04e, 0x6c2819c04e, 0x3881bc0ce04f, 0x1c40c2051, 0x7881c40da051, 0x1b0a06c82640ac054, 0x2e807c03c01d40c8054, 0x6c281a8054, 0x1f20c105c82180c2055, 0xdeb035810c056, 0x6c281ac056, 0x600218100058, 0x353411806082e4152058, 0x1b0acc6866017009904401e40c2059, 0x3c81d40d2059, 0x1b2059, 0x2040fa05d, 0x1be05f, 0x10107903c41d40e607203040d4060, 0x1f00e607203800f0060, 0xdeb038010c060, 0xd1f8380146060, 0xd858380146060, 0xdb30380146060, 0x1b0b05182040e2061, 0x1bd6dc982040e2061, 0x6a682300c1054828c0f2061, 0x1bd6dc983e0102061, 0x2c40e0064, 0xce065, 0xd6067, 0x3f81c40de067, 0x1dc0de067, 0xe6067, 0x1ce067, 0x353412807c8304172068, 0x1d2069, 0x1b6407503981c806a, 0x7882040e206d, 0x1da06d, 0x2040fe06f, 0x1de06f, 0x2000fd07883a01a00bc056828c118070, 0x7e83c41d00c105c028c140070, 0x7c01fe0f1074033415a070, 0x6d9c4c825812407c02000f2074034015a070, 0xf803fc1e20ec0740340160070, 0x9904b02480f804001fe0f10740340160070, 0x26412c09203e00ff07c83c4192070, 0x1ad07c83c81e20ec07503a01a0070, 0x542070, 0x1b6704081e40e4071, 0xa801e2071, 0x1b6707e03c80f8072, 0x2040fa075, 0x1ea075, 0x2040fe077, 0xdeb02a4146078, 0xd1f83e0146078, 0x1b9308083c4182078, 0x1b0b07c03981c8078, 0x36ca0fe07e03e01e4078, 0xde06e4c1f0078, 0xdeb03f8146079, 0x1f2079, 0xdeb6e4c0fc07c, 0xde06e4c1f807c, 0xfe07d, 0x1fa07d, 0xdeb6e4c1fc07e, 0x1fe07f, 0x202081, 0xcc60248114086, 0x6798144086, 0x6082dc152086, 0x1bd607c82e4152086, 0x3724086, 0x7201d00d80680324188088, 0x324132089, 0x324152089, 0x1a2089, 0x33cc08b, 0x11e08d, 0x2b413a08d, 0x33415a08d, 0x9242000de06082dc13e08e, 0x33c15e08f, 0x33cc093, 0x6b827c132097, 0x492098, 0x36c0c105b828c13e099, 0x6082a4146099, 0x1f60db03f81f00be05c02dc146099, 0x36c0f906b82dc146099, 0x6082e416a099, 0x7c8304172099, 0x7c83641ae099, 0x679813c09c, 0x6b01fa0ec05802b414609d, 0x3580fd07882b414609d, 0x6082f415a09d, 0x6082fc15e09f, 0x7f82fc16e09f, 0x7f830417e09f, 0x7f837c1ae09f, 0x12c07001fe0f106082e015e0a0, 0x67981820a1, 0x14a0a3, 0x14e0a3, 0x1bd607c03001500a3, 0x2e01520a3, 0x1560a3, 0xcf3096036a10006082e015a0a3, 0x19e612c087438010006082e015a0a3, 0x43a0fe06082f415a0a3, 0x1660a3, 0x10007f83e41d00d805f02e016e0a3, 0x3c41c20a3, 0x1ca0a3, 0x1d60a3, 0x1e60a3, 0xdeb03f81f00a3, 0x11083f81f80a3, 0x6f5b47e0a3, 0x6d9b6160a3, 0x4b20a8, 0x6082e416a0a9, 0x7c83041720a9, 0x3900f106c032418c0a9, 0x7883a41920a9, 0x4ba0ac, 0x6082f416a0ad, 0x7e830417a0ad, 0x7883b419a0ad, 0x7e83c41da0ad, 0x6082fc16e0af, 0x7f830417e0af, 0x7f83c41de0af, 0xf804001e20ee07603a01a00b0, 0x1820b1, 0x4ca0b4, 0x7c83041720b5, 0x7c83d41aa0b5, 0x7c83041720b7, 0x7e02000f907b03d01b00b8, 0x12e03e41820b9, 0x11403f41f20f107603701aa0bc, 0x9741da0bd, 0x1b6708083c81e20c1, 0x8083e41e20c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x6a83341920c5, 0x6b833c1920c7, 0x3c41a20c9, 0x7c83c41d20c9, 0x7281980cb, 0x3c41a20cd, 0x7e83741aa0cd, 0x7e83c41da0cd, 0x3c41a20cf, 0x3e80fc07c03d41c80d4, 0x7f83e41ee0d7, 0xdeb6c2c1cc0e4, 0x22307f03f01e40ea, 0x1bd6dc984041f20f1, 0xdeb6e4c1fc0fc, 0x1fe0fd, 0x420119, 0x42a119, 0x37ae119, 0x408129, 0x410129, 0x41a129, 0x422129, 0x428129, 0x432129, 0x37ae129, 0x41812b, 0x41212d, 0x37ae12d, 0x40a133, 0x412135, 0x37ae137, 0x428139, 0x420141, 0x432141, 0x41a145, 0x42a149, 0x37ae149, 0x42a159, 0x41215d, 0x40a15f, 0x42a161, 0x37ae161, 0x430171, 0x37ae171, 0x412175, 0x428179, 0x430179, 0x440199, 0x45a199, 0x4381a9, 0x4401a9, 0x4441a9, 0x4581a9, 0x4421ad, 0x43a1af, 0x4521af, 0x4621af, 0x4381b5, 0x4441b5, 0x4501b5, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x45a1c9, 0x4421cb, 0x4381cd, 0x4521cd, 0x4601cd, 0x4521cf, 0x4381f1, 0x4461f1, 0x4521f1, 0x4601f1, 0x4441f5, 0x43a1f7, 0x4601f9, 0x9704b0248, 0xa804b8258, 0x347da13, 0x358da9b, 0x3615ac7, 0x37adb67, 0x37adbc1, 0x1a41, 0x19e9, 0x6798540128054028c0ce038, 0x8c02d816809804301e40c2038, 0x8c02d81520a304c02180b0038, 0x1bd6054828c13208604001a00ce020, 0x37ac0a304301c40d4069, 0xdeb0960280086040010407002d, 0xcf303c010c067, 0x37ad9e612c02a010c08003881a00ce039, 0x1bd6cc68a842c010007e838019a0c105b828c14008604001fc0a0040, 0x37ac20c0ba05702900fd07c83c419a0c605c02a01460a003e01e00e20680338184098040]
def ts : List Step := [⟨0xdeb679815008604001f00e2068033810007002d,68,0x386037c06b01770306010c064016701d80288018813e014005d8076814402e4077c06a005e0156018005401de03080608092015e01bc05ec082012b00f8049c0930131025a04d809e01d3023203a007c815a03b801a80830195032406900d50191034206980ca006b00cc0748081814f019207400e8818802b604b808381d5⟩, ⟨0x1bd6d4d07c038011807f83e41e20ee06802f817a0b90518218080038,16,0x30003580b7804302f002c4018817602e402f806200f902b405c00be00c9⟩, ⟨0x1bd6cf3096015008604001c40d0067,63,0x50c05000340146011405900b0024607840a701bd039201f80c281b5036c05b409d80e60112022c073808c020a04380be008d025401f409401e0029e03240ed819e035806a00c9819500d401ac0ee80e80262040c083015102a8074c0e900f902b407700e801d10310056c0838078025c01b403301d5⟩, ⟨0x6f5b3cc17809a04c81f00c105c821810006803380e005a029,25,0x143014000d00518045016402c00550069024c04ac0af01230262074c0b000f902b407700e801d10310056c0970107⟩, ⟨0xdeb67984b020c10488142e015808c03fc1f20b404c02180e006702c81500700370180098048008,36,0x9000ac00580270018004000781b4000c01e80e30126022a04ac09881cf02c0014403c0198024a05c405001d003a206200ad8107027c0358021803101f205680ee012e⟩, ⟨0x37ad9e612c02e415008604001a00ce038,66,0x248037028e0458075816b0252062c0f2018002fe0358030004300b202a00588031014003b40ba014402e404940f1813102b8057407c815a03b8006803681010204059c0e7006a020604180330192033406400cd81aa0322068c0ca01a80358065406481db033c064c0eb011703c401e00e801d10310056c0970107⟩, ⟨0x6c281f20f106483041700a303800e0060008,2,0xc00019⟩, ⟨0xdeb679842a15e05c02b410c080034019c09204001800b4052019,34,0x9380bf02500378027002500480058005000201a2014000880430262074c028801a034c053c03600c903a007440c4015b020e036006e01a101f205680ee012e⟩, ⟨0xcf3096039a10006082e015a0a3,4,0x37e05580e201c2⟩, ⟨0x6f5b7279e608003c41b00d706683041700ad0518264080018,14,0x19814d027a05300df0146018e05240c580bd017e04e40b5014f⟩, ⟨0xdeb6e4f3cd98d10a87041e20d706a83301700ad05182640d0067028012406a02400c003c018008,32,0x290062c02480e401cc001006900d40000033409a80090064003c0c081ae038a06d40e081b3037c06f40de01cf02c0068407001d10310056c0838026⟩, ⟨0x1bd6dc9ea6b3cc1c008002e015a040,5,0x18b0182031c0a780c9⟩, ⟨0x6f5b3cc2150da02e015a086034019c09204001800b4052018,38,0xf500160042038002c81e9013403b807500ec01b8036806c0103025a04d809e015002b007480b0005101f205680ee001a034207ac03600c903a007440c4015b025c041c0988034⟩, ⟨0x37ad9e610a86d02f00b80568218100070034019c08003801800b4052018,36,0x146024409300af031804ac079015e024604cc0f300d603d800d001b012d026c04f00e980f902b4077000d01bc035c06f80f5806c019207400e8818802b604b80838131⟩, ⟨0x1bd6cf3096015008604001a00ce038,47,0x274051811c024c02bc095804502bc048c0f300d603ce07b40aa806c03ca03240ed819e035806940c98195032806400eb013102a005600e980f902b407700e801d10310056c0838078025c0068036806602ce073808b81e2⟩, ⟨0x6a684b00f907883241460990380100072029,2,0x398180⟩, ⟨0x37adb93d4d08841f00e00518100072029,9,0x91031801c00af012303a602d401b003e⟩, ⟨0xde06e4f615a3ecf308503680f906082b41500a304001a00c204001c80d005a018,24,0x16c0168025804d00aa049c024811c01d800c00490097013a02680a8015803a0074403300b5006804940ca019d⟩, ⟨0x1bd6cf309601820a804302000d0067,43,0x5200a3018b027e0310052806e03e207b006b81ef03e006e80d981bb037805540f5806c019804c40e9816001f205680ee01d003a206200ad810700f001b40b381ce022e078805a8034007c07b8033012e⟩, ⟨0x37adb0acf306d01fe0f907882e016e0ad04c82180b2034,18,0xc0015901ac052c06c814601d8025c04c816001f2056809701d003a2062809880f4⟩, ⟨0xdeb67984b00a804302000d0067,38,0x6d80ef01ae050808a81ba039006dc0dc81f301660294050807100de03c00a900c903e400d001b003e016a07b80b381ce022e078803300f902b407700e801d10310056c0970107⟩, ⟨0x6f5b3cc25804302000d0067,27,0x6ac058018e015403c405200c9008a04ac0658031024802d40ec811e02a607d002880f902b407700e801d10310056c0970107⟩, ⟨0x12c07c01fe0f107403401820b905802a4146070,6,0x8a0171027c05f00b18140⟩, ⟨0x37ad9e612c0218100067,50,0xcf80b701e601ec05c00f0019207d807180e2021803800898111038e06c4032817f024c0358095816701ba04900e700b5023c045c033806400c6076803b010903ea04c4081815002a2074807c815a03b807400e8818802b6041c03c012e⟩, ⟨0x37ad9e612c02e410c067,64,0x9200dc09c00eb021e05a4094818002fe062c06b01e40086018002c81a8034606a80cd80b1015000c40500192032a06500c8819000d403b40ba014402e4042005a81020206041803c012c019203280e801d10310056c0838167039c045c07f001a00da01d8033011e024a04000fb813101f205680ee012e⟩, ⟨0x37ad9e612c03f810c067,68,0x6004c0f6001c00ba06500c8819000a8017c040004c009404dc01100d70092016407000bd0300043408e8148012402fc0b5811002ae04a80c581cf02c0014403c014f00da01d8033011e024a04000aa80c9037606cc0de01b5037a07ac0fc012c0194059c0e7011701fc07dc07c815a03b807400e8818802b604b80838131⟩, ⟨0xdeb07e036810007f83e41820b8056828c10c074033818409203c01b80b4052019,39,0xa80b9809a000a001c07600ce002203680ba81a1033605140c380a903280644077006a007800e4021803e020604180a8015803a4058002881d003a206200ad8107023c049403b00d8⟩, ⟨0x37ad9e612c02180ce049,61,0x1c002a00b8024800f0128025c010000700dc0154039019403d800d00fd00d8039e05800288078003401b403b0066023c04940aa81b5037a07300df81eb03f004b00b381ce022e03f805400c4020003e406480ca02b407700e801d10310056c0970107023602e407a8126025607e409881f7⟩, ⟨0x1bd6cf3096010c067,27,0xc401f01ef03cc03580fd81f800da0068033011e024a032407f0100019407dc09880f902b407700e801d10310056c0970107⟩, ⟨0xdeb679810c067,37,0x19300b601e4050018d00c003140b180f10148032402280cb006207640958100024804c005a811e02a601d80b1006803f8074002881d101f20620098810702b605680ee012e⟩, ⟨0x6a6b3cc0c105482180ce029,31,0xe0023802d0056009c008000800a6023805e007900b6018005000a802b407700cb018f033807f40978163016a054c09f00520062050003b012e⟩, ⟨0x6c2c2300f8073038016c0b4051826010c038,4,0x3ae048407d815b⟩, ⟨0x33cc0c105482180ce061,69,0x148028c048804080870116006001080e001ca05f40bf013202ca07000da01b3036406bc0d8016600ca05fc09a00d501d803bc0900043008402b407f8131025a04d809e015002a20574085015b02b8040c00d8052006203d00ec007802ce073403401fe03a007440ff8164016a058c0a9812f031e07f40ad01dc020e04f80a0012e⟩, ⟨0x19e606082a410c067,62,0x7080e001ca04600be817e022404c80b281c7038006c40d9016600ca05fc06a80ec01de011802200ac015c03dc07c00fc0400059c0e6806803fc07400e881ff01e805c40ec0031027c059005a8163025e05000a98103020c041c09681360278056c0a8015102b805740ad01dc025c063c0d481fd⟩, ⟨0x4a015006803380e005a029,6,0x3801200ac01700368162⟩, ⟨0x19e608003981c00c105c02b4146078030010006c034,11,0x26c06201bc013e029c06300fa01f003f00ad815d⟩, ⟨0x10007c83c41820b5056828c14008e02000d806802e,12,0x2dc020804500a6018806d40af81bd0378024006001d4⟩, ⟨0xcf304001820b4056823810c04001c80b8052019,16,0x10606d40b601bd0114031804f0093007e05440aa015d025c02d401d81d4⟩, ⟨0x1bd7cf309601e20e6060826010c03901b00b805200c,28,0x378025405d820402d00814013001700fe080c09000a102ce00f401d81cd0062014809f013102b404b80b8014f0198006803680b5⟩, ⟨0x1b9307c03c41820b805182801320780338100052027,19,0x50404301cb037406ec06180610114074005381cf03a2047c0908120020e056c030005f⟩, ⟨0xcf307043680f106082e016e0ad051826406802e,11,0x2180af808a029002580a3013f036606f00dd01bb⟩, ⟨0xcf307043680f106082e015a0a304c80d806802e,13,0x14a0108051804c008a011e029810401b5037a05400ac01d4⟩, ⟨0xcf309602000f106082e015a09904300d806802e,10,0xb4009301840318104815502ba04b80a780cc⟩, ⟨0x33cc0f806082180ce027,53,0x186006a02700b400d5039406e00d6809302c201d40c4815f02f205f007b817b0414059c03a0070007a081c0988103025a04d809e015b02b805740ad01a2029e033005a8062040c0008009005f00c0080803b0078025c06580330162040207f40ee0107⟩, ⟨0x67981fe0f907883041700ad051810006c02e,13,0x8802da05b80da808a037a029806380c402a205500bd01d4⟩, ⟨0x19e60e084001fc0f106082e015a099043010006c02e,18,0x530080027e04dc0a300bd029005ac0ab81ba036a057c0d981bb037a06f009701d4⟩, ⟨0x33cc0c105682180ce027,30,0xe801d100c2058406180c6041a08300ae814f019802d410300020024017c030020200ec01e0097019600cc058810081fd020e05e810581dc⟩, ⟨0xdebe79838010007883041700ac05181c40ce05802000c005a0290138090040014,36,0x9000a401180cf034003ec0b080d0002e065c0e8807d021603a403b81d000ae007800e80610174030c061010202b406640d101a7029e01d8031005f00020008009001a⟩, ⟨0x37af98d0db03f41f20e006082e01580a8051828013205801a00a404000c,24,0x9e008c00a00fd027e03e80e88040008207400480092032c069c03c00cc003401d808b81ce006c07340b38162⟩, ⟨0x19e606082180ce027,60,0x9e008c00a00fd03a2021407d01d0014c029c04380c402be08400dd01b5037606f40de020f005800ec01d00b4006c045c0e681ce02ce08380bd020b040c000802c005f00c00048083812d026c04f00ad01dc034e053c066001a00da02d4101007600f005880970066040206580fe81d4⟩, ⟨0x1bd7db3e79b31a10007c83781820ac054028c0e406101a005001e007,19,0x240020011a027400a00278048001c00980ae8196029e019803c00cc006c07340b38162⟩, ⟨0x1bd7d85e79b31a10007c83801820ac054028c0ce026,36,0x11a034c00f800d002e084807b005001fa03a007d8161020c069c0d4801a000e016402a006d022e073805a003a005e00b001b020200ec01e00330196027c07340b38162⟩]
def os : List (Nat × Nat) := [(480,0xdeb679815008604001f00e2068033810007002d), (481,0x1bd6d4d07c038011807f83e41e20ee06802f817a0b90518218080038), (482,0x1bd6cf3096015008604001c40d0067), (483,0x6f5b3cc17809a04c81f00c105c821810006803380e005a029), (484,0xdeb67984b020c10488142e015808c03fc1f20b404c02180e006702c81500700370180098048008), (485,0x37ad9e612c02e415008604001a00ce038), (486,0x6c281f20f106483041700a303800e0060008), (487,0xdeb679842a15e05c02b410c080034019c09204001800b4052019), (488,0xcf3096039a10006082e015a0a3), (489,0x6f5b7279e608003c41b00d706683041700ad0518264080018), (490,0xdeb6e4f3cd98d10a87041e20d706a83301700ad05182640d0067028012406a02400c003c018008), (491,0x1bd6dc9ea6b3cc1c008002e015a040), (492,0x6f5b3cc2150da02e015a086034019c09204001800b4052018), (493,0x37ad9e610a86d02f00b80568218100070034019c08003801800b4052018), (494,0x1bd6cf3096015008604001a00ce038), (495,0x6a684b00f907883241460990380100072029), (496,0x37adb93d4d08841f00e00518100072029), (497,0xde06e4f615a3ecf308503680f906082b41500a304001a00c204001c80d005a018), (498,0x1bd6cf309601820a804302000d0067), (499,0x37adb0acf306d01fe0f907882e016e0ad04c82180b2034), (500,0xdeb67984b00a804302000d0067), (501,0x6f5b3cc25804302000d0067), (502,0x12c07c01fe0f107403401820b905802a4146070), (503,0x37ad9e612c0218100067), (504,0x37ad9e612c02e410c067), (505,0x37ad9e612c03f810c067), (506,0xdeb07e036810007f83e41820b8056828c10c074033818409203c01b80b4052019), (507,0x37ad9e612c02180ce049), (508,0x1bd6cf3096010c067), (509,0xdeb679810c067), (510,0x6a6b3cc0c105482180ce029), (511,0x6c2c2300f8073038016c0b4051826010c038), (512,0x33cc0c105482180ce061), (513,0x19e606082a410c067), (514,0x4a015006803380e005a029), (515,0x19e608003981c00c105c02b4146078030010006c034), (516,0x10007c83c41820b5056828c14008e02000d806802e), (517,0xcf304001820b4056823810c04001c80b8052019), (518,0x1bd7cf309601e20e6060826010c03901b00b805200c), (519,0x1b9307c03c41820b805182801320780338100052027), (520,0xcf307043680f106082e016e0ad051826406802e), (521,0xcf307043680f106082e015a0a304c80d806802e), (522,0xcf309602000f106082e015a09904300d806802e), (523,0x33cc0f806082180ce027), (524,0x67981fe0f907883041700ad051810006c02e), (525,0x19e60e084001fc0f106082e015a099043010006c02e), (526,0x33cc0c105682180ce027), (527,0xdebe79838010007883041700ac05181c40ce05802000c005a0290138090040014), (528,0x37af98d0db03f41f20e006082e01580a8051828013205801a00a404000c), (529,0x19e606082180ce027), (530,0x1bd7db3e79b31a10007c83781820ac054028c0e406101a005001e007), (531,0x1bd7d85e79b31a10007c83801820ac054028c0ce026)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 480 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<8 then (if page<4 then (if page<2 then (if page<1 then 0x1b80db86da3681b20d5c68c32a18d0c6062030d1858c0456c28912f08e044421810807b83c21e00de86ec35018f0c7056829a1480a384742220fb076838c1b00ae04d826412c09304301dc0de06803181780ac053029013808203101800b004a02100f004400c004 else 0x3c99e20eda74f3989c94e247013699af4cec6623279924c6862c31598a0c4c60a3031810bfe5f22f897b8bd45c72e31688b245882c29608afa5722b6957caa054a29a14aca545252919470a224eb22c915488843e212107c8284071fe8f747b63c21e00e7870437c) else (if page<3 then 0x4e627113729b14d5a5952c89584a8a54129693b498246d22290e486a41120690246e236d1988c946423191848bc454224111088744322150fe87c43c21c50e086b43521a50cc84742020b105682840e20110007ea3e99f48f9e7ce3e59f24f8e7c53d99eb8f52797 else 0x702b7edbe8dbf6df36f5ae2d6b6ad3509a74d306923481a2ad1267fb3ed9e8ce76713351952c9b62cb135898c3a5f0af697a4bce5df2df5670b145892c4161cb01571ab795a6ac055f2ab954eaa5540a9bd4caa6052929254009fc4faa7d13e29ed4f1277d3b09d5)) else (if page<6 then (if page<5 then 0x94eca524e120d8fa477e37f1af8d3c65630517b8bbc58a0bd04e825411205f01f80c405a02501080740360050017febfd1fdefea7f13f85fa6fd17e83ef9f78f977cb3df1ed8f547a8bd01e78f2378d3bc1ddcee57703b31d80ea6750ba79d2ee9674a39a9cb8e12 else 0xa96d43a9e94e1a70537e9bd4bfa5a52aa94947ea3851ae8c1450a25d11a87f43da1a50ba85541da0c500a7f13ee9f04f5a6f33769ba4dce6e53709b74db66d13679b2cd926c73619b04d7a6bb35c99c4c8e64131998b4c4e5f12f697acb925bd2ce962cac65612a9) else (if page<7 then 0xba4dd22e8f745ba25cc6e5d72db95dc92e4571fb8d5c46e1f70eb86dc06dfd6e9b745b62dad6d5b5edaeed636acb54d9facf966eb3559a2cb1653b23d902c71633b1758aec55629b14589ec4d625b0c585ac2b605b0257d2bbb5b2ac455d2ab5556aa75532a7f53b else 0xd606aff57dab9d596ac755fa5bd22e90706f835bf65faefc17debec5f2af897bdbd95ebaf597aabd4de9eed7767bb2dd8aebb75a))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg384 : ∀ k : Fin 64, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6125 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg448 : ∀ k : Fin 20, 0 ≤ seedRef (448+k.val) ∧ seedRef (448+k.val) < 6125 ∧ seedMask (448+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (448+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 468) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6125 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (i)-0) := by
  by_cases hh256 : i<256
  · by_cases hh128 : i<128
    · by_cases hh64 : i<64
      · have h := origin0Pg0 ⟨i-0,by omega⟩
        rw [show 0+(i-0)=i by omega] at h
        exact h
      · have h := origin0Pg64 ⟨i-64,by omega⟩
        rw [show 64+(i-64)=i by omega] at h
        exact h
    · by_cases hh192 : i<192
      · have h := origin0Pg128 ⟨i-128,by omega⟩
        rw [show 128+(i-128)=i by omega] at h
        exact h
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
  · by_cases hh384 : i<384
    · by_cases hh320 : i<320
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := origin0Pg320 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
    · by_cases hh448 : i<448
      · have h := origin0Pg384 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
      · have h := origin0Pg448 ⟨i-448,by omega⟩
        rw [show 448+(i-448)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6125) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (i-0) := by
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
theorem origin2Pg468 : ∀ k : Fin 2, 6172 ≤ seedRef (468+k.val) ∧ seedRef (468+k.val) < 6226 ∧ seedMask (468+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (468+k.val)-6172) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 468 ≤ i) (hi : i < 470) : 6172 ≤ seedRef (i) ∧ seedRef (i) < 6226 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6172) := by
  have h := origin2Pg468 ⟨i-468,by omega⟩
  rw [show 468+(i-468)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6172 ≤ i) (hi : i < 6226) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-6172) := by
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
theorem origin10Pg470 : ∀ k : Fin 2, 6673 ≤ seedRef (470+k.val) ∧ seedRef (470+k.val) < 6732 ∧ seedMask (470+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (470+k.val)-6673) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 470 ≤ i) (hi : i < 472) : 6673 ≤ seedRef (i) ∧ seedRef (i) < 6732 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (i)-6673) := by
  have h := origin10Pg470 ⟨i-470,by omega⟩
  rw [show 470+(i-470)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 6673 ≤ i) (hi : i < 6732) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10) (i-6673) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 6673+(i-6673)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt10 (i-6673) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg472 : ∀ k : Fin 1, 6732 ≤ seedRef (472+k.val) ∧ seedRef (472+k.val) < 6789 ∧ seedMask (472+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (472+k.val)-6732) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 472 ≤ i) (hi : i < 473) : 6732 ≤ seedRef (i) ∧ seedRef (i) < 6789 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (i)-6732) := by
  have h := origin11Pg472 ⟨i-472,by omega⟩
  rw [show 472+(i-472)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 6732 ≤ i) (hi : i < 6789) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh11) (i-6732) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  simpa only [show 6732+(i-6732)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt11 (i-6732) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg473 : ∀ k : Fin 7, 6789 ≤ seedRef (473+k.val) ∧ seedRef (473+k.val) < 6849 ∧ seedMask (473+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (473+k.val)-6789) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 473 ≤ i) (hi : i < 480) : 6789 ≤ seedRef (i) ∧ seedRef (i) < 6849 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (i)-6789) := by
  have h := origin12Pg473 ⟨i-473,by omega⟩
  rw [show 473+(i-473)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 6789 ≤ i) (hi : i < 6849) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh12) (i-6789) := by
  simpa only [show 6789+(i-6789)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt12 (i-6789) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6849, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State12) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs470 : i < 470
  · by_cases hs468 : i < 468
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
  · by_cases hs472 : i < 472
    · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin10Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs473 : i < 473
      · obtain ⟨lo,hi,eq⟩ := origin11Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin11Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin12Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 52 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh13) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 52, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh13]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State13]
  by_cases h : i<6849
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6849 < 52 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6849) hj
    change Sat f (wantedMask (i-6849))
    rw [q]
    exact outGood f good _ hj
