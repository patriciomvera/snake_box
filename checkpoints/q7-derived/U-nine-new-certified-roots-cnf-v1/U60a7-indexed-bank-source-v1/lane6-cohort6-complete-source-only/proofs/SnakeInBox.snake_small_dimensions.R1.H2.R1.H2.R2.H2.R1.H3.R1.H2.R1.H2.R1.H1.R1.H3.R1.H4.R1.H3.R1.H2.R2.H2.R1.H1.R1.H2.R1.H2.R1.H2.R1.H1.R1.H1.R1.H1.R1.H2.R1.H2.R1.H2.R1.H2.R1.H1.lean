import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x22009002800c004, 0x198e009002800c004, 0xdc903c803c004, 0x10e004, 0xe005, 0x6f5c08802400a0030010005, 0x4a01500790148098010005, 0x1a806402a005, 0x9a02d00f203b01a8090032005, 0x99026803b01a80a4032005, 0xd4d69002680b401d80a4032005, 0xcc6092023007903080d4032005, 0x5200f206802a8124042005, 0x248014809c04a005, 0x1a80a404a005, 0x1a80b404a005, 0x11404a005, 0x4a00d003801680a404c005, 0x9401a007003501800a404c005, 0x49012806001a00c003801800a404c005, 0x35340a8051019c050005, 0x4a015006701c00b4052005, 0x25806c01d80b4052005, 0x9402a00f206702080b4052005, 0x4a015006701c00d4052005, 0xa802500a803400e0052005, 0x342812c05600ec052005, 0xd850330098005, 0x1b0a0a4036419009903401580a0005, 0x34018c0b0053028012c08e046022010e006, 0x10e831814c096047022010e006, 0x114831814c096047022010e006, 0x118831814c096047022010e006, 0x114835c19e0a604b022010e006, 0x4d80ce03b01c00dc032007, 0x3380a404e007, 0x8c026007002000c8058028008, 0x8c02600b003800c8058028008, 0x8c02600b00380100064028008, 0x8c02600b0038010006402c008, 0x9401a00700300148098048008, 0x4a015006801c00a4048008, 0x128054019c07003501800a404c008, 0x9402a00d003801800a404c008, 0x9402a00ce04101a80b4052008, 0x348012807c82e413206701a80c0052008, 0x1b0a0a403841b209903c8140052008, 0x5200d00500248118088008, 0x5200d0058028012408c008, 0x290110048014009, 0x42009, 0x6a68052009, 0x6a68130009, 0x7600b, 0x4200d, 0x6a6825c0ae01f00a804c00e, 0xd4d04b81520a704380f805400e, 0x4200f, 0x6200f, 0xa200f, 0x76013, 0x9a02d007803801a80c8048014, 0x4d016807901d80d4048014, 0x3a815406a015, 0x34800b404c021c076015, 0x12a015, 0x26c06701d80e006e016, 0x12e017, 0xcf40260076018, 0x1a9a0cc036014009604a022010e018, 0xd806302dc1520a004c823810e018, 0xcc035c1920b8050026410e018, 0xcc02e014009904b0250110018, 0x66e84b81980ca02e016809c04c8258110018, 0x15009901ca0d505e02e016a0a004c8258110018, 0xcc03541700a004c8258110018, 0x6a68130018, 0x492018, 0xd4d050018003e01e00d4040019, 0x104042019, 0x6e4c1f00a803380ec04c019, 0x4a015006701a80b4052019, 0x3c80e4052019, 0xbc02000f2068033815c070019, 0x1400400104076019, 0x3c8164092019, 0x3c81640ae019, 0x19ba04f027003c01c, 0xcdd663403c01c, 0x7601d, 0x7601f, 0x50010004101f00f0070020, 0x50018004101f00f0070020, 0x353414006001e4076020, 0x62021, 0x184082021, 0x608204082021, 0x26412e0300082021, 0xa2021, 0x142021, 0x76023, 0x4b00e204d01e00b4054024, 0x5d02680b403e01e00c803c01c00d4064024, 0x9a02d00e803c01c00d4064024, 0x5480a404e025, 0x1a80b4052025, 0x4b815c06e01f00bc054026, 0x1a14cf384b815c06702780f805e026, 0x685025c0ae03700ec060026, 0x4d80ec03e01c00dc064026, 0x1a40cdd03041720a903b00ec06e026, 0x3380bc052027, 0x3380dc052027, 0x5480e4052027, 0xd0a679c35c0eb043819c052027, 0x35340c105f819c052027, 0x3380dc05e027, 0x19c08e027, 0x1a40ce027, 0x1dc0ce027, 0x14e027, 0x54019c076028, 0x19e80540288076028, 0x5c02a410e028, 0x6a01d00a90530290110028, 0x4b2028, 0x5480e4062029, 0x960062029, 0x3c80e406a029, 0x26c07903380ec06e029, 0x3c8104072029, 0x4b82480bc02000f2067030015c0aa029, 0x3c81a40ce029, 0x960152029, 0x7602b, 0x10006082e015a0a3050027408002c, 0x8841a20bc05702b414802c, 0x4ba02c, 0x5e82b415602d, 0x97015a02d, 0x1a40cf386b817c0aa047021c06c02e, 0x69033ce0be05c02c81540a604c821c06c02e, 0x35c0eb05782a410e02e, 0x8b017c0b805b82d015e0a604b024811c02e, 0x43a0fe078039819c0be057829811c02e, 0x6b81dc0be057829811c02e, 0xd0a679c15c02e, 0x6a6815c02e, 0x6202f, 0x96415e02f, 0xd63685025c08f04381c4076030, 0x82031, 0x76033, 0x690342624805e82740c0034, 0x3481a130da03d01780ad0548264128034, 0xda03d01780b805a8290128034, 0xd0986d01700ad0518274132034, 0x6a683680f305e02e0148034, 0xd20684c168034, 0x5a82cc12a035, 0x99016a035, 0xd20684c16c036, 0xd4d690016c036, 0x3c81dc0ce037, 0x2800c00400104076038, 0x9904b81400600104076038, 0x690337413405a0260076038, 0x5e00f207603a01a00b0038, 0x5e010007903b01a00b0038, 0x172039, 0x7a03b, 0x7e03b, 0x2800c103c818408203b, 0xcdd84b82500ae05401e40ce03b, 0x9e04e021c0ce03b, 0xd603b, 0x3440e203b, 0xe603b, 0xdc983e00f003b, 0xdeb03e00f003b, 0xfa03b, 0xfe03b, 0x66e810c03b, 0x6f5810c03b, 0x51827813803b, 0xcf4030414203b, 0x6a6b37412c05a82a414a03b, 0x690337413406082e415203b, 0x19ba07c82e415203b, 0x331e03b, 0x33cc03b, 0x6f5b72603b, 0xe004001820b505682a4140040, 0x7001820be05e02e0140040, 0x6a6838010005e02e0140040, 0x6a68180040, 0x4081e40e2041, 0x3e01e00e60720380102041, 0x1f00f00730380102041, 0x960182041, 0x974182041, 0x994182041, 0x18a045, 0x1bc0ce047, 0x6a68190048, 0x3c81640ae049, 0x358c23007803981a00cc06302b811c04e, 0x6b1819c04e, 0x6a682900c8034015c0aa050, 0x6c281a8054, 0x6c281ac056, 0x3c81dc0ce057, 0x5e010007903b01d00d0058, 0x1b2059, 0x7303901c007e03e01c80d4060, 0x60010207e03e01e00e0060, 0x25c12402e4132060, 0x6e481c0060, 0xce065, 0x1dc0de067, 0x1ce067, 0x1da06d, 0x46010007903c41d00e607082b4144070, 0x6e481e0070, 0x542070, 0x1ea075, 0x1bd607c01f80f8078, 0x1f2079, 0x202081, 0x6a68144086, 0xd8502e0152086, 0x353422108083c4182086, 0x3724086, 0x88018c0a604b0238110087, 0x264112087, 0x2a4112087, 0xe806302dc1600a9052026411c087, 0x87418c0b7054826411c087, 0x11183841a00cd05682a411c087, 0x2bc11e087, 0xdb02f81700b705902a412c087, 0x5b826412e087, 0x6b82dc12e087, 0x146087, 0x5b82a414e087, 0xd403a01700b505782b4152087, 0x67832418e087, 0x6a6b376087, 0x8a41a00b00500238118088, 0x12406601b00b8050026412c088, 0xd403a01700b00548298148088, 0x2a4132089, 0x970192089, 0x2b413a08d, 0x33415a08d, 0x8741bc0be050027c12c08e, 0x3534093, 0x5a8274132095, 0x6a82d4132095, 0x5e82d4166095, 0x6d817c0b805b82c814c096, 0x6d81ec0be05c02dc14c096, 0x5b827c132097, 0x492098, 0xd403a016a0b00548298148099, 0x5c82d4152099, 0x5c82dc152099, 0x6082e4152099, 0x7c82e4152099, 0x6082e416a099, 0x7c82e416a099, 0x6082e416e099, 0x7c8304172099, 0x7083641aa099, 0x110828c13c09c, 0x6082f415a09d, 0x5f82dc15e09f, 0x6082fc16e09f, 0xe004001820be05c02d415a0a0, 0x8841e40ea07483241520a2, 0x4420f207503981c80a2, 0x14e0a3, 0x1660a3, 0x6f5b47e0a3, 0x6a01e20c905c02a414c0a4, 0x8841e80ec07403941880a4, 0x7282b41520a5, 0x4b20a8, 0x2c415a0a9, 0x6082e416a0a9, 0x6082e416e0a9, 0x7c83041720a9, 0x7883a41920a9, 0x7883a41ca0a9, 0x4ba0ac, 0x6082f416a0ad, 0x6082fc16e0af, 0x1820b1, 0x6c81680b3, 0x4ca0b4, 0x6082e416e0b5, 0x7c83041720b5, 0x7483641920c7, 0x77837c19e0c7, 0x34419e0c9, 0x12e03a41ca0c9, 0x3ec0fe07c03dc1cc0d6, 0x3d41d20e5, 0x3fc1ee0ef, 0x5420f0, 0x6f5b47e0f3, 0x42a119, 0x37ae119, 0x408129, 0x410129, 0x41a129, 0x37ae129, 0x41812d, 0x37ae12d, 0x41812f, 0x37ae12f, 0x408135, 0x412135, 0x420135, 0x428135, 0x37ae135, 0x40a137, 0x37ae137, 0x418141, 0x37ae141, 0x422149, 0x37ae149, 0x41816d, 0x412175, 0x37ae179, 0x410181, 0x442195, 0x438199, 0x440199, 0x444199, 0x450199, 0x45a199, 0x4381a9, 0x4401a9, 0x4521a9, 0x4621a9, 0x4521af, 0x4581af, 0x43a1b3, 0x4421b5, 0x4441b5, 0x43a1b7, 0x4401b7, 0x4441b7, 0x4581b7, 0x4381c1, 0x4401c1, 0x4461c1, 0x4501c1, 0x43a1f7, 0x9704b0248, 0x4ca249, 0x9944ba259, 0x542259, 0x37259bb, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3535a41, 0x358da9b, 0x3615ac7, 0x4d80f205701f00dc064019, 0x24810e02e01680a004e026412c088, 0x3e01cc0c105f02f01700b7053028013e08e044021c080006, 0x9644520f007303381820b805a82bc15a0a6050027c12c08e, 0x3041780b805b82bc132094044021c080018, 0x24806082f81700af05682a414009d04a021c08002c, 0xd4d06601b00b805b828010e018, 0x685025c08f043819c076029, 0x520250079038819c0920300148064010005, 0x10e83e01cc0d905f02e016e0a6050027c12c08e, 0x10e83e01e20e605f02e016e0af053028013e096047022010e02e, 0xcdd03e01cc0c105f02e016e0b50568298132095047021c08003b, 0x361603b, 0x3941c20d70548298130096047021c09003b, 0x1800b903380ec068008, 0xd4d04a015007903380e006a029, 0x3001720a803c819c076008, 0x30017207903380ec052008, 0x1800b905b82a4076035, 0x1800a904c01e40ce03b01c00dc06a008, 0xa082d015209903c819c08203b01c00dc06a028, 0x8341680a004c8220102079033818007603801b80d405a018, 0xdeb03900ce03b, 0x4ba16c09603e01680a90500264102070033818008203b01c00dc06a0280138060018008]
def ts : List Step := [⟨0x1800b903c819c076008,58,0xac80de00f8049408f003801be03640c580b7023602fc09b014700da06300a6013f027a0628093008901880390027805f00c600d801c80a5014801700c4812b01f604240c400a30142061c0c3018501c602a80558098010c05c00b700be02e4037005480c302e605d00c08183⟩, ⟨0x1f00c005a01e00e006401d80e006a021,24,0x29a053c03300d7001e02900018149028a03a005980b2016802d4055009800be022403080c302e605d00c0812b⟩, ⟨0x1680a803c019c08203b01c00d405a008,11,0x1980a68142027401a40160079016802a804c00da⟩, ⟨0x6002e416809903380ec042008,54,0x22811102a603440770041007e006c01e806700ca010c0078042000602580580147028a050009f00d901d002840c700b3016403ec0c3810c031e04980448061009e017c03180aa013002180b700be02e205c806d00a9012e030c0b981740302060c0c6812b⟩, ⟨0x14105c82640f006701d80d4060008,22,0xa0002017800b4071011b017e04d80b6813b0292052005a005a016a05c00b700be02e405cc0ba0181⟩, ⟨0x1800b904c819c076008,24,0x5804f004480b300f203600870109009a0640027805f00b8064405500ab0152025c061817302e806040c1818d⟩, ⟨0xc005c819c076008,34,0xc007a000402f0071011b017e04d80b6813b02920520027004f009806480c681830168016805a80aa015605c00b700be02de05c40b900a9018605cc0ba0181⟩, ⟨0x6002e40ce03b,24,0x312028404f00b302140424086014900f2017001a00330064064c06180aa015605b805f017202e605d00c080a9⟩, ⟨0x5c82640ce03b,28,0x10202cc0a3013c027200a8038003100fe02780508079023e0434087810b022000f001a806402dc02f80b9017302e806040548194⟩, ⟨0x12905c819c076029,21,0x81014202cc096012d014c05b40a10146027804e809c816e017c05c80b98174030202a40ca0195⟩, ⟨0x5c82a00ce03b,28,0xa004b401180e8013c00040018051002a0658044816800f2047c01e0035017a05b805f017201520650083804c032a05cc0ba0181⟩, ⟨0xc105c82a40f003b,12,0x17605b00a280b201c402d005a817202e605d00c08123⟩, ⟨0x5c819c076029,17,0x16d00dc051c0408070014606600508122032e06500b9017302e806040b700be⟩, ⟨0xdeb02e40ce03b,57,0x62004c00c002a818201a4010c06c80ef02ea01080058093028c04dc0a5007600e801d403c01410288050c020000200dc02ec02c018b016e02fc09b016d00b20168055809802e002a4083804c0068065404f0121014606600508122032e06500b9017302e806040b700be⟩, ⟨0x2e40ce03b,31,0x2000780000044051c0a2819a011205a003e81990330027805081210244065c0260107032a0650054803c006a01900b700be02e405cc0ba0181⟩, ⟨0x4a01820bf05b81a00ce03b01c00d4052005,11,0x250009009200e604a005f017102e405cc0ba0181⟩, ⟨0x66e84b81b709a030417c0b8056825811004001d80e0052005,19,0x12400500a6024e044c060816502aa05400b0816202c002e40b7817102e405cc0ba0181⟩, ⟨0x9a030417c0b805a02cc15e0ad05482580f204001d80e006a02c,22,0xbb017a02b80104026812a007c002805300b902de05c40b900f702e605d0075800e000601ec0730181⟩, ⟨0x9a030417c0b705782b415209604701e40ce04001d80e006a02c,28,0x15c05e80bb8169013e049c050019e01e0067406e00e3017205bc0b8817200f603dc0b9817401d6001000180f401cc066c0c08089⟩, ⟨0x1bd706082a40f206701d80e006a026,39,0x90003804c01e2010c0cf8037012e017801d0012002202ac0430138028a006809f003100c800d401e017c028005c40ce00a20102051c0b9017302e8021003d800301cc066c0c0813c⟩, ⟨0x1b0a08c02dc12e08703c80e006a008,11,0x9402b000701a4013007900f1008605cc0ba0003⟩, ⟨0x9942680c105f02dc15e0ad054825811c07903380ec070035,9,0x8b033e05a8064808500f603980c0819b⟩, ⟨0xdeb830415207903380ec070035,45,0x4802aa0104047803e014c002405001a20342024c03781a003380038080013c0270051405c816f01ee03ac00d0003027c00c40320035007802100be014002e203d0051008100f6051c0b9017302e803980cd8181⟩, ⟨0x6082bc15a0a9053029012c09403380ec068018,33,0x11802660238084009d013405680ac015d02a8054802400dc025202e407980eb024e02780b700be008805bc0b8817202e605d004a808500f603980c0819b⟩, ⟨0x4b219907c03981820be05c02dc16a0af056829814009f04b0238110087,12,0x25e05e004880ff02fe007c0ad015102a800100018095⟩, ⟨0x6f5c1820be05782a412c07903380ec070018,59,0x11c00e00d200c4020c02d80e4022c058c0bf00f9034a015c06880ac0190040408101800348016402d00aa0156037007181490296053805c80eb0034000c042808402f8050007a00a2010201ec0a380ba013c068c0b700be027c03dc073019b009a01100b7817102e405cc0ba0181⟩, ⟨0x37ae0c105f02a412c07903380ec070018,68,0x18a02a00608124026200b806a816301d8011807680f6019800bc067803b0020022406d80cb00d600dc014001100d401bc04a0092034c02ac04300dc01c604f00a5814e025202e40188064006a00f0042017c028002880408147024e0068001807b017402780d1816e017c04f807b80e6033601100b7817102e405cc0ba0181⟩, ⟨0x1bd706082a412c07903380ec070018,43,0x3e0044015402a4012008080fd002202b803981150250069c022013c025202e40b780eb010805f00a000a20102051c093801a000601ec0b880ba013c068c0b9016e017c04f807b80e6033605cc0ba0181⟩, ⟨0x6f5c1820ae0548298148096034019c076038,50,0x67011c01fc055800e8020003c04c007b00cc005e033c01d8010019601ac01b802800d401bc04a00920156021805f00dc0278052c09480b902de03ac002001a000604f80188064006a00f00be007b028005c40b9017302e803980cd8181⟩, ⟨0x1c00a0030417c0b805a82b4076019,12,0x1c8015008b00c1017205bc0b8817202e605d00c08127⟩, ⟨0xdeb830415209603c819c076038,56,0x12000840928132023004d0082808e012203d404e816702be05680ac015d02c605980b201aa025002540d481a801b8038c0a480f301d60010042808402f8050007a00a20102051c093801a000601ec0b880ba013c068c0b9016e017c04f807b80e6033605cc0ba0181⟩, ⟨0x6f5c1820a903c819c076038,50,0xae816401360300070804100c003900538025004e014c069805601a4013007900f1008606ac05d0127013c068c0b700be0270053805c816f01ee00680018171027c00c4032003500780210051008100f603980cd814702e405cc0ba0181⟩, ⟨0xf806082dc16a0ad053026412a08e043819c08003b,12,0xae0454080818000b2016806e019b01ee05cc0ba0181⟩, ⟨0x37ae0c105481e40ce03b,61,0xcd01a4033006a002101ec039007080cf0184026806d806b02ca007c0ae806c0124054c0aa015202f201200d680f1024e011004f008200a40200038807e035803d0051017c0102021000d000401d601ec00180e6015605b805f019b01c604f80a00147029c02e40b7817102e405cc0ba0181⟩, ⟨0x6f5c18208703c819c076039,40,0x2f2024c0d6806f00f000180be00ea0006066c071813c0280031c0188064006a00f00510081028e01100b78171024e04980b4004d00a4047c04f008000f206b80b9017302e806040b700be⟩, ⟨0x6f5c18209603c819c076039,37,0x15f02c604100608128015a046808c80b601ca06bc093812602d0013404f0052010005b805f019b0278050005c816f02e2031c08f80a2010201e40d7014702e405cc0ba0181⟩, ⟨0x37ae0c104b01e40ce03b,63,0x3f405700f802ee05f0072811a0208057c07e016302cc0330060817d01600134093808901c0003400d001500320000039802300f00278014802b030806c00b700be01b8066c071813c027c05000a58129017205bc0b8807f018e047c0188064006a00f004200a2010201e40d7014702e405cc0ba0181⟩, ⟨0x37ae0c103c819c076038,48,0x10e044807380e502c8041807880c1020e049c09a800d0034005400c800000e6008c04f0029005606100b700be033604f009f00b902de05c403f80c7023e00c4032003500780210051008100f206b80a3817202e605d00c081b1⟩, ⟨0x1bd706081e40ce03b,40,0x2ca0578060809c024e04a005c0126015a04180b400b601ca0110026809e035e014804001b20362028804080c700f2047c0d700b902dc02f80b7817102e405cc0ba0181033604f00a00147⟩, ⟨0x1bd705401e40ce03b,25,0x10046005c0158089010402100b40079023e00f001a80bd0278025c019004d009e01740a480c3036605cc0ba0181⟩, ⟨0x37ae26411488841e40bc05a81e40ce03b,56,0x1a2003002500cc0230045c03900fa02b4056005f00dc0296018c07d80f3007002ac01c8140010c048000d016b010a004c04200820278000c026805f012e03c4051008100f6051c022004f00ba052406181b302de05c40b900ba027c03dc07301b4033605cc0ba0181⟩, ⟨0x1bd712e88841e40bc05a81e40ce03b,67,0x474065012501c2001406b00c6014e010401700d5009005ec0aa01b5016802d405780b101b8038c0a5814e00c400d8019006301f60290034007700260210041013c009a017c04b80f1014402040a38044009e01740a480c3036605bc0b8817202d4021406e8016011201ec00180ba027c03dc07301b4033605cc0ba0181⟩, ⟨0x6c2844014805c02dc1600a9053029014009904701a00a0018,16,0x1a00070068812e01f4012c0bd80e902ae05480b9817401f6000c07880e6⟩, ⟨0x6f5c4ba0bc05a81e40ce03b,42,0x4e81b6014005a8042815d036e02e807b80a20102051c090001a000604f80420038015600e4043017c028001ec07301b4008805bc0b88172009e030c031806200ba06cc0b981740292052c0cd8181⟩, ⟨0x37ae25d05a81e40ce03b,60,0x900554081815b011a023008a0057011402640dc00a000b201680b700be00c603ec07b817c007002ac01c8140010c006809f00f1014402040a3804402de05c40b9009300de004c04200820278000c026804f00be01740a48097018606cc0b98174011205a8042807b01cc06040cd81b4⟩]
def os : List (Nat × Nat) := [(397,0x1800b903c819c076008), (398,0x1f00c005a01e00e006401d80e006a021), (399,0x1680a803c019c08203b01c00d405a008), (400,0x6002e416809903380ec042008), (401,0x14105c82640f006701d80d4060008), (402,0x1800b904c819c076008), (403,0xc005c819c076008), (404,0x6002e40ce03b), (405,0x5c82640ce03b), (406,0x12905c819c076029), (407,0x5c82a00ce03b), (408,0xc105c82a40f003b), (409,0x5c819c076029), (410,0xdeb02e40ce03b), (411,0x2e40ce03b), (412,0x4a01820bf05b81a00ce03b01c00d4052005), (413,0x66e84b81b709a030417c0b8056825811004001d80e0052005), (414,0x9a030417c0b805a02cc15e0ad05482580f204001d80e006a02c), (415,0x9a030417c0b705782b415209604701e40ce04001d80e006a02c), (416,0x1bd706082a40f206701d80e006a026), (417,0x1b0a08c02dc12e08703c80e006a008), (418,0x9942680c105f02dc15e0ad054825811c07903380ec070035), (419,0xdeb830415207903380ec070035), (420,0x6082bc15a0a9053029012c09403380ec068018), (421,0x4b219907c03981820be05c02dc16a0af056829814009f04b0238110087), (422,0x6f5c1820be05782a412c07903380ec070018), (423,0x37ae0c105f02a412c07903380ec070018), (424,0x1bd706082a412c07903380ec070018), (425,0x6f5c1820ae0548298148096034019c076038), (426,0x1c00a0030417c0b805a82b4076019), (427,0xdeb830415209603c819c076038), (428,0x6f5c1820a903c819c076038), (429,0xf806082dc16a0ad053026412a08e043819c08003b), (430,0x37ae0c105481e40ce03b), (431,0x6f5c18208703c819c076039), (432,0x6f5c18209603c819c076039), (433,0x37ae0c104b01e40ce03b), (434,0x37ae0c103c819c076038), (435,0x1bd706081e40ce03b), (436,0x1bd705401e40ce03b), (437,0x37ae26411488841e40bc05a81e40ce03b), (438,0x1bd712e88841e40bc05a81e40ce03b), (439,0x6c2844014805c02dc1600a9053029014009904701a00a0018), (440,0x6f5c4ba0bc05a81e40ce03b), (441,0x37ae25d05a81e40ce03b)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 397 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x2148fc87d03cd1e10ebc73a37c1b88d245e42d41628af456228813c09b04c825f12e89704ac24d113885c41a20b0da06b430217e0be05ec2f41530a803e41ec0f207503a01c80df06b83541a60d006583181880be054827c138091042813c062029012805c004001 else (if page<2 then 0x434a19108081b4099fe0fec7e53f19f84fc07d73e79f2cf907c43e09ed4f687b13d71eb0f127873b89dc0ed074f38e9c48e167063829bccd8c6ae35699e8c786113079790ba45bf2d395c4ac85632ab9508a4a51928013fc9fa4f6270933898849c239912c87042c else 0x627312d894c30617b0b9856c29614309183ec1e60eb071832c186093035818be95f1af896e4b465a1aca1648b2358d2c1d608af85762b19588aab548aa254f6a61527a901470a1c50ca85940ca054fba7c13a29d04e6a71d2c4956498248122a8f147222450f286f)) else (if page<5 then (if page<4 then 0xa13d05680b3d49e44e7672937c9b9cd7a69d34699fcc7e6333129854c125ff2fd9754ba25ad2cf95e4ae65632809324912479201900465e2c111f88cc3a60d901c7f5bf89f74f9e7cabe39ef0f0576dbb11b70da46c535c9a7ed3e69eb49da4ad0c6743339994cbe else 0xc47622f10f87ec3d61e70f186bc34e137087841c055f4af0d778bb2dd7ed776b2b58da96d4368eb39d9becbb65ab22d8fac6f630b16d7aebb75d5ae7d70eb6d5acad155e6ad9569aa754d2a5d521a8e546aa33512a88d43ea1d50aa7a532a9694b0a4d522e911466) else (if page<6 then 0xefdf7e7b53d0ce7571af8d3c64e31f16b599a3ad1c68db46ba34d19e8cb461a2fd11688743da1ad04666f335999ccc662730f986cc2e607301979cbbe5db2cd964cb165872ab954ca9e54b2a3946ca064fb25991ac69633f17f8bbc53628313f89dc4e626b133892 else 0x1e2bf12788bc43e1ef0ef873c33e18f0b784fc17e03))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6728 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6728 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6728 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6728 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6728 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 53, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6728 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 373) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6728 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6728) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited19 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg373 : ∀ k : Fin 1, 6832 ≤ seedRef (373+k.val) ∧ seedRef (373+k.val) < 6884 ∧ seedMask (373+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (373+k.val)-6832) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 373 ≤ i) (hi : i < 374) : 6832 ≤ seedRef (i) ∧ seedRef (i) < 6884 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-6832) := by
  have h := origin3Pg373 ⟨i-373,by omega⟩
  rw [show 373+(i-373)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6832 ≤ i) (hi : i < 6884) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh3) (i-6832) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited19 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 6832+(i-6832)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt3 (i-6832) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg374 : ∀ k : Fin 5, 7231 ≤ seedRef (374+k.val) ∧ seedRef (374+k.val) < 7316 ∧ seedMask (374+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (374+k.val)-7231) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 374 ≤ i) (hi : i < 379) : 7231 ≤ seedRef (i) ∧ seedRef (i) < 7316 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (i)-7231) := by
  have h := origin10Pg374 ⟨i-374,by omega⟩
  rw [show 374+(i-374)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 7231 ≤ i) (hi : i < 7316) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10) (i-7231) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited19 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 7231+(i-7231)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt10 (i-7231) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg379 : ∀ k : Fin 1, 7360 ≤ seedRef (379+k.val) ∧ seedRef (379+k.val) < 7408 ∧ seedMask (379+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh12) (seedRef (379+k.val)-7360) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 379 ≤ i) (hi : i < 380) : 7360 ≤ seedRef (i) ∧ seedRef (i) < 7408 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh12) (seedRef (i)-7360) := by
  have h := origin12Pg379 ⟨i-379,by omega⟩
  rw [show 379+(i-379)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 7360 ≤ i) (hi : i < 7408) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh12) (i-7360) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited19 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  simpa only [show 7360+(i-7360)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt12 (i-7360) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg380 : ∀ k : Fin 1, 7408 ≤ seedRef (380+k.val) ∧ seedRef (380+k.val) < 7455 ∧ seedMask (380+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh13) (seedRef (380+k.val)-7408) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 380 ≤ i) (hi : i < 381) : 7408 ≤ seedRef (i) ∧ seedRef (i) < 7455 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh13) (seedRef (i)-7408) := by
  have h := origin13Pg380 ⟨i-380,by omega⟩
  rw [show 380+(i-380)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 7408 ≤ i) (hi : i < 7455) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh13) (i-7408) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited19 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  simpa only [show 7408+(i-7408)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt13 (i-7408) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Pg381 : ∀ k : Fin 1, 7585 ≤ seedRef (381+k.val) ∧ seedRef (381+k.val) < 7632 ∧ seedMask (381+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh17) (seedRef (381+k.val)-7585) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh17]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Eq (i : Nat) (hl : 381 ≤ i) (hi : i < 382) : 7585 ≤ seedRef (i) ∧ seedRef (i) < 7632 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh17) (seedRef (i)-7585) := by
  have h := origin17Pg381 ⟨i-381,by omega⟩
  rw [show 381+(i-381)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Lift (i : Nat) (hl : 7585 ≤ i) (hi : i < 7632) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh17) (i-7585) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited19 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited18 i (by omega)]
  simpa only [show 7585+(i-7585)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt17 (i-7585) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin19Pg382 : ∀ k : Fin 15, 7671 ≤ seedRef (382+k.val) ∧ seedRef (382+k.val) < 7724 ∧ seedMask (382+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh19) (seedRef (382+k.val)-7671) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh19]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin19Eq (i : Nat) (hl : 382 ≤ i) (hi : i < 397) : 7671 ≤ seedRef (i) ∧ seedRef (i) < 7724 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh19) (seedRef (i)-7671) := by
  have h := origin19Pg382 ⟨i-382,by omega⟩
  rw [show 382+(i-382)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin19Lift (i : Nat) (hl : 7671 ≤ i) (hi : i < 7724) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh19) (i-7671) := by
  simpa only [show 7671+(i-7671)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt19 (i-7671) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7724, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State19) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs379 : i < 379
  · by_cases hs373 : i < 373
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs374 : i < 374
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin10Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs381 : i < 381
    · by_cases hs380 : i < 380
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
    · by_cases hs382 : i < 382
      · obtain ⟨lo,hi,eq⟩ := origin17Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin17Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin19Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin19Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 45 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh20) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 45, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh20]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State20]
  by_cases h : i<7724
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7724 < 45 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7724) hj
    change Sat f (wantedMask (i-7724))
    rw [q]
    exact outGood f good _ hj
