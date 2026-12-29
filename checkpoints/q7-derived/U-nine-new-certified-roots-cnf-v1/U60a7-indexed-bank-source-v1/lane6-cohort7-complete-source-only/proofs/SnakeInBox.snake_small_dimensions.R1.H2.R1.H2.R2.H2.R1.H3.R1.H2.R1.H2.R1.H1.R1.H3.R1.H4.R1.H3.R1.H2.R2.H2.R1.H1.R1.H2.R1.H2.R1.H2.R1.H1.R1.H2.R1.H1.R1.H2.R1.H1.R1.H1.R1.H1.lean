import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x6e480ca004, 0xe005, 0x84408802400a0030010005, 0x42207803801a40cc04800a0030010005, 0x8440ca0440168050010005, 0x8440ca04d0168050010005, 0x64012005, 0xb401a005, 0x2d807c03801b401a005, 0x1a806402a005, 0xd4d69002680b401d80a4032005, 0xa401e40ca04f02480a4032005, 0x5200ca06102480a4032005, 0xf004001e40e206502480c0032005, 0x5200f20680268124032005, 0x5200d00550280124032005, 0x3280a404a005, 0x3280d404a005, 0x124019404a005, 0x150019404a005, 0x4b00ca04d01d80b4052005, 0x25806c01d80b4052005, 0xa802500a803400e0052005, 0x96025806903280ec052005, 0x25807103280ec05a005, 0x66302300980308154070005, 0x1b92d8566301f20d906481c8070005, 0x32812408a005, 0x32815408a005, 0xd8507201d00d8044019408a005, 0x35900f1068819408a005, 0x5200d006502c0140092005, 0x2900710328160092005, 0x5200f20680328184092005, 0xd850330098005, 0xd4d052019009803c81a009a005, 0x28c06602b013808e006, 0x10e831814c096047022010e006, 0x8c02600b00380100064028008, 0x198c12404600f206101a8064028008, 0x1b3608c03e41b20d501c0064028008, 0x372598c07c836413007201c0080028008, 0x4601b209701c0080032008, 0x4a015006801c00a4048008, 0x9601b007803001680a804800c, 0x4200d, 0xa200d, 0x9a01d007803801a80c8048014, 0x69002680b403280ec070014, 0x34800b404c021c076015, 0x12a015, 0xd4d050018003e01e00d4040019, 0xcdd046013005802a80e0040019, 0x104042019, 0xdeb0300042019, 0x1c80d4052019, 0x2080e4052019, 0x3c80e4052019, 0x4b014002080ec052019, 0x4d80f205701f00dc064019, 0x2080e406a019, 0xbc02000f2068032816006a019, 0x12e05e01000790328154070019, 0x608104072019, 0x1400400104076019, 0xbc05c02300f00738324152098047021c0f20710328160082019, 0x3c8164092019, 0x6c82e4132019, 0x920132019, 0x33d00a805100a003c01c, 0x19ba04f027003c01c, 0xcdd663403c01c, 0x7601d, 0x7601f, 0x1a9ad2004601680980438160070020, 0x353414006001e4076020, 0x19e805102600c2021, 0x8600e806c0340194088024, 0xd4d02a010e028, 0xe405c02a410e028, 0x4b2028, 0x5041680a204c00ec070029, 0x348194092029, 0x3c81a40ca029, 0x960152029, 0x7602b, 0x6b01e20cd05e02b414802c, 0x4ba02c, 0x97015a02d, 0xd63685025c08f04381c4076030, 0x82031, 0x76033, 0x7c839c1b20d505e02d415a0a90530250110034, 0xda03d01780b805a8290128034, 0x1b408083f41700b505902b4148034, 0xd20684c168034, 0x4ca034, 0x3a81940aa035, 0x3c81d40ca035, 0x99016a035, 0xd20684c16c036, 0x5e010007903a01a00b0038, 0x172039, 0x7a03b, 0x7e03b, 0x2800c103c818408203b, 0x132097049014007001e40c203b, 0x1bd6d4d01980c803b, 0x1bd607801c00cc03b, 0xd603b, 0x3440e203b, 0xe603b, 0x1800b905a82a40f003b, 0xc105c82a40f003b, 0xdeb03e00f003b, 0xfa03b, 0xfe03b, 0x6f5810c03b, 0xcf4030414203b, 0x38414203b, 0x690337413406082e415203b, 0x7c836419203b, 0x6f581d603b, 0x8083e41e203b, 0xdeb03f81f803b, 0x33cc03b, 0x361603b, 0x6f5b72603b, 0x60010207e03e01c00c0040, 0x2000e806082d415a0a90530280110040, 0xe004001f20c105a82b4140040, 0x7e83e41d00d806082d4140040, 0x7002000c105e02dc140040, 0x7001820be05e02e0140040, 0x7001fe0c105e02e0140040, 0x7002000c105f02f0140040, 0x6a68180040, 0x4081e40c2041, 0x4081e40e2041, 0x924182041, 0x960182041, 0x974182041, 0x994182041, 0x29006802c012408c044, 0x1b40ca045, 0x18a045, 0x6a68190048, 0x3920e106c035c1aa0d006683100c004c, 0x6b1819c04e, 0x1a2051, 0x1b0a06c83240ac054, 0x6c281a8054, 0x3c81d40ca055, 0x6c281ac056, 0x1b2059, 0x10007e83e41e20e807083601a00b805682800e0060, 0x1fe0f907883a01c20d805c02800e0060, 0x6e481c0060, 0x1bd607c02040e2061, 0x6b182900e7063821c0d0065, 0x1b40d2065, 0x1d40da065, 0x1b92db207201d40d8064821c0e0065, 0x1ca065, 0x1b6407503980d4066, 0x1b9205881c80e006a, 0x36c80ea074832415206a, 0x36c80f107503a415206a, 0xdb26cdc1d406a, 0x2000f1074038419a0ad0500238110070, 0x8003c41d00e706802e016a0ad0548298110070, 0x4001e20e8073834016a0ad0548298132070, 0x10007c83c41ce0d806482e0152070, 0x10007e83c41d00d506682d415a070, 0xe484001e20e8073834015a070, 0x12c07c02000f10738334160070, 0x542070, 0xa801e2071, 0x1b9208c83e41b2072, 0xdc96d941e4072, 0x1ea075, 0x1bd607c01f80f8078, 0x1bd607f03f00fc07c, 0x6bd40fc07c, 0x202081, 0x1a906802c015a0a004f0238110087, 0x1c807883a01ce0d50680324110087, 0x2a4112087, 0x8b41a00b00538280118087, 0x33c11e087, 0x4620e706782a412c087, 0x43a0c6053027c132087, 0x7382a414e087, 0xd403a01700b00548298148088, 0x2000f907403601aa0b505682a414c088, 0x33415a08d, 0x492098, 0x6a01d00b505682a414c099, 0x6082e4152099, 0x6c8354192099, 0x708364192099, 0x5e82d415a09d, 0x6082fc16e09f, 0x6f5b47e0a3, 0x5a82b41520a5, 0x8741ec0ee074039c18c0a6, 0x4b20a8, 0x5c82dc16a0a9, 0x6082e416a0a9, 0x6082e416e0a9, 0x3900f106c032418c0a9, 0x74839c1920a9, 0x7883a41ce0a9, 0x6082f416a0ad, 0x7883b419a0ad, 0x1820b1, 0x6c816c0b3, 0x7c83041720b5, 0xfc04001fe0f9074039c1b00b8, 0x3fc1ee0bf, 0x26412e09201c00c0, 0x3c41a20c9, 0x7083641aa0c9, 0x7883a41ce0c9, 0x3c41a20cd, 0x3c41c20d1, 0x7083641ae0d5, 0x23008083c41ce0e1, 0x7c83c41d20e7, 0x22107e03c41de0e7, 0x6f5b47e0f3, 0x41a119, 0x42a119, 0x432119, 0x408129, 0x410129, 0x41a129, 0x422129, 0x428129, 0x432129, 0x41212d, 0x42212d, 0x42212f, 0x408135, 0x412135, 0x41a135, 0x420135, 0x428135, 0x432135, 0x40a137, 0x41a137, 0x410141, 0x418141, 0x420141, 0x432141, 0x40a147, 0x41a149, 0x422149, 0x42a149, 0x430149, 0x42216d, 0x422171, 0x41a179, 0x430179, 0x430181, 0x4381a9, 0x4401a9, 0x4441a9, 0x4581a9, 0x4621a9, 0x4421ad, 0x4421b3, 0x4421b5, 0x4461c1, 0x4621c1, 0x45a1c9, 0x4381f1, 0x4401f1, 0x4581f1, 0x4601f1, 0x4601f9, 0x9704b0248, 0x9744b2249, 0x4ca249, 0xa804b8258, 0x542259, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3535a41, 0x358da9b, 0x3615ac7, 0x35e9ac9, 0x1bd608083c418203b, 0x14006000ec052019, 0xce03b, 0xdeb03e4076028, 0x8540ca0550120064018005, 0x6f5815803b, 0x1bd606c81a4076029, 0x8c01e20ec073838415a070, 0xdeb02e0076028, 0x6f582900f906c81c4076038, 0x6f58076018, 0x37ac14807482a40e203b, 0x1bd605a02a00d003b, 0xdeb05242800c105802a414008e03880ec052024, 0x37ac0c1054823c0e203b, 0xdeb03600e203b, 0x1bd606c02a414203b, 0x37ac0d806002a4076028, 0xdeb03601800b605482600f203b]
def ts : List Step := [⟨0x6f581b00c005482600f203b,48,0x25c035804e80220018008c04900a20226043408600c1019e04e402980a50176030003a80a4014e02cc03780e60242047c03e807a00da01b009b01000198002807a80fc0250048c098800000fe01ac09481380248049403f012c⟩, ⟨0x37ac0d806002a40f003b,42,0x78052012e025404900c2015402b003d807000e404b005d80c000ea029005380b300de0398090811f00fa01e8036806c026c040000500f501f804a00918131000001fc035812902700490092807e⟩, ⟨0x1bd606c030015203b,56,0x44003802b0092019202880230113017e043802c010c0212042808d00c50088027c09d00530276033000500f5020003f00940054027001200248123023c00000358124024a01f80960131018001d405200a7016601fc03780e60242047c03e807a00da01b009b0129⟩, ⟨0x6f583001780a401e40e004902000ec06a029,15,0xf40400042001801cc03a000000fe04c4029806b0248049403f0129⟩, ⟨0x6f581b00a903c8100076029,43,0x2b806e80d2012404f404f805300be040407b0107021003e00050081018002900960137014e02cc03780e60242047c03e807a00da049c0360136027802ec03a81230262000003f806b02520490092807e⟩, ⟨0x37ac0d80548264076029,47,0x26c05b00e1013802740060092015801c809f010101ec0028040808b018c01100398074024600000358124024a01f809601310176030003a80a4014e02cc03f806f01cc048408f807d00f401b409b8127027801b009b0129⟩, ⟨0x37ac0d805481e00c003b,26,0x4d80b601c2027004e807300e804b005380b300fe01bc0730121023e01f403d006d026e049c0360136025201c8038813c⟩, ⟨0x37ac0d805481e0076029,48,0x32025c01f80c20102002807c00e9020600300a00092015801c40390123008e04780248048000001ac092012500fc04b009880bb018001d405200a7016601fc03780e60242047c03e807a00da04dc093813c00d804d8094813f⟩, ⟨0x1bd610c83041520790380104076029,34,0x7080aa013a01e0005006901f003f8091811e000001ac092012500fc04b009880bb018001d405200a7016601fc03780e60242047c03e807a00da049c0360129⟩, ⟨0x1b92db26c2829010007883a81d00e7070836015a0a004c022010e0790380194052019,14,0x5e80a90128008800580230124028805700e1024804940000053⟩, ⟨0x1bd606c02a4076029,47,0x2a806800dd00a202480350021013a050c0818142011a023809f003900a60504062013f019600000358124024a01f809601310176030003a80a4014e02cc03f806f01cc048408f807d00f401b409b8127027801b009b0129⟩, ⟨0xdeb036015203b,71,0x24c04e80970044007400f00910132009c0958005000800ec07c80e8000e00c402f806401e603dc07b00c400ae03400688078018c02d408e004f025401400a2013c014e02ec036806800b6049805b807400e6048c03a807a008e04780248048016601bc0730121023e01f40518006026201b000980b0026c000003f806b0248049403f0129⟩, ⟨0xdeb03600f203b,70,0x4780240076010800580640124021005101120226045c08b00af01aa049c03b0090004400e80940015002803f408100f001fe03e407680ee01d603a800b01330072014c034005b024004880918001000001ac05200b301cc048408f807d00f404b009880a500fe01b4037806c02520138092012500fc01d402b811c019c05140580136⟩, ⟨0x1bd606c030416a03b,35,0x36808c007c0224020c04100d90258039005200b300fe01bc0730121023e01f403d006d00f601c80a3006c026c04a403b01200244048c092012500fc02300670145⟩, ⟨0xdeb036016803b,29,0x300a403d800481330014017c08f807d02460018098804e00ea001c02b811c019c05140580136000001fc0358124024a01f80948146⟩, ⟨0x6f581b003b,27,0x5c01580f101d803f407e0038025002200a38148009c03380a28013016004d803a80060262000003f806b0248049403f0129⟩, ⟨0x6f581800b503c01c0076029,47,0x7c04a8092015401ec00d007000e4011c08f0049009004b004d01000176030003a80a4014e01b0059806f01cc048408f807d00f401b401580ec01f804a00080038011004b40a480060262000003f806b0248049403f0129⟩, ⟨0x1bd60a402a412c0790380124076029,35,0x2a40718077017c02f404e802201280030007000b000001ac092012500fc02900960131025a052405d8075014e01b009480b300fe01bc0730121023e01f403d006d⟩, ⟨0x1b0acdd04602000f1074039c1920b505682a410e07002c00e0040019,8,0x12e02e801a00ae015602ec06000dd⟩, ⟨0x37ac0c005a81c0076029,57,0xc401b8031c06f0057012e00540300098014200f403280b8029802480a5814a014e01b008f0075014802cc03780e60242047c03e807a00da04b004d0100020c03c407e802a01ce00d801580ec01f804a00080038011004b40a480060262000003f806b0248049403f0129⟩, ⟨0x1bd606002d4076029,61,0xc50212010401280b5012402c40990059026000800a6811d00a8030005d802b0054027c0790105020c03b0073810001fa03f001c0128025a004003980740244048c03a8001014802cc03780e60242047c03e807a00da04b0003000000fe01ac094809a029200d8098805a01100490092807e⟩, ⟨0xdeb030016a03b,64,0x420274050009201c400b004b0099012e001c01d803400ae03c407d00e70200046400900fd01f80190062004b019e010c03300b5009e04a80228050029c01cc024004900e8019c034005b00aa04800910123023c032c090811f00fa01d4000007f014601ac094809a029200d8098805a01100490092807e⟩, ⟨0x6f5818003b,23,0x3d007d8030006600f0004805f029e00d8044006700d0047c03e8123000001fc0358124024a01f80948131⟩, ⟨0x21103401940b00490120050010005,5,0x2e0004007c00d8101⟩, ⟨0x1bd609a8264076035,38,0x4009e009a04ac00e003d00c4025c04e80b5018e032003c809202a204b4097804300e601d0003009a029200440048131000001fc0358124024a01f809480f7020803d808380f8⟩, ⟨0xdeb02d0076038,37,0x9201bc006c04b809d000404ac026002d0094054807400f701ec00c009001220196048403a800601340524008800900be048c08f807d0262000003f806b0248049403f0129⟩, ⟨0x6f5816803b,12,0x25e00dc033015300be047c03e81230248049403f0131⟩, ⟨0xdeb00ec072035,4,0x25e00dc0330131⟩, ⟨0x6f58076028,21,0xd0009e011402400490240048809180cb0242047c03e8075014601ac092012500fc04a40a80154⟩, ⟨0xdeb02a0076035,30,0x50802f002a03d0078005701d6046401580ce00ce016c003012d02ac052400880090262000003f806b0248049403f01290236018c0aa0155⟩, ⟨0xdeb01d4076035,27,0xa00590072012e018803080a8016601bc0730121023e01f4036807a000c05240048131000001fc0358124024a01f80948155⟩, ⟨0x6f58076035,55,0x2e001e8081016a029803c8092020e054407c00f6005e056006000bb02ae0554047006300120044039807400ce016c03a80a4016601bc0730121023e01f403d006d02580018098800000fe01ac094809a00ec0540090012202460490092807e02a804b40ab0149⟩, ⟨0xbc03a01820b505682a414c0a004a02200f206802c0100070034,12,0x168017403281100170042804080c101ae035406600d0⟩, ⟨0x1bd60a403a415203b,14,0x36013201a80290059807f00de0398090811f00fa04a403d006d⟩, ⟨0x6f581d00a904081e408203b,25,0xe1015401b004e808a011202e009600bb018001d405200b300fe01bc0730121023e01f4094807a00da03400aa0150⟩, ⟨0x6f581d00a903c8104076038,49,0xb400ca01740830032004c039c07e004002b80018000006b0248049403f009a01aa04b40ab014902b200d4022008b0262044008500c101ae033009600d002a8054005d80c000ea0290059807f00de0398090811f00fa04a403d006d⟩, ⟨0x37ac0f90548104076038,41,0x5c012e00c801a00290164011c08f004900900018000006b0248049403f009a029203540aa012c02b202ec0600075014802cc03f806f01cc048408f807d025201e803680350088022c0a80131⟩, ⟨0x1bd60548104076038,29,0xd011401b004900d401a6057405a815e00b401cc03a000000d60490092807e014802cc03f806f01cc048408f807d025201e80368131⟩, ⟨0xdeb03a415203b,31,0x4d007f0135020601b00ad80d4014802cc03780e60242047c03e807a00da035c03b015002400488091801002ac000003f806b0248049403f0129⟩, ⟨0xdeb02a4076038,51,0x360065005e017202d809a806e010c021403601110220043c093810b02140204060816002be034006600c0017601cc03a0075014802cc03f806f01cc048408f807d025201e803680d700ec048009101230248049403f00d502a805400960159⟩, ⟨0xdeb01c4076038,39,0xf804f0097013a031c06400c40232024802b80b500400060098007300e8026806700f001d60408077010701de00ac0b08010025a05240030131000001fc0358124024a01f80948156⟩, ⟨0xdeb03a0076038,67,0x36c06680e500f802b404f8102012e04ac00380ee022a045005e011601c0030c03a80870224045c05780220028015c08e00b001e003ac0158010025a0524003013102ac000003580a4016601fc03780e60242047c03e807a00da035c06a81540258049c036016202520230067016100ec048009101230248049403f0150⟩, ⟨0x6f58076038,65,0x800018019404900b501be058c0410112022e02bc0508022002a005002b8127023801b005801620210041c08100f001de03b8075808c005603380b0807300e80290059806f01cc048408f807d00f401b409600060262026806b807602a00480091012302a804b40a4801002ac000003f806b0248049403f0129⟩]
def os : List (Nat × Nat) := [(314,0x6f581b00c005482600f203b), (315,0x37ac0d806002a40f003b), (316,0x1bd606c030015203b), (317,0x6f583001780a401e40e004902000ec06a029), (318,0x6f581b00a903c8100076029), (319,0x37ac0d80548264076029), (320,0x37ac0d805481e00c003b), (321,0x37ac0d805481e0076029), (322,0x1bd610c83041520790380104076029), (323,0x1b92db26c2829010007883a81d00e7070836015a0a004c022010e0790380194052019), (324,0x1bd606c02a4076029), (325,0xdeb036015203b), (326,0xdeb03600f203b), (327,0x1bd606c030416a03b), (328,0xdeb036016803b), (329,0x6f581b003b), (330,0x6f581800b503c01c0076029), (331,0x1bd60a402a412c0790380124076029), (332,0x1b0acdd04602000f1074039c1920b505682a410e07002c00e0040019), (333,0x37ac0c005a81c0076029), (334,0x1bd606002d4076029), (335,0xdeb030016a03b), (336,0x6f5818003b), (337,0x21103401940b00490120050010005), (338,0x1bd609a8264076035), (339,0xdeb02d0076038), (340,0x6f5816803b), (341,0xdeb00ec072035), (342,0x6f58076028), (343,0xdeb02a0076035), (344,0xdeb01d4076035), (345,0x6f58076035), (346,0xbc03a01820b505682a414c0a004a02200f206802c0100070034), (347,0x1bd60a403a415203b), (348,0x6f581d00a904081e408203b), (349,0x6f581d00a903c8104076038), (350,0x37ac0f90548104076038), (351,0x1bd60548104076038), (352,0xdeb03a415203b), (353,0xdeb02a4076038), (354,0xdeb01c4076038), (355,0xdeb03a0076038), (356,0x6f58076038)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 314 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x2aa953ca7e539299948ca365192891418a044f12778fcc7d03b71d18c786102d710f07f83dc1eb0f487942a414d094049c24812208e844c22211008684082020f607303901b00d6062030c17e0bb050828013609804b8258106072037815807803a01700a4048020 else 0x5d0ae7973ab9b5cbae5971eb865c12e056fcb7a5bcade16e8b735b92dc56dab685b1ad756a4b4a5a4aba1574a7a53729714aaa4251f28dd4149fc4eca71d372949471235d142896437a1350127cb3d21e88e346b53329980c365de2da16c8b585ab2d515e4ada566) else (if page<3 then 0x92ac92248722790fc86e41f1b98d3c69a2f91748b0457e2b913a879c39e1c70da867430a17908183ec1f20f303d81c40be05d026812bf09f50f3679abc01daaecc75fbad1d32e276ab33c997ecbc647b231916c8a644b16d894c366113069830c1760b30417f0bd6 else (if page<4 then 0xbfc5fc2fdd7edbf65f52fa57d0be7df3af9b7ccbe5df06f757b8bd7debaf5b7acbd5deaaf3979bbccddfee95746b925be2dd56cdb5cdac2d5d652b26d87abdf5dcaead6cab4d593ac6560eae556bab4d586a8351fa80527e90145ea2e511287f4279a44b5a5a327f else 0x369fb4cda5ed2768fb3dd97eca7651b20d7febb75c9adcd6d6b2b5799edcd565b72d996acb4659f2cd965cb2658b2a9952ca8653b299945c99e4cb25f92ec70633f1998b2c566283131897c4ae253127876c37e1b30b384dc01e00b003800))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6522 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6522 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6522 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6522 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 39, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6522 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 295) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6522 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (i)-0) := by
  by_cases hh128 : i<128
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
    · by_cases hh256 : i<256
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6522) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg295 : ∀ k : Fin 1, 6565 ≤ seedRef (295+k.val) ∧ seedRef (295+k.val) < 6609 ∧ seedMask (295+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (295+k.val)-6565) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 295 ≤ i) (hi : i < 296) : 6565 ≤ seedRef (i) ∧ seedRef (i) < 6609 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-6565) := by
  have h := origin2Pg295 ⟨i-295,by omega⟩
  rw [show 295+(i-295)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6565 ≤ i) (hi : i < 6609) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (i-6565) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 6565+(i-6565)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt2 (i-6565) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg296 : ∀ k : Fin 1, 6609 ≤ seedRef (296+k.val) ∧ seedRef (296+k.val) < 6669 ∧ seedMask (296+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (296+k.val)-6609) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 296 ≤ i) (hi : i < 297) : 6609 ≤ seedRef (i) ∧ seedRef (i) < 6669 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-6609) := by
  have h := origin3Pg296 ⟨i-296,by omega⟩
  rw [show 296+(i-296)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6609 ≤ i) (hi : i < 6669) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (i-6609) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 6609+(i-6609)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt3 (i-6609) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg297 : ∀ k : Fin 2, 6826 ≤ seedRef (297+k.val) ∧ seedRef (297+k.val) < 6867 ∧ seedMask (297+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (297+k.val)-6826) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 297 ≤ i) (hi : i < 299) : 6826 ≤ seedRef (i) ∧ seedRef (i) < 6867 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (i)-6826) := by
  have h := origin7Pg297 ⟨i-297,by omega⟩
  rw [show 297+(i-297)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6826 ≤ i) (hi : i < 6867) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7) (i-6826) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 6826+(i-6826)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt7 (i-6826) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg299 : ∀ k : Fin 5, 6867 ≤ seedRef (299+k.val) ∧ seedRef (299+k.val) < 6912 ∧ seedMask (299+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (299+k.val)-6867) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 299 ≤ i) (hi : i < 304) : 6867 ≤ seedRef (i) ∧ seedRef (i) < 6912 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-6867) := by
  have h := origin8Pg299 ⟨i-299,by omega⟩
  rw [show 299+(i-299)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6867 ≤ i) (hi : i < 6912) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh8) (i-6867) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 6867+(i-6867)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt8 (i-6867) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg304 : ∀ k : Fin 1, 6912 ≤ seedRef (304+k.val) ∧ seedRef (304+k.val) < 6952 ∧ seedMask (304+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (304+k.val)-6912) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 304 ≤ i) (hi : i < 305) : 6912 ≤ seedRef (i) ∧ seedRef (i) < 6952 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (i)-6912) := by
  have h := origin9Pg304 ⟨i-304,by omega⟩
  rw [show 304+(i-304)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 6912 ≤ i) (hi : i < 6952) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh9) (i-6912) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 6912+(i-6912)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt9 (i-6912) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg305 : ∀ k : Fin 9, 6952 ≤ seedRef (305+k.val) ∧ seedRef (305+k.val) < 6992 ∧ seedMask (305+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (305+k.val)-6952) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 305 ≤ i) (hi : i < 314) : 6952 ≤ seedRef (i) ∧ seedRef (i) < 6992 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (i)-6952) := by
  have h := origin10Pg305 ⟨i-305,by omega⟩
  rw [show 305+(i-305)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 6952 ≤ i) (hi : i < 6992) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh10) (i-6952) := by
  simpa only [show 6952+(i-6952)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt10 (i-6952) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6992, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State10) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs297 : i < 297
  · by_cases hs295 : i < 295
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs296 : i < 296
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
  · by_cases hs304 : i < 304
    · by_cases hs299 : i < 299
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
    · by_cases hs305 : i < 305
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
theorem osLen : os.length = 43 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh11) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 43, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<43) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<43) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State11]
  by_cases h : i<6992
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6992 < 43 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6992) hj
    change Sat f (wantedMask (i-6992))
    rw [q]
    exact outGood f good _ hj
