import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x6e480ca004, 0xe005, 0x86408802400a0030010005, 0x8440ca0440168050010005, 0x1b0a10483e41b209901a8090018005, 0xb401a005, 0x13401a005, 0xdc9097049014009a03800f205501d80a4028005, 0x2a80d402a005, 0x124019404a005, 0x4b00ca04d01d80b4052005, 0x1b0ad4d05c01e00e806c032418c0a004702201000710328140052005, 0x25807103280ec05a005, 0x1b92d8566301f20d906481c8070005, 0x12c85300d805c0280134088005, 0x32812408a005, 0x32815408a005, 0x29006802c0134092005, 0x5200d006502c0140092005, 0x5200f206502c0140092005, 0x9702900650308160092005, 0x2900710328160092005, 0x5200f20680328184092005, 0xd850330098005, 0x34018c0b0053028012c08e046022010e006, 0x4a015006801c00a4048008, 0x1b0a0a403841b209903c8140052008, 0x5200d00570280124088008, 0x5200d006102b8124088008, 0x5200d006502c0134092008, 0x290110048014009, 0x7600b, 0x9601b007803001680a804800c, 0x76013, 0x69002680b403280ec070014, 0x22805401a0070030015, 0x3a81740aa015, 0x12a015, 0x4d815207601d80dc052016, 0x4d80ec03e01c00dc064016, 0x12e017, 0xd2004d02000f907403841b00b805a026411006501d80e0048018, 0x1a9acdd06601b00b804b0220076018, 0x19ba0cc03601aa0b80500220076018, 0xcf40260076018, 0x1b0a11682e01400880438164092018, 0x1e40f107503a01c20d805c028013209604401c00c0018, 0xe483a01b00d006482e01600a004c822010e018, 0x45a0d806802c014009904a023010e018, 0x3a01b00d006482e01600a004c823010e018, 0x4620d806802e01600a004c823010e018, 0x1b00c605c029814009904b023810e018, 0x1ce0d806b82e014c0a004c823810e018, 0xd806302dc1520a004c823810e018, 0x22311086601700b504c823c10e018, 0xd806302e014c0a004f826410e018, 0x8b41f20d505c026410e018, 0xd4d06601b00b805b828010e018, 0x198c11483e41ce0d706a82a410e018, 0x3601a00b805802801320940470230110018, 0xcc02e014009904b0250110018, 0xcc03601700a004c8250110018, 0x492018, 0x19ba04f027003c01c, 0xcdd663403c01c, 0x7601d, 0x7601f, 0x76023, 0x9a02d00e803c01c00d4064024, 0x9a02d00f206501d80e006a024, 0x10007903a01b00d006502c0110070024, 0x8240e806c0340194088024, 0x4b2028, 0xc405a029, 0x1c80dc06a029, 0x2080e406a029, 0x3c80e406a029, 0x3c8104072029, 0x37adb9203881a4076029, 0x348194092029, 0x3c81a40ca029, 0x7602b, 0x12404001d80e006082e015a0a9050023008002c, 0x2d807c03801b409802c, 0x1ac0d502f01600ae056829011802c, 0x1a14cf386b01d80bc058029011802c, 0xd0a679c16202c, 0x4ba02c, 0x3881b40ca02d, 0xd63685025c08f04381c4076030, 0xa800e2031, 0x76033, 0xd20684c168034, 0x4ca034, 0xbc02000f20760388194070035, 0x12e0104072035, 0x3c81d40ca035, 0xd20684c16c036, 0xd4d690016c036, 0x3c81dc0ae037, 0x2800c00400104076038, 0x9904b81400600104076038, 0x6a682800c00388184078038, 0x5e010007903a01a00b0038, 0x2a012e03800f2039, 0x172039, 0x7a03b, 0x7e03b, 0x33741c008003041700b7056828008003b, 0x1bd603881a409203b, 0x132097049014007001e40c203b, 0x1bd6d4d01980c803b, 0x1bd607801c00cc03b, 0xd603b, 0x3440e203b, 0xe603b, 0xdeb03e00f003b, 0xfa03b, 0xfe03b, 0x6f5810c03b, 0x6a6b37412c05a82a414a03b, 0x1bd608083e418203b, 0x7c836419203b, 0x8083e419203b, 0x6f581d603b, 0x8083e41e203b, 0x33cc03b, 0x361603b, 0x6f5b72603b, 0x26412e09200c0040, 0x6a68180040, 0x26412e09201c0040, 0x4081c40c2041, 0x4081e40c2041, 0x4081e40e2041, 0x1f808003e41d00e706b8354182041, 0x1b40ca045, 0x6a68190048, 0x14409a049, 0x1840a2049, 0x1c40a2049, 0x3081640aa049, 0x3081640ae049, 0x3c81840b2049, 0x4c825c06001e40b2049, 0x11683b01c80d006683201600ad050022010e04c, 0x23007603901a00ce066832011804c, 0x96419a04d, 0x5c01e008003881b00d0050, 0x1c40c2051, 0x1a2051, 0x1b0a06c82640ac054, 0x6c281a8054, 0x3c81d40ca055, 0x6c281ac056, 0x3c81dc0b2057, 0x1b2059, 0x25c12402e4132060, 0x26412e0920180060, 0x1bd608083c4182060, 0x6e481c0060, 0x1bd607c02040e2061, 0x2a011603c81e20e80708304170061, 0x9941c2061, 0x6b182900e7063821c0d0065, 0x6b1b4299e704681c40da065, 0x1d40da065, 0x1ca065, 0x1b6407503980d4066, 0x1b9205881c80e006a, 0x36c80f107503a415206a, 0x1da06d, 0x2000f1074038419a0ad0500238110070, 0x4001e20e8073834016a0ad0548298132070, 0xf804001fe0f10738340152070, 0xe484001e20e8073834015a070, 0x7c02000f107603a01a0070, 0xa801e2071, 0xdc96d941e4072, 0x1ea075, 0x1ee077, 0x1bd607c01f80f8078, 0x1f2079, 0x1bd607f03f00fc07c, 0x202081, 0x1a906802c015a0a004f0238110087, 0x23007883a01ce0e40660324110087, 0x264112087, 0x87418c0b7054826411c087, 0x25c11e087, 0x2bc11e087, 0x33c11e087, 0x4f826412e087, 0x5b826412e087, 0x6b826412e087, 0x43a0c6053027c132087, 0x6d81f20e705b82c8132087, 0x7382a414e087, 0x73832418e087, 0x7201f20e706c0340192087, 0x8701a00b00500238118088, 0x8b41a00b00500238118088, 0x118834015a0a9050027411c088, 0x2b413a08d, 0x33415a08d, 0x1a208d, 0x5a8274132095, 0x6a01d00b505682a414c099, 0x5c82d4152099, 0x6082e4152099, 0x7c82e4152099, 0x25c1240380172099, 0x6c8354192099, 0x708364192099, 0x7083641aa099, 0x7c83641aa099, 0x7c83841b2099, 0x5e82d415a09d, 0x23007c83d81d00e706c03181700a6, 0x4b20a8, 0x3900f106c032418c0a9, 0x74839c1920a9, 0x7c83a41ce0a9, 0x7883b419a0ad, 0x7e83c41da0ad, 0x6c81680b3, 0x4ca0b4, 0x7c83d41aa0b5, 0xfc04001fe0f9074039c1b00b8, 0x7e02000f907a039c1b00b8, 0x26412e09201c00c0, 0x3a41ce0c7, 0x3c41a20c9, 0x3c41a20cd, 0x3c41c20d1, 0x7e83e41ea0d5, 0x45810107903c41d40e1, 0x7c83c41d20e7, 0x11083f81f80e7, 0x6f5b47e0f3, 0x432115, 0x422129, 0x41812d, 0x42212d, 0x43212d, 0x42212f, 0x43212f, 0x408135, 0x412135, 0x41a135, 0x420135, 0x432135, 0x40a137, 0x432137, 0x410141, 0x418141, 0x420141, 0x432141, 0x410149, 0x41a149, 0x422149, 0x430149, 0x41214d, 0x41816d, 0x43016d, 0x422171, 0x430171, 0x430179, 0x440199, 0x450199, 0x45a199, 0x462199, 0x4381a9, 0x4401a9, 0x4441a9, 0x4581a9, 0x4621a9, 0x4581ab, 0x4421ad, 0x4581ad, 0x4581b3, 0x4581b7, 0x4581c1, 0x4521c9, 0x45a1c9, 0x4581f1, 0x4581f9, 0x4601f9, 0x9704b0248, 0xa844b8248, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3535a41, 0x358da9b, 0x3615ac7, 0x1bd608083c418203b, 0x28413203b, 0xce03b, 0x6f5815803b, 0xf1074039c1c20d805a82b41520a004c821c0e0018, 0x6f584900b402a80ec018008, 0x4462210cc03601700b5050026410e018, 0x1bd606c81a4076029, 0x8c01e20ec073838415a070, 0x1bd602a80ec05a018, 0x20d05a02a00ca03b01c00dc052024, 0x1bd605c80ec05a018, 0xdeb030016a07901d80e005a018, 0x6f581f00c105a80ec05a018, 0xdeb02e0076028]
def ts : List Step := [⟨0x37ac0b503c80ec05a018,10,0x268136010404dc05b0128025201fc09c0135⟩, ⟨0x1bd605a80ec05a018,43,0x42804a00f4011801b402c000c011201c003d807d0170039408f003801c6035c03a013900ee000003780a80164020003980ef024a048c03f012c00f801c40160124024c049c0940129013004cc03f8135⟩, ⟨0x37ac0f903880ec05a018,63,0x26800d803a0118003c09a0103011203c8063804e001801c802000420082002401f000000de0078021801f0042046c086802b01ae02ec091012b0094018406200e10230046401c0098026601dc0160124024c02a0059008000e603bc092812c00f801c402e013a024e04a0094807f024601f809c0135⟩, ⟨0x1bd607c80ec05a018,38,0x7580ee01ca039003e80ed00e004ec086011e005600e006b8122015002c8040007301de0494091807e025801f0038812b017600b00920126024e04a00948077013004cc03f8135⟩, ⟨0x3b01d00e406c034019a0b80580280132094046021c098018,6,0x4900bf006400c401d80bb⟩, ⟨0xdeb00ec05a018,71,0x7004480a0012e035006b013d004a03a406600030154005c04400ab00e002a400c800a0040003007880f3020803e8022804c00a002d409e005c0274012400f0138026a0260099800500ea008400f807600e201a8028804300ee01f0059007301de0494091807e014e04b4004803e00000200037812c025600b00920126024e04a0094807f⟩, ⟨0xdeb03401900700368130076018,54,0x41005f008804a802e00f90160033c083811d0226014c048801700ea01a802d80a7025a0024000012b017600b00920056024c049c0628077015002a803800b2010001cc0778125024601f803e007101b6048002b813e007c02ac053006f025004a403f812c⟩, ⟨0x1bd610484d01b20b403a00ec03000c,28,0x16a0130002004400b801d403b006a00b6048c03f002c024804980938009000002000378128025201fc09600480240015c09f003e⟩, ⟨0xdeb03641a00c803801b4076018,57,0x64009a02d4041007d025402e0056814001f604040810105003a001809f80a600ea01d8000006f025a00b00920126024e0078021801f0042031403b80a8015401c009600b2010001cc0778125024601f803e007101b6027009880480240015c09f003e011204a0094807f⟩, ⟨0x6f581b206c0268124076018,43,0x2d403000d700460260012000e008e041800100f002040414045001d000c01d4020807600580490093012700120078021801f0042027009880480240015c09f003e001e0000040006f025004a403f812c⟩, ⟨0x6f581b20d006401c0076018,48,0x1cc03b009500e20160033c08e81130122037c00b814202820000053806f025a04ac05d802c024801580930127018a01dc05400aa00e004b0059008000e603bc092812300fc01f003880db0240015c09f003e011204a0094807f⟩, ⟨0xdeb04b01b20c805c01c0076018,73,0x3f0180036401e0055021c04580898111019e01e00a00025014c02ac00100fb028400180810105002e004807480cd012c050c007808900820108091012d00120000037812b017600b00920056024c049c094012900fe0078021801f0042031403b80a8015401c009600b2010001cc0778125024601f803e007101b6027009880480240015c09f003e⟩, ⟨0x6f581e20c902a8134076018,42,0x678114025e02e800300930000029c037812d017600b00920126024e04a0094807f003c0120021801f0042031403b80a8025802a8059008000e603bc092812300fc01f003880db0240015c09f003e⟩, ⟨0x6f582da0e003c8154076018,21,0x5d001001b8003810101f20420083800000de04a0094807f025801200900057027c00f80500080⟩, ⟨0x6f581b20c905c01c0076018,46,0x290082010a02e0023005301be05180660017028a026400800680140026005a80d501a801e803a8076025a0024000008000de04ac0160124024c049c094012900fe048406d80700258027009880480240015c09f003e⟩, ⟨0x37ac0d905c01c0076018,22,0x81801201e402580a201430112051c000008000de04a0094807f0258027009880480240015c09f003e⟩, ⟨0x1bd606c81c0076018,17,0x14301aa03a80698148007c00b00920126024e04a0094807f00ae04f8038012c⟩, ⟨0x1bd605c8124076018,34,0x80810500ca00480480082016a022c05180d101a40274069806900ea01d8000008000580490093012701b6013c024012000ae04f801f006f025004a403f812c⟩, ⟨0x4d016807903280ec052024,9,0x45009801700938128025201fc091807e⟩, ⟨0x353426412e03c81e20e807083601700a004380e406a018,13,0x10e014400e4040808200c4012c025012702420120090003e⟩, ⟨0x6f582680e105c01c0076018,42,0x14807d00e8052c004800000de02ec024014c00b80388097012d0150052405500b2010001cc03e007101b6048001f00700258015c09f012b00580490093012700ee03bc092812300fc04a0094807f⟩, ⟨0x37adb0a13209702900f207883a81d00e106c02e015a0a004c821c0e006502c0124030005,13,0xac017a005c017009f013c004400a00bb009e0120090003e⟩, ⟨0x37ac0e10380124076018,61,0xb701c002b809900ec023a00c801680cb029c00fc01b80a4020803e80a680e2025c03a803a8041008401d80910000025a04ac05d802c024801580930127018a01dc05400aa00e002c8040007301de0494091807e00f801c406d8149009e01200900057027c00f80378128025201fc096014a⟩, ⟨0x37ac10007403040c20590248104076018,31,0x21c04d009800e80478047008d011e00b405400b2010001cc0778125024601f8096007c00e204ac05d802c024804980938128025201fc03b814a⟩, ⟨0x37ac0b40380124076018,59,0x47c08780e5007a02cc01280740088008803700fb0202041400a01500254012c073008300b80388035005b01500024000006f025602ec0160124024c049c094012900fe01dc02400aa00e004b0059007301de0494091807e00f801c406d812000ae04f801f0149029402800a78080⟩, ⟨0x1bd60380124076018,38,0x98010e0224044c08880cf02a20528096812b005804900930127025004a403f80c500ee02a00550070025802c8040007301de0494091807e00f801c406d812000ae04f801f0149⟩, ⟨0xdeb01c0076018,41,0xec01a602bc017811c01d00370063008902a405240550070015002c8040007301de0494091812c00f801c4096812b017600b0092007700ac04980938128025201fc03f00db0240015c09f003e⟩, ⟨0xdeb02e4076018,34,0x7c00fe008a017003300b501a00344069009d00d201d403b006a024601f80160124024c049c0048000010001bc094012900fe04b006d812000ae04f801f0153⟩, ⟨0x9701e00c005a01c40d006503080ec052024,22,0x5300940088042407c810001fe0210032804b010401a802d80e200b8049c094012900fe048c03f0095⟩, ⟨0x6f5826810005a00ec070018,42,0x8f00e50070035c04c00b300100110011006a00b601dc05400b200e603bc092807c00e200b0092012602a80170093812300fc01d00a580480240015c09f0009007c0000040006f025004a403f812c⟩, ⟨0x37ac13406082d0076018,41,0x10e023400a806c006c0182020c031004b0094055803c807402960488096800900000200037812c025602ec0160124024c01dc024012000ae04f801f015401c401700938128025201fc091807e⟩, ⟨0x37ac21105a00ec072018,45,0xd8006a020c03a006200960130025012b0058049006d80e200b80290082006f015002c803980ef024a048c03f012c00f801c402700480240020002c80f500ee04980938128025201fc02d01530242015c09f003e⟩, ⟨0x6f582900f906c81c4076038,16,0x1120054006809c00e60100091004200820000040006f025004a403f812c⟩, ⟨0x1bd60a404d81f20e804700ec070018,51,0x2d006d0027019400a0030803f006600d401b815900820108035805b024404b409580bb005804900930127018a036c0390154014801bc0940077015002c803980ef024a048c03f012c00f801c402701530090048002b813e007c0200094807f⟩, ⟨0x37ac0e805a0184076018,63,0x224005801a00dc005805080b502b4056002c80a401fe03f007a8109020803e407b80fa02ae055404a807500ec02a0059007301de0494091807e00f801c4004800000de04b009580bb005804900930127025004a403f8077003c010c00f802100b401380240120010002c40a9812100ae04f801f00e2⟩, ⟨0x1bd607402d0076018,60,0x13400d004d809c00ce01780430060016a056802c810b01f803d408200fb01ee03e80ab804b013c02040ad805c01c401d403b006f025600b00920126024e04a0094807f018a036c03b80a8016401cc0778125024601f8096007c00e20168090804e02a601200900057027c00f80400154⟩, ⟨0xdeb03a0076018,52,0x284022400b80c6014a033006180c9017200d8098010e0224044c0880111019e0570000006f025a04ac05d802c024801580930127025004a403f80c501b6048002b813e007c01dc05400b2010001cc0778125024601f8096007c00e201c80a98154⟩, ⟨0x1bd606c8234076018,32,0x284005c05280cc024c049c000006f025a054c04480dd02ba036c0900057027c00f805400b2010001cc0778125024601f8096007c00e204a0094807f⟩, ⟨0xdeb0364076018,61,0x630134009803080c2005002f000c00c802bc016407e80f6020a004c04e0001000001bc09580bb0058049002b0126024e0120062807700e4016809080e7016a037803b00750118022406e815d01b6048002b813e007c02a0059008000e603bc092812300fc04b003e0071025004a403f8153⟩, ⟨0xd806802e016a0b0056829014009d04c821c058018,10,0x2a0117022a02f8018003b01b2033805d80cb⟩]
def os : List (Nat × Nat) := [(313,0x37ac0b503c80ec05a018), (314,0x1bd605a80ec05a018), (315,0x37ac0f903880ec05a018), (316,0x1bd607c80ec05a018), (317,0x3b01d00e406c034019a0b80580280132094046021c098018), (318,0xdeb00ec05a018), (319,0xdeb03401900700368130076018), (320,0x1bd610484d01b20b403a00ec03000c), (321,0xdeb03641a00c803801b4076018), (322,0x6f581b206c0268124076018), (323,0x6f581b20d006401c0076018), (324,0xdeb04b01b20c805c01c0076018), (325,0x6f581e20c902a8134076018), (326,0x6f582da0e003c8154076018), (327,0x6f581b20c905c01c0076018), (328,0x37ac0d905c01c0076018), (329,0x1bd606c81c0076018), (330,0x1bd605c8124076018), (331,0x4d016807903280ec052024), (332,0x353426412e03c81e20e807083601700a004380e406a018), (333,0x6f582680e105c01c0076018), (334,0x37adb0a13209702900f207883a81d00e106c02e015a0a004c821c0e006502c0124030005), (335,0x37ac0e10380124076018), (336,0x37ac10007403040c20590248104076018), (337,0x37ac0b40380124076018), (338,0x1bd60380124076018), (339,0xdeb01c0076018), (340,0xdeb02e4076018), (341,0x9701e00c005a01c40d006503080ec052024), (342,0x6f5826810005a00ec070018), (343,0x37ac13406082d0076018), (344,0x37ac21105a00ec072018), (345,0x6f582900f906c81c4076038), (346,0x1bd60a404d81f20e804700ec070018), (347,0x37ac0e805a0184076018), (348,0x1bd607402d0076018), (349,0xdeb03a0076018), (350,0x1bd606c8234076018), (351,0xdeb0364076018), (352,0xd806802e016a0b0056829014009d04c821c058018)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 313 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x2d9134c9524a6250927493849924211fc8fa47c23d11e48f047723a91888b8450227913887242d20210087e63ee1e48edc7122d715909d04ba24a12208cc43c151093849024412108f047423611008684242040f6078035818608a03f01c40de06a01d00ac048020 else 0x5cf2e7572eb965c82e3d71cb855bf2de96f2b785b92dc56dab685b1ad756aeb4e5a52d255d0ae755d2a89534a9954729f54f4a5c527a929484a3e4eca73d372933471238118e8c445b22c114286f426a0c90367f93fc1fd4f9c7cb38b1c44e1c70c377986cbbc5b4) else (if page<3 then 0x921c8fe47523490ec86241f1b98d346762f91778ba45822b9123873c37e19d0bc84e41f60f303d81c40ba0590257f7bf85f84fa87cc3e59eb6f0076cbb55d98ebf757ba65cf0e5b6ef3619ac6d116843415a06cfb67d33cd9e4cbc644316d894c4861c30d97c4ba1 else (if page<4 then 0xbf6dfb2faf7d2be85f3af9b7ccbe5df0ef837bcbdd5ee6f5b790bbfdd3ee8d727b815baad9b6aeb4fd94ac3f61eafa5796bb35b8ad95652b19583ab0d4fa901465a3151868bd45ca2b5116889441a1fceee6ab34899c4ae25692b09514a5e4ff25e92ac93a49b24b else 0x1affd7f6bef5f1af5d796bb75c9adfd6f6b775b9abcd2ce6ab2d996acb4659f2cd965cb2658b29b94cca2e5132658e0c6fe33b1778afc51e28313b898c4be257129893c44621f10d884c37e16f0b384fc266033007801c005ffefe17ee))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 42, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6522 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 298) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6522 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6522) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (i-0) := by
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
theorem origin2Pg298 : ∀ k : Fin 1, 6565 ≤ seedRef (298+k.val) ∧ seedRef (298+k.val) < 6609 ∧ seedMask (298+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (298+k.val)-6565) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 298 ≤ i) (hi : i < 299) : 6565 ≤ seedRef (i) ∧ seedRef (i) < 6609 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-6565) := by
  have h := origin2Pg298 ⟨i-298,by omega⟩
  rw [show 298+(i-298)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6565 ≤ i) (hi : i < 6609) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (i-6565) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 6565+(i-6565)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt2 (i-6565) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg299 : ∀ k : Fin 1, 6722 ≤ seedRef (299+k.val) ∧ seedRef (299+k.val) < 6777 ∧ seedMask (299+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (299+k.val)-6722) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 299 ≤ i) (hi : i < 300) : 6722 ≤ seedRef (i) ∧ seedRef (i) < 6777 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (i)-6722) := by
  have h := origin5Pg299 ⟨i-299,by omega⟩
  rw [show 299+(i-299)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6722 ≤ i) (hi : i < 6777) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5) (i-6722) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 6722+(i-6722)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt5 (i-6722) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg300 : ∀ k : Fin 1, 6826 ≤ seedRef (300+k.val) ∧ seedRef (300+k.val) < 6867 ∧ seedMask (300+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (300+k.val)-6826) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 300 ≤ i) (hi : i < 301) : 6826 ≤ seedRef (i) ∧ seedRef (i) < 6867 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (i)-6826) := by
  have h := origin7Pg300 ⟨i-300,by omega⟩
  rw [show 300+(i-300)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6826 ≤ i) (hi : i < 6867) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7) (i-6826) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 6826+(i-6826)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt7 (i-6826) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg301 : ∀ k : Fin 12, 6867 ≤ seedRef (301+k.val) ∧ seedRef (301+k.val) < 6912 ∧ seedMask (301+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (301+k.val)-6867) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 301 ≤ i) (hi : i < 313) : 6867 ≤ seedRef (i) ∧ seedRef (i) < 6912 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-6867) := by
  have h := origin8Pg301 ⟨i-301,by omega⟩
  rw [show 301+(i-301)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6867 ≤ i) (hi : i < 6912) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh8) (i-6867) := by
  simpa only [show 6867+(i-6867)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt8 (i-6867) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6912, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State8) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs299 : i < 299
  · by_cases hs298 : i < 298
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
  · by_cases hs300 : i < 300
    · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin5Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs301 : i < 301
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 40 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh9) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 40, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<40) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<40) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State9]
  by_cases h : i<6912
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6912 < 40 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6912) hj
    change Sat f (wantedMask (i-6912))
    rw [q]
    exact outGood f good _ hj
