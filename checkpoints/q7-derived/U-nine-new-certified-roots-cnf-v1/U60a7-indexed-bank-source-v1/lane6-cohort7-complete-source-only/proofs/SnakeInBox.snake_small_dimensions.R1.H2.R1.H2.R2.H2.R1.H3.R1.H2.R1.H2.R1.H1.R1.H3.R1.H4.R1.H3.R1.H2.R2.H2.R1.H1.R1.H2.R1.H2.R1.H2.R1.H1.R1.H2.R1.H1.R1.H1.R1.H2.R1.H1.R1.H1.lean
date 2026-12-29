import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0x1a806402a005, 0x2a806402a005, 0xd4d69002680b401d80a4032005, 0x5200e206702a8124032005, 0x4a015006701c00a4048005, 0x1680a404a005, 0x1a80a404a005, 0x4a015006701c00b4052005, 0x25806c01d80b4052005, 0x3481a1309402d816806803380c0052005, 0x4a015006701c00d4052005, 0x342812c05600ec052005, 0x1ac6d4d05201e20d10338134052005, 0x2a812408a005, 0x290068026812408c005, 0xd850330098005, 0xd8505201f20d904c819c0c2005, 0x34018c0b0053028012c08e046022010e006, 0x114831814c096047022010e006, 0x9402a00d00300148098048008, 0x9402a00d003801800a404c008, 0x5200e206802c0124088008, 0x290110048014009, 0x7600b, 0x76013, 0xaa01d00b805702a8110032014, 0x9482d007803801b00d4048014, 0x4d80ec03e01b80c804c016, 0x12e017, 0x1a9acdd06601b00b804b0220076018, 0x22311086601b00b804e026410e018, 0x54012807283601a00c905c02c01520a4050026410e018, 0xd406601d00d805c02c01520a4050026410e018, 0x11883601700b5050026410e018, 0xd4d06601b00b805b828010e018, 0xcc03601700a004c8258110018, 0x492018, 0x1c80d4052019, 0x1c80dc052019, 0x2080e4052019, 0x28009902080ec052019, 0x1c00a0030417c0b805a82b4076019, 0x5200d006702b8140092019, 0x6c826412e019, 0x1b407a03641780b805a8290132019, 0x920132019, 0x19ba04f027003c01c, 0x7601d, 0x7601f, 0x76023, 0x4b00e204d01e00b4054024, 0x9a02d00e803c01c00d4064024, 0x9703900e506c034019208703380a404e025, 0x4b815c07103380ec05e026, 0x1a14cf384b815c06702780f805e026, 0x4d80ec03e01c00dc064026, 0x3380bc052027, 0x3380dc052027, 0xd0a679c35c0eb043819c052027, 0x34819e705b02b8052027, 0x19c08e027, 0x14e027, 0x4b816207103380ec05e029, 0x1c4062029, 0x960062029, 0x1c80dc06a029, 0x2080e406a029, 0x685025c08f043819c076029, 0x3881a40ce029, 0x7482a414e029, 0x960152029, 0x7602b, 0x4001d80c105f02f01700ad052028011802c, 0x6a683580ec05e02a814802c, 0x11083b01780b005702b414802c, 0x6a6815802c, 0xd0a679c16202c, 0x4ba02c, 0x97015a02d, 0xd0a679c35c0eb054823810e02e, 0x6b81dc0be057829811c02e, 0xd0a679c15c02e, 0x6a6815c02e, 0x6202f, 0x96415e02f, 0x97015e02f, 0x1a1409702a414e087038819c076030, 0x76033, 0x2e807c03c01d40c8034, 0xd20684c168034, 0x99016a035, 0xd20684c16c036, 0xd4d690016c036, 0x350136074029010e07603380ec070037, 0x3b819c0ae037, 0x16e037, 0x2800c00400104076038, 0x7a03b, 0x7e03b, 0x2800c0040018408203b, 0x2e40ce03b, 0xdeb03900ce03b, 0x3440e203b, 0xdc983e00f003b, 0xdeb03e00f003b, 0xfa03b, 0xfe03b, 0x6a6b37412c05a82a414a03b, 0x1bd608083e418203b, 0x7c836419203b, 0x8083e419203b, 0x6f581d603b, 0x8083e41e203b, 0xdeb03f81f803b, 0x33cc03b, 0x361603b, 0x6f5b72603b, 0x1a14cf384b81520a7043819c09e03e, 0xe004001f20c105a82b4140040, 0x7e83e41d00d806082d4140040, 0x7001820be05e02e0140040, 0x7001fe0c105e02e0140040, 0x6a68180040, 0x18a045, 0x1bc0ce047, 0x18e047, 0xd6307201d00d8044021c09c048, 0x6a68190048, 0x1c40a2049, 0x1b0acdd066017008804381840b2049, 0x2d807c03801b40c804c, 0x3081740aa04d, 0xe703b81a00cf065031811c04e, 0x6b1819c04e, 0x6c281a8054, 0x6c281ac056, 0x6e481c0060, 0x2c40e0064, 0xce065, 0x1bc0d2067, 0x1dc0de067, 0x1ce067, 0x1d2069, 0x1da06d, 0x1de06f, 0x4ba22308003c41d00d00500238110070, 0x7c02000f107583a0160070, 0x23008003f81f80f207883a0160070, 0x2000f907a03c41d80e806c0340170070, 0x7c02000f107603a01a0070, 0x6e481e0070, 0x542070, 0xa801e2071, 0x1ea075, 0x1ee077, 0x1bd607c01f80f8078, 0x202081, 0xd8502e0152086, 0x6a681ca086, 0x1a906802c015a0a004f0238110087, 0x264112087, 0xf883401600ad04f026411c087, 0x87418c0b7054826411c087, 0x27c11e087, 0x2bc11e087, 0x4f826412e087, 0x5b826412e087, 0x6b826412e087, 0x43a0c6053027c132087, 0x146087, 0x6a01d00b805782a4148087, 0x5b82a414e087, 0x5b82bc14e087, 0x31c14e087, 0xd403a01700b505782b4152087, 0xd403a01ca0b805b82b4152087, 0x37ae1a907802e0152087, 0x6a6b376087, 0x8a41a00b00500238118088, 0x114833c19a0ad054828011c088, 0x114834019a0ad054828011c088, 0x11483c419a0b0056828011c088, 0xcc03601700a004c8258128088, 0x19806b83541700b5050026412c088, 0xcc03e41aa0b5050026412c088, 0x12406601b00b8050026412c088, 0xd403a01700b00548298148088, 0x2a4132089, 0x2b413a08d, 0x33415a08d, 0x5a8274132095, 0x6a82d4132095, 0x6d81ec0be05c02dc14c096, 0x36c0f305c02dc14c096, 0x6a01d00b505682a414c099, 0x7c83641ae099, 0x7c83841b2099, 0x13e09d, 0x12487001fa0f106082e016a0a0, 0x7042000ff07c83c81d40d806b82e01520a2, 0x4420f207503981c80a2, 0x22107e83981c80a2, 0x22107f83981c80a2, 0x6a6b3760a2, 0x1ca0a3, 0x8841e80ec07403941880a4, 0x7282b41520a5, 0x7282d415a0a5, 0x4b20a8, 0x2c415a0a9, 0x7e02000f9072836016a0a9, 0x7483941920a9, 0x7c83a41920a9, 0x7c83a41ca0a9, 0x6a815c0ab, 0x6082f416a0ad, 0x7883b41ca0ad, 0x1620af, 0x7f83c41de0af, 0x1820b1, 0x7c83d41ca0b5, 0x7e01fe0f907a03a01b00b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x3f00f907983c41b00b8, 0x1c406a03301900c5, 0x7d81fc0f807b83981b20c7, 0x12e03a41ca0c9, 0x7281980cb, 0x3c41a20cf, 0x7c83c41d20e5, 0x11803f81f80e5, 0x22808083f81e40ed, 0x5420f0, 0x6f5b47e0f3, 0x408129, 0x410129, 0x422129, 0x428129, 0x37ae129, 0x41212d, 0x37ae12d, 0x40a12f, 0x41812f, 0x42212f, 0x43212f, 0x37ae12f, 0x408135, 0x412135, 0x41a135, 0x37ae135, 0x40a137, 0x41a137, 0x420137, 0x37ae137, 0x418141, 0x420141, 0x432141, 0x37ae141, 0x410149, 0x41a149, 0x42a149, 0x430149, 0x37ae149, 0x412155, 0x41216d, 0x412175, 0x438199, 0x440199, 0x444199, 0x450199, 0x45a199, 0x462199, 0x4401a9, 0x4441a9, 0x4521a9, 0x4581a9, 0x4621a9, 0x4621ab, 0x4621ad, 0x4521af, 0x4421b5, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4461c1, 0x4501c1, 0x4621c1, 0x4421c5, 0x4521c9, 0x4421cb, 0x4601cb, 0x4521cf, 0x4601cf, 0x4521f1, 0x43a1f7, 0x4401f9, 0x4501f9, 0x4601f9, 0x9704b0248, 0x9744b2249, 0x4ca249, 0x9944b8258, 0xa804b8258, 0x542259, 0x34259e7, 0x347da13, 0x3481a15, 0x3535a41, 0x358da9b, 0x3615ac7, 0x10e83e01cc0c705f02e016e0a6050027c12c08e, 0x37241a807282d41520a605202640e0064, 0x2800ec07283601a00c906303041700b705a82c015a0a204b023811008701d80b0032006, 0x97030417e0b7038819c076029, 0x1e40ce03b, 0x37ac1f807c83d01d00e106c02e016a03b, 0x2210fc04001f20e807283601700b7, 0xf107482a40f003b, 0x14006000ec052019, 0xdeb06a016e0ad054821c0ce03b, 0xdeb86a415a0a90338100076034, 0xe004a01780b7054019c08003b01800a4048008, 0x19c076028, 0x12e05701b8076026, 0xf007303900e003b, 0x2600ce03b, 0x7c03900ce03b, 0x12c07002000c105c02dc15a03b, 0x28413203b, 0x9702500a803380dc052008, 0x7202a00ce03b, 0x2500a803380ec06e02d, 0x37ae10007c83a01920b705682a00ce03b, 0x2500a8038019c07602d, 0x37ac25d114834016e0a0047022007602e, 0x37ac128054019c07602d, 0x36141980a4039418e0b805b82c015a0a004c82380e20680260118030008]
def ts : List Step := [⟨0x128054019c07602d,56,0x1b2051000201410052054c0900110002602d005f801100680034084810401f803cc0a900a601b6015001f003a007e0054023006802a002a002f014e0012018c0248135026c019800c0033003200680a5804201a402880a40001000e0000050014d026e04e003a8145⟩, ⟨0x1bd612c07001f20c105c02dc15a03b,2,0x37014a⟩, ⟨0xdc96c282900f906c82640ce005,3,0x22800900c6⟩, ⟨0x6f584ba22909702dc11c08c04401c40ce03b,7,0x1000a880b4028a052c0a40068⟩, ⟨0x16e0a8038819c07602d,43,0x5040aa8024024004400ab806602960348051010201de011407a00ed00a00558035013d00ec03c408380f0029002fc008803400c60124003800d01e403b80aa00000140053409a8136026e04e003a8145⟩, ⟨0x38012903380ec032005,22,0x3c006e000800a80a0814b029003e803500f1027a0408077800d01e403b809a8136026e04e003a8145⟩, ⟨0x26c097043819c076037,11,0x180044801d01520078032005900ea052001d8145⟩, ⟨0x4a41a008c043819c076019,20,0x168048006e81590282052c00000a202900408077804501e803b40a28135026c04dc09c0075⟩, ⟨0xa8038819c07602d,47,0x14c02000db01680440012815b02b401740ac00bf002200d00340063009204cc03a00660296028800380fd008a03d0076800d01e403b809a8136028a0558035013d00ec03c408380f002a80000050014d026e04e00a40075⟩, ⟨0x54019c07602d,52,0x3e029c002010f014603780498097012c03a0039000e01300210045815c02ac0244028000a001a01140350076020e042c07d00f201e803c407800ee01da05500358135026c0230033013d028a052c06680ce00000288050014d026e04e003a8148⟩, ⟨0x12906c02a00ce03b,29,0xe001bc04b007400720008048403500fa02b203c4077013600cc04f40a280000140053409b813800ea009809680eb0262013c0ae80d2⟩, ⟨0xdeb06601b00b505402580ce03b,66,0x1b0016000c00a403e015501c6048405b8123019e0488052812c025604a801800e0018002e806f00d1006200c802100cd019c0000027013500e800980968068008c026406d004d00bc05300af00180066006400d0145026c02e00a580a2014004dc09c00750290019803900e800d404f40758131009e0574069014d⟩, ⟨0x4a015006701a80a4032005,2,0x60027⟩, ⟨0x3300d805402580ce03b,66,0xa78072027202bc08e813b01ca01e8040813c01b200140150141014a042408200f8011000c00af80c1018002e00188032011e01980a580cd019c02880a40001009c04d4034009901b403ac098804d00bc053000c00330032006802d816002bc0098096804f02ba034800000a0029a051409b0137027001d40998074⟩, ⟨0x19806c02a00ce03b,19,0x2a00b0805e0298057809b0148003005140198019003402800a68137027001d4027815d⟩, ⟨0x6f5c1b20b705a82a00ce03b,54,0x7200dc00280378061005200ae02b8017012902380468026011b023a048008f007a027803640150141008a041007c008f00cc05140a580a200020000050004e026a04d803a009901b403ac098802d02900098096804f01a40344026815d026e04e003a814d⟩, ⟨0x3300b7054019c076034,61,0xbf00220128042813c01b2006c02d0141001e000c086010a01ee040c044808a010202200828108018a031803780ba00e40558035007602c6034402d806b026601d009b008c00cc04f40a2814b00000288050009901b403ac098814d009a04dc09c0075005a05880a40026025a013c0ae80d2⟩, ⟨0x19805b82a00ce03b,22,0xe016000b80008004002702c801840318145000002800a68137027001d40980026025a013c0ae80d2⟩, ⟨0xcc02a00ce03b,28,0x2ac01a803b010701e203c00a6005d02ca05880998074026c04f40a40018028a00cc00c801a000002800a68137027001d4027815d⟩, ⟨0x6c82a00ce03b,39,0x40c0a0810802aa0558035007602c6019809e8148009a01780a600180066006400d005b02c0056408f810f02cc0098096804f02ba034800000a0029a051409b0137027001d40998074⟩, ⟨0xfc03e41e20e506c02e016a03b,4,0x1c003780740072⟩, ⟨0x2a00ce03b,45,0x13c0056050408200f8013a05a00b3805b00bc05800a601590258047c089010f02cc03ac04c8026026204b4026804f02ba0000050014d01a401ac036013300e804d809b813800ea019809e8018028a00cc00c801a⟩, ⟨0xdeb83a01ca0d805b819c076034,21,0x24005404440a181160162052c0a40104001a03cc000009f02d2019809a8136026e04e003a8145⟩, ⟨0x1bd711808a41e20b5052019c076026,39,0x2480430087001c02bc0a3003800a6039800880bc016002dc08a806400e8052c05e81480212011407c00d3001a03cc000009f00cc04d409b0137027001d40a28140027a05a40928127⟩, ⟨0x37ae23007883941b00b504b019c076026,29,0xe900f6032006c802a028202ec00f8120022005ac0a580bd029002cc08200d0001a03cc000009f00cc04d409b0137027001d40a28169⟩, ⟨0xdeb83c41ca0d805a819c076034,42,0x25805001b203600970141016002ec0118119022e044808c016c02b400ec02e816a01b405000998074027a052c05e81480090040008200d0001a03cc000009f00cc04d409b0137027001d40a28169⟩, ⟨0x36141980a402e016a0a004c822010e071034019c092019,8,0x17202a40448088005800140000082⟩, ⟨0xdeb86601b00b5038819c09203b,21,0x15a00ba0094012016e026601d009b01370270052c04f806600ea02f40b48148020004240230145⟩, ⟨0x6f5c1f00f006c02d40ce03b,46,0x55007f0060004005f0011016802d8086811002de020406a80bc00b001180208068013002c80188032029602f40a400b30212011407c00d300d204f40680149001a03cc000009f00cc04d409b0137027001d40a28169⟩, ⟨0xdeb88c04520f807882d40ce03b,25,0x3f027405ac08a808c029001a409e80d0029200340798000013e019809a8136026e04e003a809a026401200b48145⟩, ⟨0x37ae0f806c02d40ce03b,26,0x2e815a004802ec0880171004600bc097805c02da05c00998074026c04dc09c014b013e019803a80bd02d205200800149⟩, ⟨0x33013606c019c076018,17,0x5d02b4009005d813300e804d809b81380296027c0330075017a05a40a40026⟩, ⟨0x6f5c4521ca07883940ce03b,41,0x860124021c00700af028c00e001e805301cc004405e00ac016202dc0a0006400e804f40a580bd0290042402280f801a6034000680f30000027c0330135026c04dc09c0075028a05a408a8126⟩, ⟨0x1bd707c03600ce03b,50,0x3f801001480044040800b016c0084023004100d002600ba0124021a04400870173000805c8068014900d204cc03a013d029602f40a40132009003c407e01000212011407c00d3001a03cc000009f00cc04d409b0137027001d40a28169⟩, ⟨0xd403e41ca0b805b82b4152087,2,0x5880d7⟩, ⟨0x66425c0f905b82b40ce03b,37,0x9400e405000a3803700ac00f002880ca02ec030c05680a800e8023c09e8148009002ac0228145026a04d809b8138013e019803a80d302d2043808a811a0250044008e010d⟩, ⟨0x1bd711803f81f80f107403600ce03b,21,0x9501c401c804d01320090034c00680f30000027c0330135026c04dc09c0075028a05a40ba812c⟩, ⟨0x6f5c3320e807203600ce03b,34,0x62000b00b00118020814702f004cc03a014801e2044808a811002ee05d400680f3000004d409b01370270051407c00cc019602ac04f816900cc01d4047810e⟩, ⟨0x37ae19907203600ce03b,42,0x880b6002001a003f8081028e005006b0140008e02400bc808f027a052c05e814800020424022811002b401740bb8175001a03cc0000135028a03e009b0137027004cc03a0100013e05a40330075⟩, ⟨0x1bd70cc83600ce03b,43,0x4400800b500fc02340400087028c01dc05600bc01ae03400bd003b00ba05dc08a8123022001900998074029602f40a40109008a03e0069800d01e6000004f8066026a04d809b813800ea05140b48175⟩, ⟨0x6a026c12e07c839416a0ad052019c076019,21,0x5f011c00a00a3003f00ba02b0062017601ae04cc03a0136026e04e00a28148013e05a40330075⟩, ⟨0x35013609703a016a0ad052019c076019,22,0x1c8028011c01740a300ad007e02b0062006400b204cc03a0136026e04e00a28148013e05a40330075⟩, ⟨0xdeb83600ce03b,37,0x16f0102051c06b014002fa05f00a1805c00da04bc0150004005e05cc0bd8175001a041008000fc01f003cc09a8136011e04f40a28148000002cc04f816900cc04dc09c0075⟩, ⟨0x12e06c02d815c0ad053819c076038,40,0x160378077809601fe039c03900da00720260047008d010e00dc0a3007700c801640a28000013e019803b00d700ce05a4035017e027a0174099803f00aa014c09a8136026e04e003a8074⟩, ⟨0x35019806c02b40ce03b,48,0xe60324044807900f001b8030002a0282017c002010201fc03ec07b00f502fe00a002e80ac017800880a10136026e04e00a2814b017a05200558000013e019803a80ec026804cc03a007101ae01a809e80d301a0019c0bf0169⟩, ⟨0x33012f06c02b40ce03b,28,0xf001b8002002a028205cc08100fe01f603d807a8136026e04e00a2814b0290000004f816900cc01d4035017e027a047c08a0180⟩, ⟨0x3300d805a82b40ce03b,51,0x41800b810100fa020c03280cf008c020403e00ea013001c0037009e0114037c0b400d4027c037800c01450066006400d00bd029002cc04f8066026e04e003a80ec026804cc03a007601ae01a809e80d000ce05f80b48113022a04b008b8180⟩, ⟨0x33010106c02b40ce03b,41,0x4004003ec0638101014201880340044013001f0039006e013c052c05e8148000001d8035017e027a034c0898114030001140c08145026a027c0b4806600b6060809b0137027001d40998074⟩, ⟨0x19806c02b40ce03b,39,0x3f407c8039006a010c01d809c0136017407080e0027e060c004005b030404b008b81130300018c0320059026601d009b013702700514000009f00cc01d406b806702d201a80bf013d⟩]
def os : List (Nat × Nat) := [(340,0x128054019c07602d), (341,0x1bd612c07001f20c105c02dc15a03b), (342,0xdc96c282900f906c82640ce005), (343,0x6f584ba22909702dc11c08c04401c40ce03b), (344,0x16e0a8038819c07602d), (345,0x38012903380ec032005), (346,0x26c097043819c076037), (347,0x4a41a008c043819c076019), (348,0xa8038819c07602d), (349,0x54019c07602d), (350,0x12906c02a00ce03b), (351,0xdeb06601b00b505402580ce03b), (352,0x4a015006701a80a4032005), (353,0x3300d805402580ce03b), (354,0x19806c02a00ce03b), (355,0x6f5c1b20b705a82a00ce03b), (356,0x3300b7054019c076034), (357,0x19805b82a00ce03b), (358,0xcc02a00ce03b), (359,0x6c82a00ce03b), (360,0xfc03e41e20e506c02e016a03b), (361,0x2a00ce03b), (362,0xdeb83a01ca0d805b819c076034), (363,0x1bd711808a41e20b5052019c076026), (364,0x37ae23007883941b00b504b019c076026), (365,0xdeb83c41ca0d805a819c076034), (366,0x36141980a402e016a0a004c822010e071034019c092019), (367,0xdeb86601b00b5038819c09203b), (368,0x6f5c1f00f006c02d40ce03b), (369,0xdeb88c04520f807882d40ce03b), (370,0x37ae0f806c02d40ce03b), (371,0x33013606c019c076018), (372,0x6f5c4521ca07883940ce03b), (373,0x1bd707c03600ce03b), (374,0xd403e41ca0b805b82b4152087), (375,0x66425c0f905b82b40ce03b), (376,0x1bd711803f81f80f107403600ce03b), (377,0x6f5c3320e807203600ce03b), (378,0x37ae19907203600ce03b), (379,0x1bd70cc83600ce03b), (380,0x6a026c12e07c839416a0ad052019c076019), (381,0x35013609703a016a0ad052019c076019), (382,0xdeb83600ce03b), (383,0x12e06c02d815c0ad053819c076038), (384,0x35019806c02b40ce03b), (385,0x33012f06c02b40ce03b), (386,0x3300d805a82b40ce03b), (387,0x33010106c02b40ce03b), (388,0x19806c02b40ce03b)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 340 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x3bf1de4ed47633ae1d64e9e7493a41c80e18706377986cbbc5b22d596a4b4a5732b39484a32515289134c96449c246122090e48322710b47f83a81cb8e2456427412588984301530a884b424e11508603bc1d20df06e83601a80b805b82c8144096042020c048021 else (if page<2 then 0x66cb35d97ec3660d306182cc105dbae8573cb9d5cdae5d72cb905c7ae3970ab7a5bcade16eeb715b62dad6a6b4a5a4aa65528a8d53f29f54f4a6e51f27d13b29b84d9a6c932c9924c7a5fd2c894947123811be8d546a22fd14289644921c90627f83fa9fc8fe07e5 else 0x9a44ce25f92d1965cb2a5932c7962cafe57d2b39554a1a50b284941ca024f927693ac95649d24d925c8fe477234918c87641f1fc8f6c6e62f91778ba4572275139891c40e1ff0fe85ec29613907882dc15609d02480bbea1daaebf713b84db7cd5768533ed9e4ce1)) else (if page<4 then 0xbeadf52fa57d1be6df32f977c4be1df06f817bebdedee2f617aebd6deaef5577fbbaddc2e8973bb6e5b02d7169eb38589ec4d624b11d7debab5cbae0d6d6b4d59cac9563eb1756fab25586a53520a8853ea9cb4e3a7153769a74aea3b51968c943f9f4cf9e77d3bb else (if page<5 then 0xcf467973c99bccd1e64f31f96ccb565a32cf966cb265532a5951ca8653b299945ca1e507275931c79e3c71cf8e3c6fe34719f8cdc66632f1958b7c5962a314989ec4c625f12d895c4a622310f886c42e21310785ec25e07b009803c016002fff7f1bf85fbafdb7d8 else 0xd3c69df4eba73d31e9834bba5cd2ce93348fa38d16e8a3447a0cd03e7cb3db9ec))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 57, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6522 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 313) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6522 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6522) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg313 : ∀ k : Fin 3, 6522 ≤ seedRef (313+k.val) ∧ seedRef (313+k.val) < 6565 ∧ seedMask (313+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (313+k.val)-6522) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 313 ≤ i) (hi : i < 316) : 6522 ≤ seedRef (i) ∧ seedRef (i) < 6565 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-6522) := by
  have h := origin1Pg313 ⟨i-313,by omega⟩
  rw [show 313+(i-313)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 6522 ≤ i) (hi : i < 6565) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh1) (i-6522) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 6522+(i-6522)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt1 (i-6522) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg316 : ∀ k : Fin 1, 6565 ≤ seedRef (316+k.val) ∧ seedRef (316+k.val) < 6609 ∧ seedMask (316+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (316+k.val)-6565) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 316 ≤ i) (hi : i < 317) : 6565 ≤ seedRef (i) ∧ seedRef (i) < 6609 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-6565) := by
  have h := origin2Pg316 ⟨i-316,by omega⟩
  rw [show 316+(i-316)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6565 ≤ i) (hi : i < 6609) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (i-6565) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 6565+(i-6565)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt2 (i-6565) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg317 : ∀ k : Fin 8, 6609 ≤ seedRef (317+k.val) ∧ seedRef (317+k.val) < 6669 ∧ seedMask (317+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (317+k.val)-6609) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 317 ≤ i) (hi : i < 325) : 6609 ≤ seedRef (i) ∧ seedRef (i) < 6669 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-6609) := by
  have h := origin3Pg317 ⟨i-317,by omega⟩
  rw [show 317+(i-317)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6609 ≤ i) (hi : i < 6669) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (i-6609) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 6609+(i-6609)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt3 (i-6609) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg325 : ∀ k : Fin 4, 6669 ≤ seedRef (325+k.val) ∧ seedRef (325+k.val) < 6722 ∧ seedMask (325+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (325+k.val)-6669) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 325 ≤ i) (hi : i < 329) : 6669 ≤ seedRef (i) ∧ seedRef (i) < 6722 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (i)-6669) := by
  have h := origin4Pg325 ⟨i-325,by omega⟩
  rw [show 325+(i-325)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6669 ≤ i) (hi : i < 6722) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh4) (i-6669) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 6669+(i-6669)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt4 (i-6669) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg329 : ∀ k : Fin 11, 6722 ≤ seedRef (329+k.val) ∧ seedRef (329+k.val) < 6777 ∧ seedMask (329+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (329+k.val)-6722) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 329 ≤ i) (hi : i < 340) : 6722 ≤ seedRef (i) ∧ seedRef (i) < 6777 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (i)-6722) := by
  have h := origin5Pg329 ⟨i-329,by omega⟩
  rw [show 329+(i-329)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6722 ≤ i) (hi : i < 6777) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5) (i-6722) := by
  simpa only [show 6722+(i-6722)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt5 (i-6722) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6777, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State5) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs317 : i < 317
  · by_cases hs313 : i < 313
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs316 : i < 316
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
  · by_cases hs325 : i < 325
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs329 : i < 329
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 49 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh6) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 49, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<49) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<49) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State6]
  by_cases h : i<6777
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6777 < 49 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6777) hj
    change Sat f (wantedMask (i-6777))
    rw [q]
    exact outGood f good _ hj
