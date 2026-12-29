import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x6f5c08802400a0030010006, 0xd4d04b015806c01e00a4018006, 0xb401a006, 0x13401a006, 0x2a807402a006, 0x2a80d402a006, 0x2a003480a404a006, 0x1bd704001e40ce05801c00b4052006, 0xdeb81e40d006502680d405a006, 0x26812408a006, 0x29006802c0134092006, 0x6c282900d606601a0092006, 0x10e007, 0x6f5c0a00300100038018008, 0xdebe84811e0870280080018008, 0x6f5f3cc0e004001840b005002680c0018008, 0x6f5f3cc0c005682000a004101c00b4040008, 0x52009, 0x1a9a09602b00e40700330190098030013809001e00c, 0x37afa9a06803001700b505682a413208701f80d003800c, 0x9603040d804101a80b404800c, 0x11a00d, 0x13c03e00f, 0x12a015, 0x1b0a11682e01400880438164092018, 0x6c283300b80438164092018, 0x22805e82e0140099047822010e018, 0x3a01b00d006482e01600a004c823010e018, 0x1aa0c605c029814009904b023810e018, 0xcf3035c1920b8053023810e018, 0x4440e806c03401920b8050026410e018, 0x22d07403601a00c905c026410e018, 0xcf306601700a004b0250110018, 0x6a68130018, 0x6798142018, 0x492018, 0x679813801c, 0x12e09202580e003600b404801d, 0x4900e0060010407a01d, 0xcf3028813c01e, 0xd4d050018008001c00bc04001f, 0x1bd703281600a004901c00c0052020, 0x347c2480a003801800b40400104052020, 0x25c12405001c00c0040010405a020, 0x50010004101f00f0070020, 0x6a682800c004000f0070020, 0x50018008002080f8070020, 0x6a680c2021, 0x4a00d003801800a404c024, 0x29012803381840b004901c00c0052024, 0x1a9a04c821c05a025, 0x14a025, 0xd4d68484b21b40798304170025, 0x3380bc052027, 0x35340c105f819c052027, 0x14e027, 0x6798170028, 0xc405a029, 0x1a4062029, 0x6f5f5340c0040010406a029, 0x37afb67d85ebd353425c0e403c41ac0d0067833415208003c81c80e00680328184070029, 0x2900790308124088029, 0x348194092029, 0x34819c092029, 0x3c81a4092029, 0x6c2c2020fe06081e40d2029, 0x36160fe07e01e40d2029, 0x7482a414a029, 0x7482a414e029, 0x3320d005e02b41520a4050023010e02c, 0x8841d80ae056829011802c, 0x6a6815802c, 0x6a684620e6072030416a02c, 0x4ba02c, 0x1fa0f107403401820b805682800e002d, 0x56829411a02d, 0x97015a02d, 0x68481a00be05802b014c0a0047023011002e, 0x66417c0af056029811c02e, 0x8b017c0af056029811c02e, 0x6a6815c02e, 0x97015e02f, 0x82031, 0x6848158031, 0xda03d01780b805a82c8128034, 0x6a68168034, 0x4ca034, 0x3c81d40ca035, 0x36160e607202000f2058028012408a038, 0x5e010007903a01a00b0038, 0x1a12066823408203d, 0x17a03d, 0x8a02000c105f02e010e040, 0x2000e806082d415a0a90530280110040, 0x2480e004001c00c105c0274132040, 0x7001820be05e02e0140040, 0x6a6838010005e02e0140040, 0x6a68180040, 0x26412e09201c0040, 0xd8583cc1c00d602c01540a0041, 0x3e01cc0e404081e00c2041, 0x4081e40c2041, 0x7982040c2041, 0x80830417e041, 0x974182041, 0x994182041, 0x290068030812408c044, 0x18a045, 0x18e047, 0x6bd01b20cc04c8150098048, 0x6a68190048, 0x29006802c015409a049, 0x1840a2049, 0x3081640aa049, 0x3c81840b2049, 0x192049, 0x1ac8067033009c04c, 0x10007883a01a00cd06402e015a0a9050021c0e004c, 0x1ac608003c41d00d006402e015a0a9050021c0e004c, 0x3981c407603901a00cd065032011804c, 0x23007603901a00ce066832011804c, 0x6b1819804c, 0x1840a204d, 0x96419a04d, 0x97019a04d, 0x6b1819c04e, 0x6c2819c04e, 0x1840a204f, 0xcf305801c0080030815c0aa050, 0x37279e607f03f01c008003081600ae050, 0x1b0acf305801b20c904c82000c2050, 0x1ac806703300c2051, 0x1af406b03500ac054, 0xd7a6b1c1a8054, 0x6c281a8054, 0x2a012e05e01c008003c81940b0055, 0x3c81840b2055, 0x6c281ac056, 0x3c81840b2057, 0x1b2059, 0x3534060, 0x36160e607202040f2061, 0xdeb87241c00d0051028011c061, 0x6f5c4620e0068028011c061, 0x1f00e607201e00cc064, 0x1b0b07303900cc064, 0x1d2069, 0x1da06d, 0x9742000f107403401600a50500238110070, 0x4ba22308003c41d00d00500238110070, 0x7c02000f1077033415a070, 0x7c01e20ee07603a01a0070, 0x7c02000f107703a01a0070, 0x3e010007883ac1a0070, 0x7c02000f107703b01a0070, 0xa801e2071, 0x1e6073, 0x1b0b07c03981c8078, 0x202081, 0x152086, 0xf8834019a0c10470230110087, 0x88818c0bf053027c110087, 0x87418c0b7054826411c087, 0x88c1e20cd056826411c087, 0x25c11e087, 0x27c11e087, 0x2bc11e087, 0x31c11e087, 0x33c11e087, 0x3dc0fe077839811e087, 0x19e6118834015a0a9050026412e087, 0x6b826412e087, 0x31c12e087, 0x37ae0f005c02a4132087, 0x3cc1d00d70680324132087, 0x8a419e0cd05682a4140087, 0x31c14e087, 0x12c02e0152087, 0x7201e20d80678324152087, 0x67832418e087, 0x8701a00b00500238118088, 0x8801a00b00500238118088, 0x67984520d00608238118088, 0x8b41a00cd060827411c088, 0x8a41e20cd056828011c088, 0xd403a01700b00548298148088, 0x7201d00d00648318188088, 0x11103a01c80d0066032418c088, 0x11803a01c80d0066032418c088, 0x152089, 0x11e08d, 0x27412a08d, 0x22306602b013808d, 0x22d06602b013808d, 0x33413a08d, 0x3a80f306c035413a08d, 0x33415a08d, 0x88c1bc0be050027c12c08e, 0x15009903e81b407e03e01a80bc05c02d4164094, 0x13206d01e80bc05c02d4164094, 0x3a80f306c035419a094, 0x5a8274132095, 0x6a8274132095, 0x6a82d4132095, 0x36c0f305c02dc14c096, 0x7581ec0d806b834818c096, 0x7201d00d50668324152099, 0x6c8354192099, 0x679813c09c, 0x3780fc05e82d015809c, 0x13e09d, 0x6082f415a09d, 0x6082f416a09d, 0x37c0fe05f82d815c09e, 0x6082fc15e09f, 0x2a011603c81e20e807303901a00a2, 0x4600f207503981c80a2, 0x1520a3, 0x7201d00cd06483181880a9, 0x7201d00d806803241880a9, 0x3900f106c032418c0a9, 0x7883a41920a9, 0x19e612e03c41a20a9, 0x6a81580ab, 0x3d80fc07683901980ac, 0x4ba0ac, 0x7883b419a0ad, 0x3dc0fe077839819c0ae, 0x7883bc19e0af, 0x1e20b1, 0x1e60b3, 0x4ca0b4, 0x8002020fe07e03e01c00c0, 0x26412e09201c00c0, 0x8083f41e20c1, 0x8083fc1e20c1, 0x6a83341920c5, 0x77833c1960c7, 0x3c41a20c9, 0x3c41a20cd, 0x7e83c41da0cd, 0x3bc0fe070037c1ac0ce, 0x5401f007883ac1d00d0, 0x1e60d3, 0x6bd41cc0e4, 0x1da0eb, 0x1ea0f3, 0x1ee0f3, 0x1fa0f3, 0x1fe0f3, 0x6d9b6160f3, 0x37ae129, 0x37ae12d, 0x37ae141, 0x37ae149, 0x37ae161, 0x37ae179, 0x450199, 0x45a199, 0x4441a9, 0x4521a9, 0x4581a9, 0x4461ab, 0x4581ab, 0x4461af, 0x4581af, 0x4501b5, 0x4581b5, 0x4621b5, 0x43a1b7, 0x4581bd, 0x43a1bf, 0x4501bf, 0x4501c1, 0x4581c1, 0x4621c1, 0x4601c5, 0x4381c9, 0x4521c9, 0x45a1c9, 0x4601c9, 0x4601cd, 0x4601d5, 0x4601d7, 0x4601dd, 0x4601df, 0x4601ed, 0x4461ef, 0x4601ef, 0x4461f1, 0x4601f1, 0x4601f5, 0x460201, 0x542259, 0x34259e7, 0x347da13, 0x3535a3f, 0x3615ac7, 0x35e9ac9, 0x3725b0b, 0x35340e1, 0xdebebd35340f107403601920b8056821c10006c028009003000c, 0x684835c0aa04700fc04e00f, 0xdebea681f80d9064826410007802800c0018008, 0xdebeb183b81cc07e03c41c00d4056815409802400e8030010006, 0x6a681f80f107403401700ad0548298080034, 0x1a9a07302e0072018, 0x37afa9a08003c41d80e8068028011c070, 0xbc02000f206803281840aa038, 0xd8506602900b8050026412c0870340184092018, 0x1a9a07302e0150018, 0x37afa9a07c8398170018, 0x6f5f53410007303901920c005c02b40d2018, 0x6f5f53425d12404001e20e806803041700a004c822010e070, 0xdebea682000f207403981c80c905c02b4058018, 0x37afa9a08003c41d80e806802e015a08804381c0058018]
def ts : List Step := [⟨0x1bd7d7a6a681fc0fc07883241700ad04382000d8069028009003000c,14,0x21012f010404b40460011004203fc049003a007004980938128⟩, ⟨0x97049010007403801820ad0548298140040,4,0x1ce017403100bd⟩, ⟨0x1bd7d7a6a682000f306383041700ad05481a4090018,44,0xc60208045806d0036000c00a813c00cc04f404180b30160023009600ff01ca04a80030038001803e407c00ae0126038809d804c0272008809301270250008c077006e0124026c09280b1017a02b404f8021⟩, ⟨0x37afa9a08003981c80b805681a4090018,34,0x4c00a9011e048408f80bc017604f8071013b01f204e80260139027002300960023004404980938128017a026c09280b101e80248077006e015a027c09b0021⟩, ⟨0x1f00e607202040c2041,2,0x328064⟩, ⟨0xd4d09202800f807303901800ac,8,0x28000ac030802f011804b00708047⟩, ⟨0x1bd7d4d04001e40f107403981c80d0051028011c070,6,0x6c00f5011e04cc046012c⟩, ⟨0x37afa9a08003c81cc0e405c01a4090018,34,0x6b002e02e801000a701480508081011701ae004401100bd01b2026c0490006007004980938128024a02c4077006e015a00840010047027e003004f8136⟩, ⟨0x1bd7d4d09202000fc07a03c41d00e406803041700b2056028013208e04401c0048006,28,0x192031c02a801400d20180089010b016e009002d80e0004a000408f0093011e04cc046012c00700498093812801f803840010047⟩, ⟨0x1bd7d4d04001cc0e405c01a4090018,40,0x84027403f007f001c02a00a200f801cc03d807c814302820008023813f01dc01b8017808c0022008c01100bd01fa026c0568021026e02480030038024c049c094000c024a02c404f8136⟩, ⟨0xdebea682000e607202e00d2018,10,0x1f8090007c01000a28038024c049c0940137⟩, ⟨0x37afa9a08003981c80c905c02b405a018,34,0x98026007600a8017002d0280018409c8002009800bc046012c0070008c0110126024e04a009900bd001803f404d8125016204dc06e80ee015a027c09b0021⟩, ⟨0x1bd7d4d09704900f80730390180029,7,0xec02b014001d20184046012c⟩, ⟨0x37afaf4d4d03cc1e20e806602e015a08704001b00a0048020809003000c,19,0x1b4031800f0104022c096808c0258004401c0126024e04a007f80ae004203b80370052⟩, ⟨0x1bd7d7a6a681e60f107403301700ad04382000d80500240104048018,21,0x630104022c036801b000600540a4808c0258008809301270250003007f80e5015c0084077006e⟩, ⟨0x6f5f5340e8072034019e0cc0648280110087,6,0x5e008f016602a0046012c⟩, ⟨0x1bd7d4d03cc1cc0e406602e015a06c0240104048018,20,0x294050009b8083029603b806e80ad004201b805e809f026c008809301270250023009500f4⟩, ⟨0x6a6849010007403981c80d006603241820ad054828008002c,10,0x5e00480160039c09e80620258027c05e8049⟩, ⟨0x1bd7d4d04001cc0e405c02b4090018,36,0x16002e405e01040218042801a0033029805340a400e2012604ec09d0049028e00e00118022024c049c09400bd01ca026c09280b1026e0374077006e015a027c09b0021⟩, ⟨0x1bd7d4d04001e40e607202e0090018,34,0x1700d6008005d00a70148040808b814201ae004401c0022024c049c09400bd01b2026c09280b101ba03b803700ad006400840010047029c003004f8136⟩, ⟨0xdebea682000e607202e0090018,60,0x10e02340428091013a01f403f0035019e022c03f80500036003805300a8017c051007c00e601ec053c018000200640504029804701c2053807700dd00dc00bc046012c002200e00118022024c049c0940132017a003007d80fd0200039404d80ad00420494058809f026c04dc07a0146⟩, ⟨0x4ba10007883a01a00b8054829814008e,10,0x8180b9012a025005e80e501360494058809f⟩, ⟨0x6f5f5340f807303901800ad02800e005a008,8,0x28000400308126024e04a0017808c⟩, ⟨0x36160f80730390102061,2,0x46809d⟩, ⟨0x361414806602e014c0a004c823810e0680308150092018,10,0x36006a00380024055807900160218094800c⟩, ⟨0x1b0b0a403e01cc0e40308124070029,6,0x1e805800e4054c04e8070⟩, ⟨0x1b0a0a403301700a6050026411c0870340184092018,5,0x6f00e201e40aa0129⟩, ⟨0x1bd7d4d04001d00e607202e005a018,46,0xa200e601ec03c00a08142026601d4077807b02ac00dc0070030000400c801c802f0022008c01100bd01b2003007d80fd013602b401081250162027c09b014600e601c00aa8150026e03f80990038024c049c094008c⟩, ⟨0xdebea682000e80730390170018,48,0x19a03cc07b811b00d8050804780ab011601a8007000b00140024001807c00ec0378023804902ae00bc096001100440364006009b015a008409280b1013e04d80a3007300e004a40aa8150026e03f80990038024c049c094008c⟩, ⟨0x1bd7d4d04001cc0e405c02b405a018,54,0x6800a100bc03b402e011100ee01e003400960170028c06200e202a4013001180bd01360494039807b0162045008c8122011e03bc0ab004402b0055409b8132028c03f80568021001c00080060011007001c00a8002f013e04d8046012c004404980938128⟩, ⟨0x37afa9a05601c80e00580260124070030014809c04800c,11,0x48018802901f603f007f000d005e0044038008c⟩, ⟨0x353414007c03981c80cd046810407c038,7,0xb002d0140024e04a0017808c⟩, ⟨0xdebea682000e607202e005a018,69,0x6002b6034409700ca0196037c05b00c80224043808481070202021800c001900e2022c0ad014102b203e004e00d80132048808d008f01de01ec0ab000e001a00c00010032007200bc09600110046008805e80d9001803ec07e809b015a008409280b1013e0518038015502a004dc07f0132011801100ac0038024c049c0940136⟩, ⟨0x6f5f615a9a12c84001e20e406803041700a605202381100870340124058018,24,0x1c8011803c00b50134028006200e200f6023c0ab008c025800840110126024e04a007f00e5013604940398047⟩, ⟨0x6f5f5341000730390170018,35,0x34c02280d0026a029405200be02ba052006f004700920570022004302b005540a80146011800e00118022024c049c0940132017a02c407f00ad013e04d80108137⟩, ⟨0x37afa9a08083f81f80d9064830413206902800c005200c,10,0x20812f0104049809381280118004407f809e⟩, ⟨0x7201e20d806482e015a0a9050026405a018,12,0x17202c0082804b01b8007c00d809f017a039406e80ee⟩, ⟨0x1b0b08083f81f00e607203040d2029,2,0x4e8041⟩, ⟨0x6f5f5340e607203241700ad04701a405a018,65,0x5f01aa028807200d301a402d004b81110220009006200e2015e02cc098007900fc0218094816100fe01e80af80cf02c001a007400f801f2036007901240244047008c808e011e02300960011004402f406c80e501360494058813702bc037407700ad007200e00930127025000c801080020018027c09b004c⟩, ⟨0x37afa9a07303901920b805681a405a018,31,0x584075807e005001fc0280027001c029805280a802c400bc04600110070049809381280264036407e80ad004204dc04f015e0004003004f8136⟩, ⟨0xdebea684900d006002e015a0a904c820007000c,16,0x26009801d802a005c00b4030802f011804b001c0126024e04a004f80fd⟩, ⟨0xdebea681f80e6072036419209904001a00a003801a80b4052006,16,0xae024402c8007025e020809301270250023000880ff020000e4001008b⟩, ⟨0x1bd7d8583e01cc0e404001a00b003801a80b4052006,6,0x2b809100b2001c04e8100⟩, ⟨0x37afa9a0e403981c80c905c02b405a018,50,0x3580da000002cc002807900fc0218094816600fe01e80b280cf011605800460011026e04c4034004c00940590001000c013c057801180dd01dc008804d8125016200dc0180163026403ec01c8032007004980938128015a027c0108136⟩, ⟨0x1bd7d4d03981c80c905c02b405a018,50,0x6a805f0198029805280d7003402a8089810d021e023808b8116023004540b3806801d6059001b803002c60130046012c0046008809900bd01b2049405880fb013c057806e80ee015a00e401c0126024e04a001900210004003004f8136⟩, ⟨0x1bd7d856a683a81c808083cc1920c105c02b015206902800c003000c,28,0x1d80300061808601b6007800d808002be0230096003800440498093812801fe039404f00eb01d4022405700ee01ba02b404f8021⟩, ⟨0x37afa9a07303901920b804701a405a018,61,0x10b016e031806a002400aa01580020005002e000003580da010c02cc067007e00f201fc03d016901cc0360079012302440468047008f011804b00088022017a036409280b101ba03b801c803200040030075012902c203ac056809f026c00840a0816801fa008c0af0137007004980938128⟩, ⟨0x1bd7d4d03981c80c905c01a405a018,26,0x3f807e001c02a00b50161005e02300088038024c049c0940002001803ac0a08168026e03f4011815e015a027c09b0021⟩, ⟨0x1bd7d4d03981c80d8066832417008e02080b403000f,28,0x1be04b8084010602b6007800d802201fa039409b80dd01dc02b40b4003002d604c807d80390064027c09b0021007004980938128⟩, ⟨0x1bd7d85ea681cc0e4066832417008e028010405a018,51,0x2100318081011605b007a009e01d603a80a08168026e03f4011815e003a00dc018016b026403ec01900d801e4048809280b1011e04ac006802f002200e401c00020018033804700d9025802300770022024c049c09400dd015a027c0108136⟩, ⟨0xdebec2f5340e607203341920b8047014005a018,40,0x1080220045016600ac01880b680ce0046003007a009e02bc03740708168011c0364096008c01dc02b4011001d006e00c00b5813201f600e4019009f026c008401c0126024e04a004e8137⟩, ⟨0x1a12068033017c0b805802bc1580a604b0238110018,10,0x5f80c10040013c026804e0044049802880e1⟩, ⟨0x6f5f617a9a07303901920b8047014005a018,65,0x74002c002002b00270122018806b003600ce05bc07180ac012e02f00a580e002dc00340178011017a0364072809b024a02c409500f401ba000800600e101d603a80a0816801fa008c0af0037006005ac09900fb007200c801c011e0240048804780ee015a027c09b0021011804b00110126024e04a004e8137⟩, ⟨0x35341de0e403f81e20d806b03341920be05c02a411c018,19,0x31406800f10158030805900dc003c006c0960021004404980938128013e039406e80ee⟩, ⟨0x37afb67d85ebd353425c0e403c41ac0d4068033415208003c81c80e00680328138070029,6,0x3e8085007804d00460100⟩, ⟨0x6f5f617a9a073039019a0c905c023805a018,54,0xb8808b006c001c0488172019c003004d80f4013c0384075814102d003f4011815e011c007401b803002d604c807d8039006400e008e809c013a04dc07d00d801e4048806e81250162023c07700ad013e00840960022024c049c09400d9026c01fc0b8008c⟩, ⟨0x37afb0bd4d03981c80c905c023805a018,18,0x41814b02e605c00460022024c049c09400bd025403d006e80ee015a027c09b0021⟩, ⟨0x37afb0ad4d07503900f306482e01580a9040015c0a0018,21,0xc001860338043001e00360200041008c025800880930127025003fc07280dd01dc02b404f8021⟩, ⟨0x1bd7d4d03981c80c905c023805a018,66,0x2a010b01a802dc01200550008001400b800000d6036804300b3019c01f803c807f00f405d4044812902e8039807b00d801e4048808d001d011c023c046012c0022008805e80d9024a02c404f015e01ba03b80568002001805040b4013701fa008c01b803002d604c807d80390064027c09b0021007004980938128⟩]
def os : List (Nat × Nat) := [(316,0x1bd7d7a6a681fc0fc07883241700ad04382000d8069028009003000c), (317,0x97049010007403801820ad0548298140040), (318,0x1bd7d7a6a682000f306383041700ad05481a4090018), (319,0x37afa9a08003981c80b805681a4090018), (320,0x1f00e607202040c2041), (321,0xd4d09202800f807303901800ac), (322,0x1bd7d4d04001e40f107403981c80d0051028011c070), (323,0x37afa9a08003c81cc0e405c01a4090018), (324,0x1bd7d4d09202000fc07a03c41d00e406803041700b2056028013208e04401c0048006), (325,0x1bd7d4d04001cc0e405c01a4090018), (326,0xdebea682000e607202e00d2018), (327,0x37afa9a08003981c80c905c02b405a018), (328,0x1bd7d4d09704900f80730390180029), (329,0x37afaf4d4d03cc1e20e806602e015a08704001b00a0048020809003000c), (330,0x1bd7d7a6a681e60f107403301700ad04382000d80500240104048018), (331,0x6f5f5340e8072034019e0cc0648280110087), (332,0x1bd7d4d03cc1cc0e406602e015a06c0240104048018), (333,0x6a6849010007403981c80d006603241820ad054828008002c), (334,0x1bd7d4d04001cc0e405c02b4090018), (335,0x1bd7d4d04001e40e607202e0090018), (336,0xdebea682000e607202e0090018), (337,0x4ba10007883a01a00b8054829814008e), (338,0x6f5f5340f807303901800ad02800e005a008), (339,0x36160f80730390102061), (340,0x361414806602e014c0a004c823810e0680308150092018), (341,0x1b0b0a403e01cc0e40308124070029), (342,0x1b0a0a403301700a6050026411c0870340184092018), (343,0x1bd7d4d04001d00e607202e005a018), (344,0xdebea682000e80730390170018), (345,0x1bd7d4d04001cc0e405c02b405a018), (346,0x37afa9a05601c80e00580260124070030014809c04800c), (347,0x353414007c03981c80cd046810407c038), (348,0xdebea682000e607202e005a018), (349,0x6f5f615a9a12c84001e20e406803041700a605202381100870340124058018), (350,0x6f5f5341000730390170018), (351,0x37afa9a08083f81f80d9064830413206902800c005200c), (352,0x7201e20d806482e015a0a9050026405a018), (353,0x1b0b08083f81f00e607203040d2029), (354,0x6f5f5340e607203241700ad04701a405a018), (355,0x37afa9a07303901920b805681a405a018), (356,0xdebea684900d006002e015a0a904c820007000c), (357,0xdebea681f80e6072036419209904001a00a003801a80b4052006), (358,0x1bd7d8583e01cc0e404001a00b003801a80b4052006), (359,0x37afa9a0e403981c80c905c02b405a018), (360,0x1bd7d4d03981c80c905c02b405a018), (361,0x1bd7d856a683a81c808083cc1920c105c02b015206902800c003000c), (362,0x37afa9a07303901920b804701a405a018), (363,0x1bd7d4d03981c80c905c01a405a018), (364,0x1bd7d4d03981c80d8066832417008e02080b403000f), (365,0x1bd7d85ea681cc0e4066832417008e028010405a018), (366,0xdebec2f5340e607203341920b8047014005a018), (367,0x1a12068033017c0b805802bc1580a604b0238110018), (368,0x6f5f617a9a07303901920b8047014005a018), (369,0x35341de0e403f81e20d806b03341920be05c02a411c018), (370,0x37afb67d85ebd353425c0e403c41ac0d4068033415208003c81c80e00680328138070029), (371,0x6f5f617a9a073039019a0c905c023805a018), (372,0x37afb0bd4d03981c80c905c023805a018), (373,0x37afb0ad4d07503900f306482e01580a9040015c0a0018), (374,0x1bd7d4d03981c80c905c023805a018)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 316 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x3a29d0ce5e7073749b50d2c6903311934c806293141874b9c5c22db9594ac655c2a69510a7650628113989ae4d11e58f2077c3a41c48e1c6e636e1b50d8c68634216908583d41b80cf86042e015c0a2050823010c06f036c1980c305b82980e206a028013809200c else 0x652328d944c616303101870c1560a2fb17d6bd25e12e5570cb7e5b62da169cb4b599ac1d602b0057eab15576ab95562aa5550a87540295d498a4b4fea7d53649924a8a4e126e916469231116c89a442a20d0f2853423a10cfc27e03ee9f2cf8079a3cb9df8ef6749) else (if page<3 then 0x8cdc66a2e11638b1457629513f89a44be255129888c40a2010f4870433a1890b685842b61450a184fc276133098849423e0cf04f81fc079fe2fcf7e23e55f28f907c5bd49e3af1b779bb45cd0e5d719b8c9c32df86b234e5a6ed266923485a3ed18675b309982cc0 else (if page<4 then 0xb13d7c6bbd5b3ad455eaaef576abad5d2abd52ea7f53d69d94eba70530a95b494a4051fe8df46ea04500e7fb3ee9f24f6a7893c29decec27593a39d04e7e63130c982cb3e5832b895b4aba54f2a594cc9fe479233909c8464212078fbc7da3811b08d2468e33f19d else 0xc78e3c31dd8edc75e3431958b5c386166f8178ebc65e16f07743b955c92e47720b8fdc7ae31710b80dbf2df36f6b79dbc6dc56dcb69db3ad816b5b5a5aced616a9b51da8ad4369bb4cda5ed1b68cb45da2ad0167eb3a59cacdd66db365982cbf64e))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 44, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5934 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 300) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5934 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5934) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (i-0) := by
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
theorem origin1Pg300 : ∀ k : Fin 1, 5934 ≤ seedRef (300+k.val) ∧ seedRef (300+k.val) < 5983 ∧ seedMask (300+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (300+k.val)-5934) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 300 ≤ i) (hi : i < 301) : 5934 ≤ seedRef (i) ∧ seedRef (i) < 5983 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-5934) := by
  have h := origin1Pg300 ⟨i-300,by omega⟩
  rw [show 300+(i-300)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5934 ≤ i) (hi : i < 5983) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (i-5934) := by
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
theorem origin2Pg301 : ∀ k : Fin 4, 5983 ≤ seedRef (301+k.val) ∧ seedRef (301+k.val) < 6036 ∧ seedMask (301+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (301+k.val)-5983) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 301 ≤ i) (hi : i < 305) : 5983 ≤ seedRef (i) ∧ seedRef (i) < 6036 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-5983) := by
  have h := origin2Pg301 ⟨i-301,by omega⟩
  rw [show 301+(i-301)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5983 ≤ i) (hi : i < 6036) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (i-5983) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 5983+(i-5983)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt2 (i-5983) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg305 : ∀ k : Fin 1, 6036 ≤ seedRef (305+k.val) ∧ seedRef (305+k.val) < 6088 ∧ seedMask (305+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (305+k.val)-6036) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 305 ≤ i) (hi : i < 306) : 6036 ≤ seedRef (i) ∧ seedRef (i) < 6088 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-6036) := by
  have h := origin3Pg305 ⟨i-305,by omega⟩
  rw [show 305+(i-305)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6036 ≤ i) (hi : i < 6088) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (i-6036) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 6036+(i-6036)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt3 (i-6036) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg306 : ∀ k : Fin 1, 6198 ≤ seedRef (306+k.val) ∧ seedRef (306+k.val) < 6255 ∧ seedMask (306+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (306+k.val)-6198) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 306 ≤ i) (hi : i < 307) : 6198 ≤ seedRef (i) ∧ seedRef (i) < 6255 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (i)-6198) := by
  have h := origin6Pg306 ⟨i-306,by omega⟩
  rw [show 306+(i-306)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6198 ≤ i) (hi : i < 6255) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (i-6198) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 6198+(i-6198)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt6 (i-6198) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg307 : ∀ k : Fin 2, 6255 ≤ seedRef (307+k.val) ∧ seedRef (307+k.val) < 6326 ∧ seedMask (307+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (307+k.val)-6255) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 307 ≤ i) (hi : i < 309) : 6255 ≤ seedRef (i) ∧ seedRef (i) < 6326 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (i)-6255) := by
  have h := origin7Pg307 ⟨i-307,by omega⟩
  rw [show 307+(i-307)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6255 ≤ i) (hi : i < 6326) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (i-6255) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 6255+(i-6255)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt7 (i-6255) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg309 : ∀ k : Fin 7, 6326 ≤ seedRef (309+k.val) ∧ seedRef (309+k.val) < 6386 ∧ seedMask (309+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (309+k.val)-6326) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 309 ≤ i) (hi : i < 316) : 6326 ≤ seedRef (i) ∧ seedRef (i) < 6386 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (i)-6326) := by
  have h := origin8Pg309 ⟨i-309,by omega⟩
  rw [show 309+(i-309)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6326 ≤ i) (hi : i < 6386) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (i-6326) := by
  simpa only [show 6326+(i-6326)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt8 (i-6326) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6386, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State8) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs305 : i < 305
  · by_cases hs300 : i < 300
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs301 : i < 301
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
  · by_cases hs307 : i < 307
    · by_cases hs306 : i < 306
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs309 : i < 309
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
theorem osLen : os.length = 59 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 59, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<59) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<59) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State9]
  by_cases h : i<6386
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6386 < 59 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6386) hj
    change Sat f (wantedMask (i-6386))
    rw [q]
    exact outGood f good _ hj
