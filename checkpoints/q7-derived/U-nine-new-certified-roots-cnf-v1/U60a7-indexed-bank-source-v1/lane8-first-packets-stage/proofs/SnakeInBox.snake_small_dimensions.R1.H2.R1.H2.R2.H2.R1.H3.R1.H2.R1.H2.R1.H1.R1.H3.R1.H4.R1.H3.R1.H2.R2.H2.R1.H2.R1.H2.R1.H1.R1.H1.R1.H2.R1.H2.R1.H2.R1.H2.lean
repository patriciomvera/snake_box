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
def ws : List Nat := [0x6f5c08802400a0030010006, 0xb401a006, 0x13401a006, 0x19805c0280132096044007402a006, 0x2a80d402a006, 0x1bd704001e40ce05801c00b4052006, 0x26812408a006, 0x6c282900d606601a0092006, 0x10e007, 0x6f5c0a00300100038018008, 0xdeb813c09a030010007c018008, 0xdebe84811e0870280080018008, 0x6f5f3cc0e004001840b005002680c0018008, 0x6f5f3cc0c005682000a004101c00b4040008, 0x52009, 0x37ae04f02480bc04000c, 0x353412c05601ac04800c, 0x53019806b028013408800c, 0xa603300fa065030813408800c, 0xa200d, 0x11a00d, 0xbc03e00f, 0x13c03e00f, 0x13c05e00f, 0x1b0a07f83c41de00f, 0x12a015, 0xd4d097046012c08003f01e20e807003401820b5054826410e07002000b4048018, 0x1b0a11682e01400880438164092018, 0x6c283300b80438164092018, 0x10007883a01ca0d005c02c01520a6052028013209604702200e0018, 0x3a01b00d006482e01600a004c823010e018, 0x7241d00d806803241700b0050026410e018, 0x22d07403601a00c905c026410e018, 0xcf306601700a004b0250110018, 0xcc03541700a004c8258110018, 0x6a68130018, 0x3a01ca0d806803241700b00548280132018, 0x6798142018, 0x492018, 0x6a6803c01c, 0x679813801c, 0x12e09202580e003600b404801d, 0x30817409a01d, 0xdc9033809c01d, 0xcf3028813c01e, 0x35e80d606701840be01f, 0x1bd703281600a004901c00c0052020, 0x2000f206703081780ae04d02300e0052020, 0x347c2480a003801800b40400104052020, 0x25c12405001c00c0040010405a020, 0x50018008002080f8070020, 0xb00380100079030815c09e020, 0xb0038010006102e01600a0020, 0xb0038010006102f01600a0020, 0xb0038010006102f01700a0020, 0x6a680c2021, 0x4a00d003801800a404c024, 0x29012803381840b004901c00c0052024, 0x33cc25c12408c025810007e83e01e20e807003641a009904381c005a024, 0x1a9a04c821c05a025, 0xd4d68484b21b40798304170025, 0x25c0ae03580f805e026, 0x1b80bc052027, 0x3380bc052027, 0x3380dc052027, 0x14e027, 0x6798170028, 0xc405a029, 0x6f5f5340c0040010406a029, 0xbc02000f206802c015406a029, 0x1bd7db3ea684b823007c03cc1e20e607203801ac0d006582c01520a00380184070029, 0x5200ce0500278124088029, 0x1b920a401c80d40580280124088029, 0x2900790308124088029, 0x7c03981c806a0348198092029, 0x34819c092029, 0x36160f803501a4092029, 0x3c81a4092029, 0x7482a414e029, 0x3b01a00bc05802b41480a0047023011002c, 0x3b01b80bc05a82b41520a004e826411802c, 0x8841d80ae056829011802c, 0x6a6815802c, 0x4ba02c, 0xa603300ca05c028013408802d, 0xd0908b01dc0ac054823810e02e, 0x6a6815c02e, 0x6202f, 0xd4d07002000b805000fc06e02f, 0xa2031, 0x1bd6078833410e031, 0x6848158031, 0x3c41a2031, 0xda030416a0b205682a4128034, 0x6a68168034, 0x4ca034, 0x6a6816c036, 0x3c81dc0ae037, 0x5e0100079032816008a038, 0x4b221407801e40e206a03401840b0038, 0x5e010007903b01940b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x353425911485001d00c005c02d4100038, 0x35340a9053821c08203f, 0x17e03f, 0x2000e807283041700af05682a410e040, 0x2480e004001c00c105c0274132040, 0x1a9acf306a42000e505c02b4140040, 0x6a6838010005e02e0140040, 0x7002000c105f02e0140040, 0x35359e611807002000f207502e015a040, 0x6a68180040, 0x26412e09201c0040, 0x1b0b07c0380102041, 0x974182041, 0x18a045, 0x18e047, 0x6a68190048, 0x1840a2049, 0x3081640aa049, 0x3081640ae049, 0x3c81840b2049, 0xd85066017008804381840b2049, 0x11683b01c80d006683201600ad050022010e04c, 0x3b01d00cd06483101600a0047023010e04c, 0x11083b01a00ce066831011804c, 0x3981c407603901a00cd065032011804c, 0x23007603901a00ce066832011804c, 0xe607101d60d0066832011804c, 0xe603b01b80d0066832811804c, 0x11083b01b80d0067033411804c, 0x7301d80dc066832818804c, 0x6b1819804c, 0xd4d05801c0080030816009e04d, 0x96419a04d, 0xe703b81bc0d0067831811c04e, 0x6b1819c04e, 0x6c2819c04e, 0x1840a204f, 0x30817c0ae04f, 0x96419e04f, 0xcf305801c0080030815c0aa050, 0x1b0acf305801b20c904c82000c2050, 0x1c40c2051, 0x1ac806703300c2051, 0xd7a6b1c1a8054, 0x6c281a8054, 0x6c281ac056, 0x3c81840b2057, 0x3f81e40ee057, 0x5801c008003081780b8058, 0x1b2059, 0x1f40ea05d, 0x1ba05d, 0x36159e6047821c0c205f, 0x1fc0ee05f, 0x1be05f, 0x3534060, 0x4081f40f2061, 0x4081fc0f2061, 0x37ac0fe07e02040f2061, 0x1bd607c03c0102061, 0xdeb87241c00d0051028011c061, 0x6f5c4620e0068028011c061, 0xd8503e4192061, 0x11603e01cc0e405101e00cc064, 0x1b0b07303900cc064, 0x1bd607303900cc064, 0x6bd41cc066, 0x1d2069, 0x37ac06b, 0x1da06d, 0xf804001e20e506802b4152070, 0x780380152070, 0xf803fc1e20ec0740340160070, 0x7c02000f107703941a0070, 0x7c01e20ee07603a01a0070, 0x7c02000f107603a01a0070, 0x162071, 0xa801e2071, 0x1d6073, 0x1e6073, 0x1b0b07c03981c8078, 0x1bd607c03981c8078, 0xdc983e01e6078, 0x1b9307f03f01f0078, 0x6d9c1f0078, 0x6f584420e607202880fc07c, 0x1b0b07303900fc07c, 0x1bd607f03f00fc07c, 0xd7a83e01c0081, 0x202081, 0x152086, 0x8a41ae0cf0530258110087, 0x8a41ae0cf053027c110087, 0x87418c0b7054826411c087, 0x88c1e20cd056826411c087, 0x25c11e087, 0x27c11e087, 0x29c11e087, 0x2bc11e087, 0x31c11e087, 0x33c11e087, 0x3dc0fe077839811e087, 0x4f826412e087, 0x6b826412e087, 0x29c12e087, 0x31c12e087, 0x6d81ec0be05b82a4132087, 0x37ae0f005c02a4132087, 0x3cc1d00d70680324132087, 0x6a01d00b805782a4148087, 0x31c14e087, 0xd403a01ca0b805b82b4152087, 0x12c02e0152087, 0x67832418e087, 0x6b832418e087, 0x8701a00b00500238118088, 0xd403a01700b00548298148088, 0x7201d00d00648318188088, 0x11803a01c80d0066032418c088, 0x7201d00d8068032418c088, 0x152089, 0xd603b01780b005682a814808c, 0xd603b01820b505682a815208c, 0x11e08d, 0x2b413a08d, 0x33413a08d, 0x1c80e203a01c80d806a032415a08d, 0x33415a08d, 0x1a208d, 0x8741bc0be050027c12c08e, 0x25907883341940c4056828013208e, 0x3a80f306c035419a094, 0x7501e80dc06c03541a4094, 0x6a82d4132095, 0x19406a02f4168095, 0x3ac0f306c035c18c096, 0x7201d00d50668324152099, 0x6c8354192099, 0x6c835c192099, 0x679813c09c, 0x3b80fc070037419809c, 0x3b810107003741a809c, 0x6082f415a09d, 0x7f830417e09f, 0x4600f207503981c80a2, 0x1520a3, 0x13208841e80bc05c02d816a0a4, 0x7282b41520a5, 0x1a407202d01580a5, 0x3b41ca0a5, 0x6a01d00b805a82b41520a6, 0x7201d00cd06483181880a9, 0x7201d00d806803241880a9, 0x3900e5066832418c0a9, 0x7883a41920a9, 0x7883a41ca0a9, 0x6a815c0ab, 0x4ba0ac, 0x7883b419a0ad, 0x7883b41ca0ad, 0x3dc0fe077839819c0ae, 0x3dc0fe07783981a20ae, 0x7883bc19e0af, 0x7f83c41de0af, 0x1e20b1, 0x1e60b3, 0x4ca0b4, 0x3f41da0bd, 0x4041fa0bd, 0x3fc1de0bf, 0x8002020fe07e03e01c00c0, 0x8083f41e20c1, 0x8083fc1e20c1, 0x6c832418e0c5, 0x7283341920c5, 0x3b41ca0c5, 0x77833c1960c7, 0x3c41a20c9, 0x72819c0cb, 0x3c41a20cd, 0x7883b41ca0cd, 0x3c41a20cf, 0x5401f007883ac1d00d0, 0xcf309701e20d1, 0x1e60d3, 0x3ec0fe07c03dc1cc0d6, 0x3fc1de0df, 0x1b66d8583a81cc0e4, 0x6bd41cc0e4, 0xdeb6c2c1cc0e4, 0x1d60e5, 0x7e83c41da0e5, 0x1e60e5, 0x11803f81f80e5, 0xa803e010007883b81d80e8, 0x8083c41da0e9, 0x8083c41de0e9, 0x23007f03f01e40ea, 0x1ea0f3, 0x1fa0f3, 0x1fe0f3, 0x4041fa0f5, 0x422129, 0x37ae129, 0x37ae12d, 0x37ae12f, 0x37ae141, 0x37ae149, 0x42214d, 0x37ae14d, 0x418161, 0x420161, 0x42a161, 0x37ae161, 0x41a179, 0x420179, 0x37ae179, 0x462195, 0x440199, 0x444199, 0x450199, 0x45a199, 0x462199, 0x4581a5, 0x4401a9, 0x4581a9, 0x4621a9, 0x4621ab, 0x4621ad, 0x4441b5, 0x4581b5, 0x4501b7, 0x4381c1, 0x4401c1, 0x4621c1, 0x4601c5, 0x4401c9, 0x4601c9, 0x4601cb, 0x4601cd, 0x4601cf, 0x4601d5, 0x4601d7, 0x4601dd, 0x4601ef, 0x4401f1, 0x4601f1, 0x4601f7, 0x460201, 0x542259, 0x34259e7, 0x347da13, 0x3535a3f, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0x35340e1, 0x1a9a07302e0072018, 0x37ac0e607201e40d2029, 0x37afa9a08003c41d80e8068028011c070, 0x1bd6d4d03e0102041, 0xbc02000f206803281840aa038, 0xd8506602900b8050026412c0870340184092018, 0x1a9a07302e0150018, 0x37afa9a07c8398170018, 0xd4d09202800f807303901800ac, 0x1bd7d4d09704900f80730390180029, 0x6f5f5340e8072034019e0cc0648280110087, 0x1b0b0a403e01cc0e40308124070029, 0x1b0a0a403301700a6050026411c0870340184092018, 0x37afa9a05601c80e00580260124070030014809c04800c, 0x6f5f5341000730390170018, 0x1b0b08083f81f00e607203040d2029, 0xdebea684900d006002e015a0a904c820007000c, 0x1bd7d4d03981c80c905c01a405a018, 0x37afb67d85ebd353425c0e403c41ac0d4068033415208003c81c80e00680328138070029, 0x1bd7d4d03981c80c905c023805a018]
def ts : List Step := [⟨0xdebea681cc0e406482e005a018,44,0x2d8024805b80a70112022801f80f00116015800f000b0192032c071017b007005e4000803b008600dc04f000e008400940b0816202c605a00040132027e042c0b78123018005d8080811801a403040b70023⟩, ⟨0x6a684b21cc0b003c41d00cd06503241700ad04382000a0018,18,0x1a00980134007804100e6020a021c01b809e02ce008c012816102c4058c0858118⟩, ⟨0x37afa9a0ee07503901c407e03cc1c80d806603241820b805682a403000c,29,0x1901d6000001e00f300e8053407280e301fe008000f0167001c0108012816102c4058c06b80080216040408c00d20182008c096811f⟩, ⟨0x6f5f617a9a073039010007903401600a0038,12,0x17a026404e006600ca00d001a8037013c059c09e013f⟩, ⟨0x37afb0bd4d03981c80c905c02380a0018,50,0xa017e003c02600bf817d027803000290112014605480ab015802b402dc0bb811302e200980bb0046024405a002100b401a603dc08e815d02c0035c07c010102de042c029817c014802780b3802502c205880b1811801a403040b70023⟩, ⟨0x37afb0bd4d03981c80cd06482e011c018,60,0x8000e003000a70078031008a017a0298036800f00e901de031407300df0264048c0600052014602d805b8177022605c40130176008c04880b400420168034c07b811d02ba058006b80f8020205bc085805302f802900b3802502c205880b1811801a403040b7002300b2022c0c0009e⟩, ⟨0x1bd7d85ea681cc0e406482e011c018,18,0x4881720302060004f002502c205880b180df02ca048c080811801a403040b70023⟩, ⟨0x1bd7d856a681e60cd06483041700ad0548238100018,38,0x2e805e0008006400000130078023c03a00930298007803e80ef018a03980828087001c010806b80080278042c08080a301f0059c04f011801a40304011802502c205880b1810c⟩, ⟨0xdebea681cc0e406482e011c018,47,0x5f80478002012202140b9018302c8060807b811d02ba05680ac01520146029004f0167004a037c07c000802c0035c09e016502460300080811800a404480b8805302f805bc013004202c205880b180d2018205b80118176⟩, ⟨0x6f5f5340e60720324170018,55,0x1780228050012405dc05b81050112022804d00910116025c01a802d01ea03c00788098005803c800f00c7019603880c2011302e20148029817c0230040401b809e02ce0108013002502c205880b180f8027804fc08580d2018205b8011816f02ca048c0600176⟩, ⟨0x6f5f5340e807303901a00cd05c02b411c018,62,0x268038014c00f801c802e00c0015c0620056007801ec08b81090298050803f80da0162020003e00c501cc041401b80df0264042c05a007702e601d80c2813602d001080a90156022204b80af812f01ee04740ae816001a4008c052009e02ce00940b0816202c603e00b78176010e035c060816e⟩, ⟨0x3e01cc0e403501a4092029,2,0x25004b⟩, ⟨0x37afa9a07403981c80d006682e011c018,53,0xfb01d8036c0750148028c024c00d8078013005d40208038030e0040000803b00b601480c3008701be00200990133021602d00b98076030a05bc09b01680084056005b00f7023a05740b000d701a4030401180a4013c059c012816102c4058c07c016e⟩, ⟨0x1bd7d4d03a01cc0e406802e011c018,45,0xee019e035404c000702e801200c380b9002201240030002010a062005b00f7023a05740ac80a402ce009407c000802c0035c09c00d2018205b8011807702c805cc03b018502de04d80b4004202c205880b1809e⟩, ⟨0xdebea681d00e60720340170018,40,0x1060504082809a003802140290036006a0008000809b0016032c0710189006e059c007000802780348060816e004603000bb007702c805cc03b018502de04d80b4004202c205880b1809e⟩, ⟨0x6f5f5340e60720344170018,45,0x2a00a8009c053001b00920028023800c000c0004045008500a6047008d011e00b800dc0b3800e004a037c07c000802700348060816e004603000bb007702c805cc03b018502de04d80b4004202c205880b1809e⟩, ⟨0x1b0ad4d09644601600a403c41dc0ec072034019a0c805c02b411c08804382000d0018,23,0x22004e80d0006a05b403d808d0284020006280e6006e059c011802502c205880b1807700ec02780438157⟩, ⟨0x6f5f615a9a07f03f01f00ee075834019a0c805c02b01520a604700e004e018,42,0x7802b0186025002a8143017400a007900790036007003d00e402ea020405a80370084037c05a00d202c001d804380d702a40558052009e02ce00940b0805b02c4058c01d80230002014800400c1⟩, ⟨0xdebea681cc0e406682e011c018,61,0xc201140338007809400aa050c03c801b003805d405b00f7031a00e00890113000200ec0b8005b00a40630052003702ce009801280df01f000200990135027802d00b000c002e601d80c2816f026c05a004f00aa009c01080b0816202c604a8095818a031603480118176010e035c060816e⟩, ⟨0x6f5f5340e60720334170018,30,0xa2816d0100031806580e2031c021c01280d702e601d80c2816f026c05a0021016102c4058c04f00aa025406280c5817601a403040b70023⟩, ⟨0x37afa9a0730390170018,29,0xb000405d0042818f009c02a80c5018b02c805cc03b8076030a00dc04f000e0084008c012816102c4058c0b40008018205b809b016f⟩, ⟨0xdebea681e20e506a03341920a905002380e004c,22,0x42011901e80360072010002b405580aa816a00fa028c052009e02ce030407c010b0204046008a811b⟩, ⟨0x37afa9a12c83c41ca0d406683241520a0,15,0x54c07f007e0194032c07101910236045404380c1016805800810118⟩, ⟨0xdebea684600e606482e015a018,50,0x7c814701a2017c0a700fd00d001a40220067006000c8038010f026004480900128018002bc056810601f400dc04f0167008400980b401350168058006b816f01e2009008c0102021603480608190004a05840b1016302dc008c0ae815e⟩, ⟨0x6c2f53425c11804b01f00f107403641a00a904081c005a018,15,0x43400d007100e000e803900c002c205880b18167004c00ec0608023⟩, ⟨0x35342480a00300158080,7,0xc40380037013c059c0820052⟩, ⟨0x1bd7d4d04001ca0c905c02a411c018,25,0x1d01a0035406e00fc022c05a806f810b0168058006b8102014603e00b3809e023003480608023004a05840b10163⟩, ⟨0x23008083c41ca0c1,3,0x4a00890113⟩, ⟨0x6f5f5340e606482e011c018,24,0x6201c00600197032c01480820193014800dc04f0167004c00940b0816202c604d40c8011801a403040b70023⟩, ⟨0x6f5f5340e606482e015a018,14,0xa480db032603e806f810b02040640069002301900660060816e⟩, ⟨0x37afa9a0730324170018,38,0x280bb015202fc0b301650122002c00080520332032c0cc019201e002600120118006e02780b3800e008400940b0816202c605a006b8008021605bc081019001a40304011816e⟩, ⟨0x1bd7d4d09201ca0d005c02b41520a004c82380a0038,31,0x13c00a000d021e05e00380128032e030005780ad020c03e801b800e008405840b1016301be042c05a016001ae040806900c102ba029004f0167⟩, ⟨0x37afa9a12e04001e20e8072834011c070016809003000f,22,0x2b00150214009c0960029024c02b0058016a004c04cc092812702ba029004f0167004a05840b10163⟩, ⟨0x37afa9a07283401700a90470140070018,31,0x6540cb80c003380024000803b00b60148082019b014800dc04f0167001c0108013002502c205880b18008026a02d00b000d7020403480608023⟩, ⟨0xdebea681e20e505c02a411e050,23,0x51c02880db020c03e802900010016032006480e2006e0278007004202c205880b180df001003040858102⟩, ⟨0xdebea6846010007302e0080018,53,0x2c01d004400908015019e053c084005601b601bc035006c00e0009406f80f80216049409380fa001200040298008006e0038021005c02b604a40ae816001ae04080830104023c06740cf007700ec066804f016802c205880b180d2018205b80118190⟩, ⟨0x6f5f53423007302e0102018,59,0x5100018148019a000006a002c004e00180838016010a0060045016400e4067c094815d02b6059c01280df01f0058006b816f0204046808e003b01f4041808200090002014c08f0008006e0038021016102c4058c02e019d033c01dc03b019a013c06400b400d2018205b801180c0⟩, ⟨0x37afa9a07302e0102018,51,0x130045003d002e00e002c00560082018006a00db01ac05240a881a00180009406f81320268042c0b78102023800ec07d010400120004029811e001000dc007004202c205880b1805c033a067803b8076033402780c8016801a403040b70023⟩, ⟨0xdebea684ba0800280104070008,9,0xd00e605840b10163006e02780298104⟩, ⟨0x37afa9a1180398170018,23,0x65c0cf80700344068408f019d033c064006900c102dc008c03b8076033402780b4000e008405840b10163⟩, ⟨0x1bd7d4d0398170018,44,0x1da038407000210044040c06780d401b6052c0a00149028a05280d180700344068408300fa02080478073819d033c01dc03b019a0204064008580d2013c00380210023004a05840b1016302d0030406f816e⟩, ⟨0x1b0ad4d09641e00c9063821c10007903881a80d0038,11,0x4ec0318033012a025004500d901b000dc04f0167⟩, ⟨0x1b0ad4d09641e00d9064826410007903881a80d0038,9,0x13b00c6023c04c016102c4058c048009e⟩, ⟨0x1bd6d856a681e00e806803241700a903c81a0070018,19,0x37800f81a6034a02cc05100ae02ce008c012816102c4058c06f80d7018202ac052809e⟩, ⟨0x35340f807883a01cc0e406802e0102018,32,0x14203d808700f2016401b8036806b02b8054005e0070013e02800b580c0013c059c0130023004a05840b1016301f002e00d200b402c0035c060816e⟩, ⟨0x6c2b5341c807883a01a00cd06482e015a0a904702000f206802b8140070018,28,0xc20198030013d018804e408a008e00fa036800f0093020a0398077808702ce008c012816102c4058c06f80d70182042c04a809e⟩, ⟨0x1bd6d4d08c01fc0fc07403981c80d00660324110087040015c070029,28,0x17c0258009006400c404dc09e80a8027404e401780860118022806c007500040374042803702ce00200b2009501700294092009e⟩, ⟨0x1b0ad4d07201e60f107783a01a00cd06483041700ad054823810007903400e0060018,37,0x131027c00e0033003e00c201580300109007803100450114011601f40a600da0352031402100df012a0250069809e010e035c082801e01cc008c012816102c4058c060810b⟩, ⟨0x353423007403981c80d006482e015a018,40,0x19806ac08880b10164041402d01aa0128034c097012f01ee04740af815d02b605500b3802301be03e005a016001ae03040d401a702d201080b0816202c602e00b70168014a027809201a4⟩]
def os : List (Nat × Nat) := [(380,0xdebea681cc0e406482e005a018), (381,0x6a684b21cc0b003c41d00cd06503241700ad04382000a0018), (382,0x37afa9a0ee07503901c407e03cc1c80d806603241820b805682a403000c), (383,0x6f5f617a9a073039010007903401600a0038), (384,0x37afb0bd4d03981c80c905c02380a0018), (385,0x37afb0bd4d03981c80cd06482e011c018), (386,0x1bd7d85ea681cc0e406482e011c018), (387,0x1bd7d856a681e60cd06483041700ad0548238100018), (388,0xdebea681cc0e406482e011c018), (389,0x6f5f5340e60720324170018), (390,0x6f5f5340e807303901a00cd05c02b411c018), (391,0x3e01cc0e403501a4092029), (392,0x37afa9a07403981c80d006682e011c018), (393,0x1bd7d4d03a01cc0e406802e011c018), (394,0xdebea681d00e60720340170018), (395,0x6f5f5340e60720344170018), (396,0x1b0ad4d09644601600a403c41dc0ec072034019a0c805c02b411c08804382000d0018), (397,0x6f5f615a9a07f03f01f00ee075834019a0c805c02b01520a604700e004e018), (398,0xdebea681cc0e406682e011c018), (399,0x6f5f5340e60720334170018), (400,0x37afa9a0730390170018), (401,0xdebea681e20e506a03341920a905002380e004c), (402,0x37afa9a12c83c41ca0d406683241520a0), (403,0xdebea684600e606482e015a018), (404,0x6c2f53425c11804b01f00f107403641a00a904081c005a018), (405,0x35342480a00300158080), (406,0x1bd7d4d04001ca0c905c02a411c018), (407,0x23008083c41ca0c1), (408,0x6f5f5340e606482e011c018), (409,0x6f5f5340e606482e015a018), (410,0x37afa9a0730324170018), (411,0x1bd7d4d09201ca0d005c02b41520a004c82380a0038), (412,0x37afa9a12e04001e20e8072834011c070016809003000f), (413,0x37afa9a07283401700a90470140070018), (414,0xdebea681e20e505c02a411e050), (415,0xdebea6846010007302e0080018), (416,0x6f5f53423007302e0102018), (417,0x37afa9a07302e0102018), (418,0xdebea684ba0800280104070008), (419,0x37afa9a1180398170018), (420,0x1bd7d4d0398170018), (421,0x1b0ad4d09641e00c9063821c10007903881a80d0038), (422,0x1b0ad4d09641e00d9064826410007903881a80d0038), (423,0x1bd6d856a681e00e806803241700a903c81a0070018), (424,0x35340f807883a01cc0e406802e0102018), (425,0x6c2b5341c807883a01a00cd06482e015a0a904702000f206802b8140070018), (426,0x1bd6d4d08c01fc0fc07403981c80d00660324110087040015c070029), (427,0x1b0ad4d07201e60f107783a01a00cd06483041700ad054823810007903400e0060018), (428,0x353423007403981c80d006482e015a018)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 380 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x32018fcc6862930e97b8b9c5c22db963cb1a58b2c21594a9a54429f94eca4e50227893b89ae4d12620f2c7903bf1df0eb07483891c10da86b63431a10c3c5a424611588584241ea0f4073c39a1c30d405c02b81440a104a423010c06f033016e071035814009c00c else (if page<2 then 0x60a30457ecbf55cbae55714b865bf2da1696b335802ba9552aa854f2a2150ea7952ba925416a054e1a6cd3649aa4d4264d2fc97149c24dd2188d3469233518a8a144f22690d88183f09f74f967c63e19e68e927463a29d10e5e72b3949c24dd86e934b1a40cc4642 else 0x80e402a00b0027fe3fe5feeff27f8bf3df9cfc47dcbe35f16f877b33d2de82ef37753b45d40e697343971c78e337193895c38e1870bb7e1aead736b8b5b9ad8d646a0b4fda72d37690b47d9d6ce46613301978ca7652328d944c9663030e9870c2f60f306982ec15)) else (if page<4 then 0x9d04e7e6b33569a6cd1e6693189864b5256d2ad955ca9653529993fc902445213904481e3951bf8ddc6c235f1a38d0c66a32d1938b845962c715d8a544a622511188043e61e90e686743121870b685a42c21590a2850c27e13b09b84cc26212508f834c18a07f01e else (if page<5 then 0xb27592ec95627b12d892c475fdafd57c6bbd5b7ad9d6a2b4b57dabbd5daae955daa7d53aa9553da9c54daa6b52fa9754b6a39509a7f53ea9eb4eea72d3829b14c2a56d28e92b48da4051fe8dd469a3251828114039fecfca7dd3e69f24f727b53c49df4ece7593a1 else 0xc9664a324391ac8be45322190cc85e4071fd8f7c75e3431958b5c3f61c30d3859ba1dc9ae49723b905c7ee3d718b885c1adf96f8b7b5b72da76ceb635b02d756b5b58daa6d4769fb4f5a42d17689b3dd9d6cdf66eb35d992cc3660b2fd97acbb658))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 39, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5934 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 359) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5934 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5934) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (i-0) := by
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
theorem origin1Pg359 : ∀ k : Fin 1, 5934 ≤ seedRef (359+k.val) ∧ seedRef (359+k.val) < 5983 ∧ seedMask (359+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (359+k.val)-5934) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 359 ≤ i) (hi : i < 360) : 5934 ≤ seedRef (i) ∧ seedRef (i) < 5983 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-5934) := by
  have h := origin1Pg359 ⟨i-359,by omega⟩
  rw [show 359+(i-359)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5934 ≤ i) (hi : i < 5983) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (i-5934) := by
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
theorem origin6Pg360 : ∀ k : Fin 2, 6198 ≤ seedRef (360+k.val) ∧ seedRef (360+k.val) < 6255 ∧ seedMask (360+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (360+k.val)-6198) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 360 ≤ i) (hi : i < 362) : 6198 ≤ seedRef (i) ∧ seedRef (i) < 6255 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (i)-6198) := by
  have h := origin6Pg360 ⟨i-360,by omega⟩
  rw [show 360+(i-360)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6198 ≤ i) (hi : i < 6255) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (i-6198) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 6198+(i-6198)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt6 (i-6198) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg362 : ∀ k : Fin 3, 6255 ≤ seedRef (362+k.val) ∧ seedRef (362+k.val) < 6326 ∧ seedMask (362+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (362+k.val)-6255) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 362 ≤ i) (hi : i < 365) : 6255 ≤ seedRef (i) ∧ seedRef (i) < 6326 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (i)-6255) := by
  have h := origin7Pg362 ⟨i-362,by omega⟩
  rw [show 362+(i-362)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6255 ≤ i) (hi : i < 6326) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (i-6255) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 6255+(i-6255)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt7 (i-6255) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg365 : ∀ k : Fin 3, 6326 ≤ seedRef (365+k.val) ∧ seedRef (365+k.val) < 6386 ∧ seedMask (365+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (365+k.val)-6326) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 365 ≤ i) (hi : i < 368) : 6326 ≤ seedRef (i) ∧ seedRef (i) < 6386 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (i)-6326) := by
  have h := origin8Pg365 ⟨i-365,by omega⟩
  rw [show 365+(i-365)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6326 ≤ i) (hi : i < 6386) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (i-6326) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 6326+(i-6326)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt8 (i-6326) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg368 : ∀ k : Fin 12, 6386 ≤ seedRef (368+k.val) ∧ seedRef (368+k.val) < 6445 ∧ seedMask (368+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (368+k.val)-6386) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 368 ≤ i) (hi : i < 380) : 6386 ≤ seedRef (i) ∧ seedRef (i) < 6445 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (i)-6386) := by
  have h := origin9Pg368 ⟨i-368,by omega⟩
  rw [show 368+(i-368)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 6386 ≤ i) (hi : i < 6445) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9) (i-6386) := by
  simpa only [show 6386+(i-6386)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt9 (i-6386) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6445, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State9) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs362 : i < 362
  · by_cases hs359 : i < 359
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs360 : i < 360
      · obtain ⟨lo,hi,eq⟩ := origin1Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin1Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs365 : i < 365
    · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin7Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs368 : i < 368
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 49 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 49, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State10]
  by_cases h : i<6445
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6445 < 49 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6445) hj
    change Sat f (wantedMask (i-6445))
    rw [q]
    exact outGood f good _ hj
