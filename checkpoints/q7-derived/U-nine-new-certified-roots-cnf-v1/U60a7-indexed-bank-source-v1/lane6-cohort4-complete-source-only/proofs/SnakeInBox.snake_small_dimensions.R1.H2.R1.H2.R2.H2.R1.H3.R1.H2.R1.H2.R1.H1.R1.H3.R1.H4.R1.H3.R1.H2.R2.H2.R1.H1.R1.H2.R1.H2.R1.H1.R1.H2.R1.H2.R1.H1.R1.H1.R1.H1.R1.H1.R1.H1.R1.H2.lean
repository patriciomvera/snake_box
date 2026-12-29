import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def ws : List Nat := [0xa3009002800c004, 0x198e009002800c004, 0xd406402a814009202400c8050018005, 0x1a80a404a005, 0xdeb821808c02600b0038010007, 0xfe024806401e007, 0x8540a00300100038018008, 0x8440a002f010007c018008, 0x1a9a07802b010007103401940a004f0120080018008, 0x83009e0490178080018008, 0x337411804c02180f205701c0080032008, 0x37ae0f005682000e204f01780b4040008, 0x4a01c80e005181c40de06803000e006e03501800bc052008, 0x1a9acc6892438012808003f41820b8054828013206802000e8052008, 0x1b0a0a403841b209903c8140052008, 0x679823009803c8154070008, 0x5200d005802a8134092008, 0x5200d005702a813c092008, 0x198e0248048014009, 0x6a6b31c0e106c8048014009, 0x66e8032009, 0x6a68052009, 0x6a68130009, 0x361400b, 0x41807c030015009803c010007402800c, 0xa603300d805c028013408800c, 0xb403a00d, 0x13405a00d, 0x684b3741ac060828c09a00d, 0x8400bc03e010007c02c00e, 0x13c03e00f, 0xa200f, 0x3614013, 0x9a02d00e803801a80c8048014, 0x1a8074032015, 0x4c8164032015, 0x8540bc03e017808003e016, 0x1b807c032017, 0x2b807c032017, 0x4c8164032017, 0xd4d67981b00d505c026411008603c80e4052018, 0x3920d706a82e01400990490228110018, 0x33cc22d06c03541a00b80580230110018, 0xcc03601700a004c8250110018, 0x3d81b00d705f02e016e0a30500264110018, 0x19bacc686601ae0d505c0264110018, 0x6798130018, 0x6a68130018, 0xcc03541920b805a8280132018, 0x492018, 0x37ac0a302b8124040019, 0x19ba12e046013006002c0154040019, 0xcdd0218042019, 0x3c010007903901c40d406803301900b005001d00a4044019, 0x4a00f20710148098048019, 0x3c80e4052019, 0x1bd605180e4052019, 0xbc02000f20740340160052019, 0x5e0100079034015406a019, 0x1e008003c81c40d006702b813c070019, 0x6f582000a304c8100072019, 0x3c8104072019, 0x3c8164092019, 0x3c81640aa019, 0x3c81640ae019, 0xde0ec284601b60bc033c1920c1051827c13208003c81dc0d0019, 0x920132019, 0x1a9acdd00e803c01c, 0xcdd663413801c, 0x3e817409a01d, 0x3e81740aa01d, 0x13a01d, 0xcdd663413c01e, 0x1f80dc05e01f, 0x96429c057027812809201f, 0x6a6b47d9bacc685001fe0f9070030017c0b8051826411008003e8164052020, 0x50010004101f00f0070020, 0x33d19bacc689202800f807503981c80e0060028c10c07d0300104070020, 0x50018008002080f8078020, 0xd4d0300074021, 0x67983500b804c8218050022, 0x3534023, 0x9602b00e204d01e00c005a024, 0x5480a404e025, 0x1a80b4052025, 0x3280d4052025, 0x3b80dc066027, 0x1dc0ce027, 0x34017a0b805682a414c0a0047022005a028, 0x35359e607c835c1820b8054826410c028, 0x6a01700a90530290110028, 0x33cc1a805c028c11a028, 0x33cc1a805c028c132028, 0x3500e805c02a4146028, 0x12e06a01700b00548298148028, 0x4b2028, 0x6f5c0fa079032811005a029, 0x3c80e406a029, 0x6f5c0f206c032811006a029, 0xbc02000f206802c015406a029, 0xbc02000f207603a01a006a029, 0x3c80e406e029, 0x1e00a303c81a4074029, 0xdb385c01e00e4070028c100071034018009a029, 0xb802a410007d03881940a0029, 0x25c0bc02000f207603a01a00c0029, 0x36cc0a303c81a80d2029, 0x960152029, 0x68f81700a304e826406802c, 0x1a9acf304001fe0e106c03401820b8051818008002c, 0xd4d66e82800e006002e013208604001f408202c, 0xd6304001fe0f107203201600aa05201c009802c, 0xcdd096014602c, 0x6a6815802c, 0x3e80f406a02d, 0x3e810407a02d, 0x5c01e007f038819409202d, 0x3e81c40da02d, 0x97015a02d, 0x34241ae07f828c13e02e, 0xd4d06b81fe0ee06082a814c02e, 0x3881bc0ce02f, 0xb803c00fa071034019c09e030, 0x82031, 0x2040e2031, 0x4040e2031, 0x4c806c033, 0x6f582000f806082f015a0a90518260080034, 0x68f81f80f806082f81780b80518280080034, 0xd4d68f849022107e03e01c00c105c028c080034, 0xd4d03f41f20c105c028c080034, 0x6d03280f406a02e016a0b20568290130034, 0x68f82000fc07c030417c0bc05c028c140034, 0xd1f08841f80f805e02e0146034, 0x1a9a0da03d01820b805902b4148034, 0xd4d6900168034, 0x4ca034, 0x3e810407a035, 0x66e823009804301e40b0035, 0x3e81e40ea035, 0x3280d405e827012a035, 0x99016a035, 0x2ec07e03b81980ac036, 0xd4d690016c036, 0x3c81dc0ae037, 0x3c81dc0ce037, 0xdebea681e008604001e40e206802c0140074038, 0x5e010007903a019c08e038, 0x5e00f207603a01a00b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01d00d0038, 0x25c12401e40c0039, 0x4c825c12403800f2039, 0x1a9a0e004001fa0a904e826408003a, 0x6a6b37603a, 0x70028c0c003b, 0x6f5810c03b, 0x85010007d03a01b00b803c, 0x6f5c10007d03a01b00b803c, 0x17a03d, 0x35359bacc688741fe0b8051826408203f, 0xd4d08741fe0d705c028c08203f, 0x17e03f, 0x1bc0db36a6b3cc0a303501a4092040, 0xd4d092038010007f03841b00d005c02180c0040, 0x33cc10007f83841b00d006082e014009c04902280c0040, 0x35359e6cdd0a8038012808003fc1c20d806803041700a905182640c0040, 0x8003fc1f20e807083601a00c105482800c0040, 0x6a6b3cc2480e004001fe0c105c02800c0040, 0x2000e106e03601a00c105e02e00c0040, 0xd4d030010c040, 0x2000ec06082f01700ad0518280118040, 0xe004001fa0c105c02b4140040, 0x7001fe0c105e02e0140040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0x6a68180040, 0xd4d05001fe0f8070030017009904302000c0041, 0x1bd7d8503fc1f00e006c03041700a904c82180d0041, 0x80830417a041, 0x960182041, 0x2a8134092045, 0x2e81640aa045, 0x6a68190048, 0x14409a049, 0x1c40a2049, 0x1fa0f905182640a2049, 0x36159bacc6866017009904401e40b2049, 0x6e4c1f00f007303900d2049, 0x192049, 0x52809804b, 0xdeb033010c04c, 0x6b1819804c, 0x14409e04d, 0x96419a04d, 0x2bc07e030017c0ac04e, 0x7381dc0d7067832413e04e, 0x7381dc0de067832818c04e, 0xd85663419c04e, 0x6b1819c04e, 0x1c40a204f, 0x97019e04f, 0xb803c010007d03881b80ce050, 0x5c01e008003881b00d0050, 0x5c01e008003881b80d0050, 0x12c05c01e007d03c81c40d0050, 0x1ac806703300e2051, 0xd630330190051, 0x6c281a8054, 0x3c81640ae055, 0x3e81e40ea055, 0xdeb035810c056, 0x6c281ac056, 0x3c81dc0b2057, 0x1ae057, 0x11807c02f010007f83c41dc0de06682f80f207403801a00c0058, 0x600218100058, 0x1b2059, 0x2040fa05d, 0x1ba05d, 0x1be05f, 0x1b3807203800c8060, 0xd8508b429010007f83841b00d006402800d0060, 0x3c01cc0e407001c00d4060, 0x7303901c007e03e01c80d4060, 0xdb367a01d40e407002180d4060, 0x70028c0d6060, 0x1bd608003e41600a905182640e0060, 0x70028c0e6060, 0x1f00e607203800f0060, 0xdeb034410c060, 0xdeb038010c060, 0x4001fe0f107203841b00c905c02a414c0a40500248114060, 0xcf308b42000fd07083601ae0d00500248114060, 0x22d08003841b80d80680248114060, 0xf003fc1c20dc06c0340140060, 0xf004001c20de06c0340140060, 0xf004001c20de06e0340140060, 0xd1f8380146060, 0x1bd607303901c0060, 0x1b0a05c02a410c061, 0x3e81c40da065, 0x3e81e40ea065, 0xd9c83980d4066, 0x6ce4146066, 0x1dc0de067, 0x5c01e008003881b80d8068, 0x35340f806403041700a904402180f2069, 0x1d2069, 0x1b6407503981c806a, 0x37ac06b, 0x1f40ea06d, 0x2040fa06d, 0x1da06d, 0x684835c0a304701fc0e206f, 0xdeb03c010c070, 0x7c02000f107703b01a0070, 0x3781b9307e03e0102071, 0x1bd6dc983e0102071, 0xa801e2071, 0xde06d9c1e4072, 0x6f5b726073, 0xd8506d01700a304c81f40f2075, 0x1bd607c03981c8078, 0xdeb03f8146079, 0xdeb6e4c0fc07c, 0x1fa07d, 0xdeb6e4c1fc07e, 0x1fe07f, 0x202081, 0xcc60248114086, 0x4520ce057027811e086, 0x32c0b604f026012e086, 0x6a68144086, 0x37afb0a08002e0152086, 0x38c0e606b032018e086, 0x6a681ca086, 0x6a681ce086, 0x6a681d6086, 0x3724086, 0x8c41a00b00500238118088, 0x19806b83541700b5050026412c088, 0x8801f00f007303901900b805802a4146088, 0x8a41f00f007303901900b805802a4146088, 0x6a01d00b805802a4146088, 0x6a01f20f105c02a4146088, 0x7201b00d00648318188088, 0x2a4132089, 0x324152089, 0x353408b, 0x2f413a08d, 0x97417a08d, 0x2fc13e08f, 0x33c13e08f, 0x3534093, 0x2f413a095, 0x7581ec0de06c035c18c096, 0x6b827c132097, 0x492098, 0x6d81fe0b805b828c13e099, 0xd4d66e8142099, 0x708364192099, 0x7083641aa099, 0x7083641ae099, 0x7c83841b2099, 0x679813c09c, 0x13e09d, 0x6082f415a09d, 0x6082f416a09d, 0x37417a09d, 0x70837419a09d, 0x7f830417e09f, 0x7f83841be09f, 0x6a681c20a1, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x1660a3, 0x1e60a3, 0x6f5b47e0a3, 0x6a01e20c905c02a414c0a4, 0x6d81ec0be05c02dc1640a6, 0x7c83a41920a9, 0x7c83c41d20a9, 0x4ba0ac, 0x6082f416a0ad, 0x7f830417e0af, 0x1820b1, 0x37adb65cc6892438010007903041700b7, 0x3fc1be0bf, 0x3fc1de0bf, 0x4041fe0bf, 0x1b6708083c81e20c1, 0x8083fc1f20c1, 0x6a83341920c5, 0x6b833c1920c7, 0x34419a0c9, 0x7083641ae0c9, 0x76837419a0cb, 0x34419e0cd, 0x7f83841be0cf, 0x7f83c41de0cf, 0x3e80fc07c03d41c80d4, 0x7083641ae0d5, 0x7f83841be0d7, 0x3fc1de0df, 0x3fc1ee0df, 0x4041fe0df, 0x4041fe0ef, 0x5420f0, 0x4041fe0f7, 0xdeb6e4c1fc0fc, 0x1fe0fd, 0x41a119, 0x420119, 0x42a119, 0x432119, 0x37ae119, 0x408129, 0x410129, 0x41a129, 0x428129, 0x432129, 0x37ae129, 0x41212d, 0x412133, 0x37ae135, 0x37ae141, 0x408149, 0x410149, 0x422149, 0x42a149, 0x40a14b, 0x41214d, 0x40a14f, 0x40a15f, 0x418171, 0x430171, 0x37ae171, 0x410177, 0x428179, 0x430179, 0x37ae179, 0x442195, 0x43a197, 0x438199, 0x440199, 0x450199, 0x45a199, 0x462199, 0x4381a9, 0x4401a9, 0x4441a9, 0x4521a9, 0x4581a9, 0x4421ad, 0x43a1af, 0x4521af, 0x4581af, 0x4421b5, 0x4501b5, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4461c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4521c7, 0x4381c9, 0x4401c9, 0x43a1cf, 0x4521cf, 0x43a1d7, 0x4401e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x4521f1, 0x4421f5, 0x9744b2249, 0x4ca249, 0xa804b8258, 0x542259, 0x353598f, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3535a41, 0x358da9b, 0x3615ac7, 0x35e9ac9, 0x3615af5, 0x37adb67, 0x37adbc1, 0x33cd9bacc688b42000fe07e83841b00d005c028013209204502200c0018, 0x6f5814609804302000f20570148080032008, 0x10007f83e41c20d806803241820b8054828c140060, 0xdeb6c281f20e106c828c040019, 0x7e83e41c20d806803241820b8054828c140060, 0x37ac0ff07c83601700a905002180e0060, 0x361410005c02a410c041, 0x35359e608003fc1c20d806803041700990440180080018, 0xd8504001b00b8054826410c08003c8124052020, 0xd8504001b00c905c02a413208604001e40b2029]
def ts : List Step := [⟨0x36159e6cdd07842000ff07083601a00c105c02a414609904001f40f20680300160080029,15,0x5f40b50039014c04180cb818f034206780d3806b0378047c0d781b0⟩, ⟨0x6c282000f806c02e01520990430200052020,68,0x6a002001d80540036033806300d4010803000a4815402b004d409b00ec01d606fc0df00ff01d002dc0de8076034800f002101bc023e06c40d90051021c04e809d81a9013804140b0006d014a02a8073013901ce06a80d6013f037603c0093012102120430084011700d6005403501b3022203e80838115022404500d781b0⟩, ⟨0x361410007c03601700a90430200052020,28,0x1d806800ac019601a602a00db002f02540700073013901ce03c00d501ac027e02a80dd8108020e045408a0111022400540d781b0⟩, ⟨0x1a9acf304001fe0e106c03401820b80548180080018,3,0x47c0de002e⟩, ⟨0x1a908003841b00d006082e014009d04902280c0040,6,0x570135032803a80c4018a⟩, ⟨0xd8504001f00d805c02a410c080,54,0x4e817301fa036c039008b01bc02ac054807f032c04cc0540120028803e0095005b00b4017802e805c0386070401a01c202120294036810c0210041c08b8121024c045008a813a027606a4073013901ce03c00d501ac027e04480888147015406ec0d781b0⟩, ⟨0xd8504001fe0d805c02a410c080,42,0x9500a8014c065c0d0816801d805e00ac00cb01a602e4019015d006802dc03a814301f004240e1006d036e06e8053810c022e06a4073013901ce03c00d501ac027e044808880aa037606bc0d801c4⟩, ⟨0xd4d679b37410007f03f41c20d806802e01320880430180080018,8,0x32c02900da8031021c04980908139⟩, ⟨0xd4d66344921c008003f41820b8054828013208003881b80d005002000e8052008,7,0x3300bc816a001a040c0d3806b⟩, ⟨0x1b0a08003601ae0b8054826410c080,49,0x59038e03f80920131013202bc0cb018e01d2043809301210138042c0090017004006a005181b401f406cc0718147017402dc0dc81c4015404e402101c6023e057c08b81c5037606a80d6013f0222039c07301a9022403c00d781b0⟩, ⟨0xd8504001b00b8054826410c080,26,0x6a0032006807200e3011f035206a80d6013f016e06e40af81c5022e071005501bb0272039c073011201e004440d781b0⟩, ⟨0x6c282000d805c02a410c080,31,0x3a40698196006400d0052002f0254072405b81b902be07140e20117024204980d480e60272039c07801aa035804fc0890111015406ec0d781b0⟩, ⟨0x1b0a08003fc1b00b8054826410c056,69,0xc301920090087802502ee046003c008f02d205980910146029402880a400a6015c02bc0cb818d0342067c076015801a606b8087013b027804f807c80fa022c045408a0147021804c801a0043008e02700d4811f034e069003580500386029409c81260242014402101c2015406ec0d501ac027e044407380e6022403c00d781b0⟩, ⟨0xd8504001fe0d805c02a4132086,35,0x3fc08100e8028402dc01901cb0238047c08b8114027404ec0a381ca0386029409c8126024200d00e100aa037606a80d6013f0222039c07300f0035e06c00d48112⟩, ⟨0x6c282000ff06c02e0152086,60,0x3a001c024808f003c0304013001b00f0050406300d4018005240ac815a02a8056006e013601d803a80d00191031a06580c90195015004a80e600430068005002381c2014a01b40d7010e024c048409d813c027a06a404e00e60272039c07801aa035804fc0890111015406ec0d781b0⟩, ⟨0x6c282000d805c02a4132086,77,0x20000006003a000500a405e4003016c0044006802a016802d405a40b3804400e2027c0068099015802b808e81960314016407480d3008400c801a007c038c02e8071811f021c049809081a90138051c0e5010b021402080090017004006a005180b70372041c08401150228057c0e68117015404e407380e601e006d00d501ac027e04440d781b001f406ec0d98112⟩, ⟨0x361410006c02e0152086,34,0x7480d3032c00c801a00a4005e04a80e700b70372041c084015f039a045c0908126022804540d480e60272039c07801aa035804fc0890111015406ec0d781b0⟩, ⟨0x1a9a12406d02f00f406082e01640a404001e40e806803001600aa029,5,0x144012e021804a8063⟩, ⟨0x36141f00f0073829010007f83c41c20d9068031813207903801a00c0029,23,0x5480768100018a05500aa80c7019e004400701390026005c01001a8016e04b40d781b001a804bc068012e⟩, ⟨0xd0966e84b21ac0a6030414606c02e015409a049,5,0x19016a02e000e00c2⟩, ⟨0x1ac6d0966eb31a23010607c03c01ae0bc04001fe0f107083781a00cd060828c0f207403801a00c005802480b4040008,14,0x6381550012035c00d0077026e0110098813601da04e40d781aa⟩, ⟨0x6c2b37598d12c85381fe0e106f815c094049,5,0x4a0090031809c0154⟩, ⟨0xd8509202000ff05c02a4132086,85,0x9401200194047812b026204d807681d4017c02fc0e900da01f807400be017502ec05d00b9817102e0074408181a700d6014008981560340064408d81a2033806240cc01a3031e062c0cb0192032a064c0540051035c04380930121027404f40d480e6027206a80d6013f0222051c06c8160016e03dc096811f015406ec06a012f01a4034009701090218045c083813001ce03c00e78115022404500d781b0⟩, ⟨0x6c282000ff05c02a4132086,16,0x6400d001881d501a802dc097812d022206bc0d801a901ce044807801cf⟩, ⟨0xdeb028c13008003c81d00d005802a80a4032008,8,0x2c805f40078039007006a80d6013f⟩, ⟨0x1bd6d4d06d03500f406082e015209804302000f207403401600aa008,15,0x5900be808a007402180a2005e03ae04e809d813d022206a40a3802f⟩, ⟨0x1bd6d6308c03e01e00d704642000ff06f030410c07903801a00c005802a8124040008,29,0x1d300de02fc008017c02e405840b18162022804380930121027404f00d480e601ce06b009f8111035e051c05e80d20212043008b80ff⟩, ⟨0x6c282000ff05c02a410c049,65,0x1440106021c019808a03b204080ec00d202ac03400ac015701a600c805181ae027404f40da01b301f403640098017004006a00b001090218045c0cb81070370073c01a002f0352045408a017f031e068c0c98189031a06880ca81a0032c02a009501d6015404e407381aa035804fc0890111037603c00d781b0⟩, ⟨0x361410007f82e0152086,44,0x20206d807f80d400b405000a88120016e07680c48107032a06e001a00a8005e04a80eb0160022e045008a813a027606d00d48139035406b009f8111015406ec00981cf01ce04480780017004006a00d781b0⟩, ⟨0x1b0a08002e0152086,17,0x1b8006800bc09801070210076c0e780e70352044808a0111022a06bc0d800f0⟩, ⟨0x36140ff07c03801b00b8054826410c041,25,0x6600be02c80a600b4016204f808681dc013603840710111022c06ac0d681ae02de03bc072811501e004500d781b0⟩, ⟨0x1b93d8568fb37598d12405e02e00fc07c03c01cc0e407003041700a9051826410007d03c81c4092040,18,0x4a8061017603ec02f80810306032c066811a023602e405e00bd035e06c008f8147⟩, ⟨0x3615a3ecdd66341f80f8070035c1820b8051826411007d03c81d4080018,9,0x182005a0204068008b01a406bc0d80031⟩, ⟨0xd4d03601ae0d5066832418c0b80500264110018,6,0x8f014e005204840930150⟩, ⟨0x6f5f47d9bacc682e014609903e81e40d806502e81640aa029,6,0x36006000c4011005b0046⟩, ⟨0x1bd7d8566341fe0f807b03c01dc0e407003601ae0cd064830417c0b8054828c13208003e81e40e206002000c0052018,42,0x3c018d0018065404000ad013e02780f080d003c0053c06380c801ec01a007880dd01e8024404b009503be0194047802c035c04ec09e00ee02d605e80bf0160023e04b004d0015035e06c0033009b⟩, ⟨0x6a6b47c0fc07c03801aa0c906082e01460a004c8100068018,6,0xc100300102021c0d70031⟩, ⟨0x3535a3e0bc03f01f00e006c03541920b8050026411008604001f40f206802b8100052018,10,0x6a809500c8022c0f18028022206a80d600aa⟩, ⟨0x6c281fe0f807003601700a904c8218052018,60,0x288051404c0080010e022004a806301a2034806801e401a80788060006700cc05700a5815e023e04b003e80b703bc00c406f814c027c038408b01ab035a06b805501dd01ca038008600e401c405800bf017a01de026804d80ee01e004340ee010e024c048408a81110228045c0d781b0⟩, ⟨0x36140ff07c03801b00b8054826410c018,70,0x600150008a00a802201230118049c04f00ad005601c80830194030802040c7817f00ea06200c50187034c01c002e005f03ca02dc0ef0031022e04380930121021a05e80bf00ef035406b0077016001c00430072011f0258026804d80e5028e057406f814c0154077409f00e1022c06ac0d681ae03b80388088811501e004500d781b0⟩, ⟨0x6f5f5340f004302000f207102480e8052019,6,0x4900b9007c00dc0330111⟩, ⟨0xd8503fc1e00ee07303901c00c105c028c13208003c81d40d0060,21,0x7900f003cc0c680f601ba064007d80f2020c06bc0d8013b027805e807780e00218039006f80e2⟩, ⟨0x331c0f007303901c00a904302000fa07903b81d00d406001c00d405202500b0048014008,15,0x7c065000401ea024c07980dd00020154001805302f405f807780df⟩, ⟨0x198e13203c01cc0e407002a410c08003f01f40f207703a01a80c005601a80a403201600a0048014008,15,0x5b40bd807e011c015802b8021006c07a4046816b02dc03bc06f8037⟩, ⟨0xd8503fc1f00e006b82e01520990430100052019,72,0x82064406381850302032008c80cb025201d4098807102680514040008703d403580100017035005e808201aa035803b80b0014b01c00430072011f0258005004d01a5016e079c06f8069034801ac0210023004e034001f803903d00570086817e01de01980a600aa027c03840710116035606b40d701dc01360444072811501e004500d781b0⟩, ⟨0x6c281fe0f807002e01520990430100052019,28,0x1a801000f5803903d00198086809b02fc03bc0ae00e5022a0530055013e01c204500710111022c06ac0d681ae035e06c007801dc⟩, ⟨0x1b0a07f83e01c00d805c02a4132086,69,0x153018001600228125008804c404f00c70266027c00580ad00f004180ca018c031e051003a8188030c061c0d3007000b8017c0f600340028079806f815d029802a80ee80e5021c0498090813b027804f808680ef01c204580d581ad035c06a80d600ee02b80770070010c01c8038808a8114023e04b004d009b01e004440d781b0⟩, ⟨0xd8503fc1c00d805c02a4132086,36,0x1400618027005c00e6012c03700d8009e02c00a681ed023e04380930121021a026804d816f01de06a80d600ee02960770070010c01c80388088811501e004500d781b0⟩, ⟨0x2e00f007203801520a304001f40e2068030013c060029,5,0xdd01e801a003d00c8⟩, ⟨0x1b0a07f83e01c00d805c02a410c041,67,0x13004480a1010a06640cd011e029e031c0f781500240053805b80c003ce019c03300df00be035006800b3029802d0005000f009a00f403d810e024c048409f010d03b8038408b01ab035a06b80b2816f02f403bc0d501ac01dc0580070010c01c803880950016006800bc0f7009a01360444072811501e004500d781b0⟩, ⟨0x1b0a07f83e01c00d805c02a410c029,68,0x220050409400c4032206000ce819b033204780a781500240053806380d401a002dc06001ef0014003c0f3806700cc00dc09d813d021a05940bd00ef035406b0077015c029605780ad80e00218039000b0034005e07b804d009b01ca01f406f814c015407c009f00e1022c06ac0d681ae01c4044408a80f0022806bc0d801dc⟩]
def os : List (Nat × Nat) := [(447,0x36159e6cdd07842000ff07083601a00c105c02a414609904001f40f20680300160080029), (448,0x6c282000f806c02e01520990430200052020), (449,0x361410007c03601700a90430200052020), (450,0x1a9acf304001fe0e106c03401820b80548180080018), (451,0x1a908003841b00d006082e014009d04902280c0040), (452,0xd8504001f00d805c02a410c080), (453,0xd8504001fe0d805c02a410c080), (454,0xd4d679b37410007f03f41c20d806802e01320880430180080018), (455,0xd4d66344921c008003f41820b8054828013208003881b80d005002000e8052008), (456,0x1b0a08003601ae0b8054826410c080), (457,0xd8504001b00b8054826410c080), (458,0x6c282000d805c02a410c080), (459,0x1b0a08003fc1b00b8054826410c056), (460,0xd8504001fe0d805c02a4132086), (461,0x6c282000ff06c02e0152086), (462,0x6c282000d805c02a4132086), (463,0x361410006c02e0152086), (464,0x1a9a12406d02f00f406082e01640a404001e40e806803001600aa029), (465,0x36141f00f0073829010007f83c41c20d9068031813207903801a00c0029), (466,0xd0966e84b21ac0a6030414606c02e015409a049), (467,0x1ac6d0966eb31a23010607c03c01ae0bc04001fe0f107083781a00cd060828c0f207403801a00c005802480b4040008), (468,0x6c2b37598d12c85381fe0e106f815c094049), (469,0xd8509202000ff05c02a4132086), (470,0x6c282000ff05c02a4132086), (471,0xdeb028c13008003c81d00d005802a80a4032008), (472,0x1bd6d4d06d03500f406082e015209804302000f207403401600aa008), (473,0x1bd6d6308c03e01e00d704642000ff06f030410c07903801a00c005802a8124040008), (474,0x6c282000ff05c02a410c049), (475,0x361410007f82e0152086), (476,0x1b0a08002e0152086), (477,0x36140ff07c03801b00b8054826410c041), (478,0x1b93d8568fb37598d12405e02e00fc07c03c01cc0e407003041700a9051826410007d03c81c4092040), (479,0x3615a3ecdd66341f80f8070035c1820b8051826411007d03c81d4080018), (480,0xd4d03601ae0d5066832418c0b80500264110018), (481,0x6f5f47d9bacc682e014609903e81e40d806502e81640aa029), (482,0x1bd7d8566341fe0f807b03c01dc0e407003601ae0cd064830417c0b8054828c13208003e81e40e206002000c0052018), (483,0x6a6b47c0fc07c03801aa0c906082e01460a004c8100068018), (484,0x3535a3e0bc03f01f00e006c03541920b8050026411008604001f40f206802b8100052018), (485,0x6c281fe0f807003601700a904c8218052018), (486,0x36140ff07c03801b00b8054826410c018), (487,0x6f5f5340f004302000f207102480e8052019), (488,0xd8503fc1e00ee07303901c00c105c028c13208003c81d40d0060), (489,0x331c0f007303901c00a904302000fa07903b81d00d406001c00d405202500b0048014008), (490,0x198e13203c01cc0e407002a410c08003f01f40f207703a01a80c005601a80a403201600a0048014008), (491,0xd8503fc1f00e006b82e01520990430100052019), (492,0x6c281fe0f807002e01520990430100052019), (493,0x1b0a07f83e01c00d805c02a4132086), (494,0xd8503fc1c00d805c02a4132086), (495,0x2e00f007203801520a304001f40e2068030013c060029), (496,0x1b0a07f83e01c00d805c02a410c041), (497,0x1b0a07f83e01c00d805c02a410c029)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 447 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x2f4976cb625af2d51670b1057c2bd95acad05632aa9550a645292939498a2c51328394009fc49a23991b48d844f216108c7f43e31e78e986e63681af0d3c68230d1830b845a22c71600afc5582a91450a0c50427a12d893842821010287f03621a806c8190006002 else (if page<2 then 0x54baa2d504a8153da9c54b2a4251e27e93c69be4d8a6613089744aa253928a93949224111ea8ef474a2d5116889442a21110686b42a211508883c41da0b90428003fb9fc0f4879e3ce1e00ee47313889b60d966bc34f1a18cf266b32e995cca26263079834bf65eb else 0x727b889c42e196fd37a1bccdde6eeb695b1cd776b9b505a56d1a68033f99facf566e3351990cc6662330997ecbd65932b594cca464b321d90ac5a6153045764baa5d0ae196feb7d5b6ad5169cb4c59d2cbd656b1d58dac5561aafd57e2bcd5e0ae856e2a7d53ca9b)) else (if page<5 then (if page<4 then 0x8d9c6623291928c8c6322eb16e8b4c54a29513a899c49a2410ce84b420a0ff07d83d412208d04581ac0ce06102a812407e03701880a404601cfff7fd3fe5fdefd47e63f29f88fc07de3ee5f5afab7c2bdf5e9ef4c7a53d11e72f1878a3c45e1af0a769bb31d42e9f else 0xb00d7febe75ebaef5776b935a0acc55faaf7578abb55aeac355baacd55eaa952aa9054769e54e9a5e523a8d746aa2150c282b3f99fa4f6a7933c89e3cf1a7813ab97e4bde5ed2f59774b965c12cd9644b0e5632aa9544a92541294944c9aa4d125a92ac906481222) else (if page<6 then 0xcbb65bb2db96ccb1656b2b3956c9ae443215903c8063ff1fb8fcc77e33f1898b6c5762b71598aac54e2a313789ac4ce26312f888c43e20f0e5871c0e606f035805bfadfd2fc17ddbe35ef6f5d7a5bc4ddbaec375aba4dd1ee8d6fcb69db12d4f6a3b4ada3ac6f607 else 0x6ab7559aabd556a67519a8ad446a074fba78d3be9b74d9a6bd34e99f4cda65d32698f4c3a5dd29e94749fa4dd1a68c3435a19d0c685b3ff9f0cf6e7733b79d8ce767373999cbce5672736d9b3cd8e6a334f9a4ccfe65b32b994cc9e64b30d985cc2660b30397b))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6777 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6777 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6777 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6777 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6777 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6777 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 53, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6777 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 437) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6777 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6777) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg437 : ∀ k : Fin 10, 6777 ≤ seedRef (437+k.val) ∧ seedRef (437+k.val) < 6830 ∧ seedMask (437+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (437+k.val)-6777) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 437 ≤ i) (hi : i < 447) : 6777 ≤ seedRef (i) ∧ seedRef (i) < 6830 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-6777) := by
  have h := origin1Pg437 ⟨i-437,by omega⟩
  rw [show 437+(i-437)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 6777 ≤ i) (hi : i < 6830) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh1) (i-6777) := by
  simpa only [show 6777+(i-6777)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25FreshAt1 (i-6777) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6830, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25State1) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs437 : i < 437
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 51 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 51, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<51) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<51) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25State2]
  by_cases h : i<6830
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6830 < 51 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6830) hj
    change Sat f (wantedMask (i-6830))
    rw [q]
    exact outGood f good _ hj
