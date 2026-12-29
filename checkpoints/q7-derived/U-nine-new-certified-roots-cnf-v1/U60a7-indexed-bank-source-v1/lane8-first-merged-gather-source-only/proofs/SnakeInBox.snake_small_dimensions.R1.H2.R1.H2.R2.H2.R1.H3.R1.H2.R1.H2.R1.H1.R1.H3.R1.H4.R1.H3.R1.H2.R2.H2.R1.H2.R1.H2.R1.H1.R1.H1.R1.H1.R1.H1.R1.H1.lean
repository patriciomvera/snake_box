import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x6f5c08802400a0030010006, 0xdeb81540920350120030010006, 0x6f5c0aa04d0120050010006, 0x5401a006, 0xb401a006, 0x11401a006, 0x8440a0030010005401c006, 0xf405e02e016a0a4050026412c08801a007402a006, 0x2a807402a006, 0xd4d046013005801c00dc040006, 0x1a80a404a006, 0x4900e002000a404a006, 0x11404a006, 0x150019404a006, 0x24c06601b00b804e006, 0xdeb6e4f53409804001e40d006101c00dc052006, 0xf807303041780b805b829814009f044021c080006, 0x2a812408a006, 0x32812408a006, 0x29006802c0134092006, 0x53019806c030815409a006, 0x37ae0ad05401a00a004701680a4040007, 0x10e007, 0x4b2007, 0xdeb81c40c202d0100038018008, 0x8540a00300100038018008, 0x8640a00300100038018008, 0x6f5c0a00300100038018008, 0x4a40c20500180038018008, 0x6f5f53422906002b413208701f8070018008, 0x8440a002f010007c018008, 0xdeb8a804c82581240140098030010007c018008, 0xdeb81c409e030010007c018008, 0x6f5c0c204f0178080018008, 0xdebe84811e0870280080018008, 0xcc6046013005801c0080028008, 0x52009, 0x4b8009, 0xd6303841aa0c9058028010e00d, 0x11a00d, 0x11602b00d802e00f, 0x5580ec05802b814803e00f, 0x3780bc04e00f, 0xcf30a804b0248066010407a00f, 0x11e00f, 0x46013005801c0080032014, 0x12a015, 0x46013005801c0080032016, 0x8540bc03e017808003e016, 0x12e017, 0xd1f06601b008804380e4052018, 0xd4d03981c20c905c01c40b2018, 0x6a681cc0e106482e00cc018, 0x74039c1c20d806482e01600a004c822010e018, 0x679849022d07083601700b004c822010e018, 0x1aa0c605c029814009904b023810e018, 0x1b00c605c029814009904b023810e018, 0xcf3035c1920b8053023810e018, 0xcc02e016e0a004c825010e018, 0x6c03181700a604f826410e018, 0x11883601700b5050026410e018, 0xcc035c1920b8050026410e018, 0x8b41aa0c905c026410e018, 0x8b41f20d505c026410e018, 0x67983300d805c02d410e018, 0x67983300d806a82e010e018, 0x67981820bd05c02dc15a0a604c8258110018, 0x6a68130018, 0x9701ca0d806803241700b00548280132018, 0x6798142018, 0x37afa9a12c83c0172018, 0x492018, 0x2f012804001e40ce05801800a4048019, 0x19e608c026010e079030815c052019, 0x6a682920e102480e0060019, 0xbc02000f2068033815c070019, 0xd4d096440a1780a002e41000790350194070019, 0x19e604381e4072019, 0x3c81840b2019, 0x3535a120a002c4100019, 0x920132019, 0x6a6803c01c, 0x5801c0080030817809a01d, 0xcf3028813c01e, 0xd4d050018008001c00bc04001f, 0x2080fc05e01f, 0x30817c0ae01f, 0xdeb6e4f6140e7063029813208e04381840be01f, 0xa0030010004101a80b4052020, 0x347c2480a003801800b40400104052020, 0x6a682800c004000f0070020, 0x50018008002080f8070020, 0xb003800c205702a813c09a020, 0xb003800c205e02c015409a020, 0x6a680c2021, 0x4a00d003801800a404c024, 0x4a015006801800a404c024, 0x4001e40e406a034019c0c204901c00c0052024, 0x2500a803400dc052024, 0x21107802000e206702800e0052024, 0x361612807c03c01500690330104052024, 0x9a02d00e803c01c00d4064024, 0x3280b4052025, 0x6a681c20d805c02c014009d04c821c052025, 0x1a9a04c821c05a025, 0x14a025, 0xd4d68484b21b40798304170025, 0x35340c105f819c052027, 0x3b80dc066027, 0x14e027, 0x6798170028, 0x4b2028, 0xcf3096028008002080dc05a029, 0x1bd6d4d02640e2064030816005e029, 0x2580b803c01000710328140060029, 0xe4062029, 0x1c80dc06a029, 0x6a682800c004000dc06a029, 0x2080e406a029, 0x2080e406e029, 0xdeb6e4f5340c105c82a41000790340184070029, 0x2900790308124088029, 0x5200e206102c012408c029, 0x290079030812408c029, 0xd6385201ac0d40518184092029, 0x348194092029, 0x34819c092029, 0x3881a4092029, 0x1b0b07801a4092029, 0x2e00f003881ac092029, 0x2c4092029, 0x12806c034019e0c905c0280132096047021c09e029, 0x3881a40ca029, 0x3881a40ce029, 0x1bd713209604900f004001c40ce029, 0x1b0b07c01c40d2029, 0x1bd607801e40d2029, 0x28c0d2029, 0x1ac707c03c00d2029, 0x684816202c, 0x4ba02c, 0xcf3050018008002080e005e02d, 0x6a682500a804381a006e02d, 0x5c01e008003881a009a02d, 0x6e4c2e00f807802000f0071034019c0a002d, 0xa804c8258124013809802e, 0xa804c8258124033809802e, 0xa804c8258124033009c02e, 0x34241ae07582a410e02e, 0x6b81dc0be057829811c02e, 0x684815c02e, 0x6a6815c02e, 0xa804c8258124033819802e, 0x3f810407e02f, 0x1bd603881980c802f, 0x37ac25910688142e00f007302000f206101c00dc06a030, 0x82031, 0x1a9a07082e0152031, 0xda03d01780b805a8290128034, 0x6a683680f906a828c132034, 0x6a68168034, 0x4ca034, 0x3e810407a035, 0x3c81d40ca035, 0x36159e607c83dc0ac036, 0x6a6816c036, 0x3c81dc0ce037, 0x3f81e40ee037, 0xdebea681d00e105c0298082038, 0x4b221407801e40e206a03401840b0038, 0x1bd610285e01f006803301900b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0xd4e6a684b211805c82600b0038, 0x2f008003c81cc0d0038, 0x5e010007903b01d00d0038, 0xdc9ea682800c005a02000e0038, 0x1a9a060021c0f2039, 0x1a9a0730384170039, 0x172039, 0x3534140060020007c03c, 0x1f40ea03d, 0x1fc0ee03f, 0x6d9c1f80c105b828c0f0040, 0x2480e004001c00c105c0274132040, 0x10007e83341820b8056828c140040, 0x6a6838010005e02e0140040, 0x7002000c105f02e0140040, 0x1c907f03f01e40ea06082e0140040, 0x6a68180040, 0x4081c40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0xf004302040c2041, 0xf807802040c2041, 0x1b0b07802040c2041, 0x7982040c2041, 0x960182041, 0x29006802c0140092044, 0x18a045, 0x2900680308160092046, 0x18e047, 0xd6307201d00d8044021c09c048, 0x6a68190048, 0xa4028810006803281600a0049, 0xdeb6c2c4b214803301600a0049, 0x1840a2049, 0x3081640aa049, 0x3081640ae049, 0x1b660a403a810c06a03401840ae049, 0x3c81840b2049, 0x192049, 0x358c0e806c03241600a004e821c09c04c, 0x358c0e807283241600ad050023810e04c, 0x3601aa0cd064823c10e04c, 0x3a01ca0d006683241880b0056828010e04c, 0x6b1819804c, 0x1840a204d, 0x6c2819c04e, 0x1840a204f, 0x1b0acf305801b20c904c82000c2050, 0xf003881ac0d0050, 0x5c01e008003881b80d0050, 0x1c40c2051, 0xe6053, 0x6c281a8054, 0x6c281ac056, 0x3c81dc0ce057, 0x1b2059, 0x1be05f, 0x3534060, 0x3e01cc0e404081c40c8061, 0x4081f40e2061, 0x4081fc0e2061, 0x1b0b05182040e2061, 0x36160e607202040e2061, 0x1b9307c02040e2061, 0x35340f80780218102061, 0x1b0a07c832410c061, 0x1b0a07c8324150061, 0x8083841b2061, 0x8083841be061, 0xd7a83c01c2061, 0x9241c2061, 0x9601c2061, 0x9741c2061, 0x20d03901a80cc064, 0x1f00f003c01c00cc064, 0x1e00e607201c00cc064, 0x1f00e607201e00cc064, 0x1b0b07c01e00cc064, 0x1b0b07303900cc064, 0x1b6605182180d4064, 0x1e00e607202180e0064, 0x162064, 0x6cd81c8064, 0xce065, 0x1ca065, 0x1b6407503980d4066, 0x1b0b07803980e0066, 0x1bd607803980e0066, 0x366e0f807801e00e0067, 0xe6067, 0x3f81e40ee067, 0x679810c067, 0x1ce067, 0x4081c40da069, 0x1d2069, 0x20503f01f00e406a, 0x78028c0e006b, 0x37ac06b, 0x1de06f, 0x3781b6507903c00e4070, 0x1f00f007303900f0070, 0x1b3707c03c00f0070, 0x1bd60748324152070, 0x1b0b07803981c8070, 0xdeb6c2c1e0070, 0xdeb6cdc1e0070, 0x6d9c1e0070, 0x6e481e0070, 0x1b0b07c0380102071, 0x162071, 0xdc96d941e4072, 0xee073, 0x6d9b616073, 0xf807581f80f8078, 0x6a681c2078, 0x1f2079, 0xdc983ac0fc07c, 0xdeb6e4c0fc07c, 0xdeb6e4c1fc07e, 0x6f041fc07e, 0x202081, 0x6a68144086, 0x152086, 0x6a681ca086, 0x11183841a00b00470230110087, 0x88818c0a604b0238110087, 0x8b418c0a604b0238110087, 0x264112087, 0x8a41a00b0050025c118087, 0x7403841ae0c9053025811c087, 0x7383841b00c9054825811c087, 0x27c11e087, 0x2bc11e087, 0x4620e706782a412c087, 0x4b223106302c412c087, 0xe806f03601ae0d4068032412c087, 0x4f826412e087, 0x5b826412e087, 0x5b827c12e087, 0x6b82dc12e087, 0x8741f00e605f02e016e0a6050027c132087, 0x37ae0f005c02a4132087, 0x146087, 0x5782a414e087, 0x5b82a414e087, 0x7382a414e087, 0x37ae0f006402e0152087, 0x67832418e087, 0x73832418e087, 0x7201d00d806b8340192087, 0x1d00e5066832418c0b0056828011c088, 0xd403a01700b00548298148088, 0x7c83941b00cd06482d415a088, 0x7201d00e506c0334192088, 0x324132089, 0x152089, 0x33413a08d, 0x8741bc0be050027c12c08e, 0x88c1bc0be050027c12c08e, 0x16208f, 0x5a8274132095, 0x70417c0b805b82d014c096, 0x36c0f305c02dc14c096, 0x5c82d4152099, 0x5c82dc152099, 0x6082e4152099, 0x7c8364192099, 0x7c83641aa099, 0x7c83641ae099, 0x679813c09c, 0x6082fc15e09f, 0x6082fc16e09f, 0x67981c20a1, 0x33210007c83c81d40e806c02e016e0a2, 0x4580f207503981c80a2, 0x4600f207503981c80a2, 0x37adb9311603981c80a2, 0x679b31a0a2, 0x1520a3, 0xcf3096036a10006082e015a0a3, 0x1d60a3, 0x124039416a0a5, 0x7a01e00e907303901900a8, 0x4b20a8, 0x5c82dc16a0a9, 0x7201d00e106c032418c0a9, 0x4440e706c03401920a9, 0x74839c1920a9, 0x4ba0ac, 0x6082f416a0ad, 0x7e82f416a0ad, 0x8b01fa0e8072831016a0ad, 0x1620af, 0x6082fc16e0af, 0x1820b1, 0x37240b1, 0x7c83d41ca0b5, 0x2210fc04001f20e807283601700b7, 0x7e02000f907b03a01aa0b8, 0x7e01fe0f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x7e02000f907b03d01b00b8, 0x1bd7d4d03981c20b8, 0x4041fe0bf, 0x8002020fe07e03c01c00c0, 0x8002020fe07e03e01e00c0, 0x8083f41c20c1, 0x8083fc1c20c1, 0x22108083e41ca0c1, 0x7283341920c5, 0x34419a0c9, 0x34419e0c9, 0x1c20d1, 0x4041e20e1, 0x6a682000e1, 0xdeb6c2c1cc0e4, 0x1ce0e5, 0x3d41d20e5, 0x1d60e7, 0x1e60e7, 0x22c07f03f01e40ea, 0x5420f0, 0x1fa0f3, 0x1fe0f3, 0x42a117, 0x408119, 0x41a119, 0x420119, 0x42a119, 0x37ae119, 0x422127, 0x41a129, 0x422129, 0x37ae129, 0x41a135, 0x408141, 0x418141, 0x420141, 0x428141, 0x37ae141, 0x42a149, 0x37ae149, 0x37ae14d, 0x37ae157, 0x37ae161, 0x422171, 0x37ae171, 0x41a179, 0x420179, 0x428179, 0x430179, 0x438199, 0x440199, 0x444199, 0x450199, 0x45a199, 0x462199, 0x4621a9, 0x4521af, 0x4581af, 0x4421b5, 0x4581b5, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4461c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4521c9, 0x45a1c9, 0x4601c9, 0x4521e9, 0x4601f9, 0x446201, 0x458201, 0x9704b0248, 0x542259, 0x34259e7, 0x347da13, 0x3535a3f, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x366db0b, 0x36c9b0b, 0x3725b0b]
def ts : List Step := [⟨0x35340e60708324170018,53,0x1a500c602b003500e302f403880c5818c0072056c09e013101280258038803301be04600ae8184038006c80d80044006c03f80800034030205640e181c4038a03d407981270290057c0b2012501e00480059008802ee047c0c1018300de03d00730043⟩, ⟨0x35340e607082e00cc018,57,0x14902ac04b401d81ab007004f0020802c012c038400c80d8013403240088005038e004c066007b00f203340ce80a9020801780c08159038607100e28017004a03d4093815f024a03c004e81640164043804401770304060c02180ce010401bc07a00d201960730073011f⟩, ⟨0x1a9a0730384170018,48,0x246041c0bc01180158052805481a6035006740200135026001e40500156001800280338061020c07340690082019607300218159038607100e28017024e049407880f0013a0590059010e011005dc08f8182030601bc07a00e6⟩, ⟨0xd4d03840e206a03400e0060019,29,0x190050000c024802f005a00240c8818d0152037c0e181c4038a01780378017004a03d4093816401e806080c1805001e60138073011f⟩, ⟨0x6a681cc0e106b8324170050,55,0x1200d38069003800680a20026005806b809a012e037804e00a1005e030205640e181c4038a009407a814801e203c002701c7022a03f80800104027a0294007811800a003cc0928017024e044c0e781ce0110047c0c1018300de0438059009d02ee059007a00e6⟩, ⟨0x6a681c2068033815c070019,17,0x1a60322012c02481c303880714037812702c803d00928183023e014007980e6⟩, ⟨0x1a9a07303841920b8,39,0x35806c00d9026804b80e80113030203c407801c7027a04e007101d10208045409380a5001e04600e7810e013a059002801ce01e602200c100b200de04940c1811f02ee005c07a00e6⟩, ⟨0xd4d03981c20b8,24,0x1801e4030804a019607480830104039e0738044010e02ee02c80378017024a06080c1811f013a059007a00e6⟩, ⟨0xdebea681c20b8,28,0x17805f00bd80bd0150059802681680282010c09f813a02b2070c0e201c501e006080c1811f030e062009f01d3024e059007a00e6⟩, ⟨0x1a9a0708324170018,42,0x18019b006201540468057022a04bc05880bd012e014c0458170023405300b7816d007600d40b4014100bc05640e181c4038a05200af812501e006080c1811f027c074c093816401e803980ea0043⟩, ⟨0x22c080839c1c20c1,5,0x18902f805ec0c38188⟩, ⟨0x1a9a10a8384170018,50,0xa4812d0356055801b8041005800ec070801901b003240088005038e004c03d8079019a067402f018102b2070c0e201c5002e009407a80f0013a042409f01d3024e059004401d40304060c02180ce010401bc07a00d201960754073011f⟩, ⟨0xd4d0384170018,41,0x122016c02d408c00ac0156016c02d00a9034c066c0eb80b1017a075801b00d20104032c0ea8043038607100e2805e01e6049c0a40164024a03c00e9810e0110075008f8182030601bc07a00e6⟩, ⟨0x35342310708318162019,21,0x2f031e00c40cc8133009e0178092818300a003cc026812702c803d00e181c4038a0138073011f⟩, ⟨0x35340e106002e011e050,33,0x23000c063c0cd019900a8025c0298131026000b002f0017004a03d40af015f024a060c04e805001e60134093816401e8070c0e201c5009c0760073011f⟩, ⟨0x1a9a0708324170050,62,0x7005f003c064c0ca819000a600bc0138137006204a409781da00bc009407a814802be042402700a5001e046002800f3024a003407f8116039e0220037810e009a047c0e181c4038a02740ea0182030a005c0e10167030207580dd81d9037805980b400f0030605040e9812702c803d007301d8⟩, ⟨0xd4d03841920b8,43,0x4dc0ab013201a8036806d80d903b607640de016602d005040ac80f003a6071c08a80a5001e04600e7810e013a01400798088030401340ec012702c8070c0e201c500de04940c1811f03a8005c07a00e6⟩, ⟨0x6a681c20b8,30,0x66004a019c032c0ee00ff022c073c027004d03b0022008701d4030a074c04e81c303880714037812702be059007a00e6024a06080c1811f⟩, ⟨0xd4d03981c2018,25,0x1a2013606600cd019900ea027005280a0017a05440a80152008c010c037816401e8039809281820306047c05981dd⟩, ⟨0x6a681cc0e1,33,0x165014a02c003c00a60230041005600a9034c066c044010e03220648056804e00a00778079806f02c803d009281c6039003c80c1018301cc047c05981dd⟩, ⟨0x6a681c2018,41,0xa200ca043003600a7015e028c07b00ae00be065c0d201940330066403a800a0138029405000bd011004380a8815002a40118021806f02c8005c07a00e6024a06080c1811f0166077408481df⟩, ⟨0x35340e1,29,0xaa009806980cd8088021c06440c70192015a013802801e00212077c05981dd0240047c0e301c801e40608092818300de03cc07a00e6⟩, ⟨0x1e00c905402040c2041,3,0x3bc06180c2⟩, ⟨0xd4d07002000b80568100072018,18,0x52807402b002800ab016a017602e005d01e100dc011c0218045038607100e280bd⟩, ⟨0x37afac6d4d03e01cc0d606a03241600ad050022010e08103881a405200c,24,0x280050c06d001400b80354073802201c40384085008401be04640e201c500bc03980f08024033e068400b010b⟩, ⟨0x1f00f007301e00e0066,3,0x40407b8111⟩, ⟨0x37afa9a0db03e01e00e606b03501920b8054021c1020780330160060018,51,0x14c014801001c00470021011b029e04d8081006d014a0374030006203c8047807101c701d803a0074801801be04640f2805e03c200900370045038607100e28196034005a40a3816f017a0788073013b00d0010c0020016011807040b20047⟩, ⟨0x1bd7d4d01600ae0550268090010006,9,0x5100100158001005d00bc03980f081a1⟩, ⟨0x37afa9a07c03c01cc0d606a03241600ad050021c0f00690338160052024,15,0x35c0bf017f01b0079c07100e103920414088808a010a042c0120016⟩, ⟨0xdebea681e00e606482e015008704081e0072018,43,0x5580a68139029c00e809b006b00da0294030006203d007980a980e4007a00c801f0068008a01cc03701c3038807140cb008c028e010c0b780bd036606d00d601b803c60788073012502d207040b20047⟩, ⟨0x6f5f5340f007303241700a804081e0072018,11,0x3ac08180ee01da04a008401e9038607100e280e6⟩, ⟨0x1bd7d856a682000f907903a81cc0d805c02d415008702480e406c018,40,0x19003240680038014801b40bb0060030c042c0ae01be02b400f0019004500e606580cf013b025801a00110004002c02300e08164008e009003701c303880714067005e01cc04d80528043⟩, ⟨0xdebea681e00e605c02a010e0810248104072018,43,0x144004001f0000079c00880e201c205540aa00e403d6048405000a1023002fc060007700ec031005f00c301840178012007300dc070c0e201c50314049406700e600d0010c0020016011807040b20047⟩, ⟨0xdebea684440a804c821c0e205802480c005a029,22,0x9b012a00da02940648060011c01e803f8196033c04b003400220008005801201c4038a033802f00e6⟩, ⟨0x1bd7d4d08b43680f007303041700ad04381e00e0069024809003000c,24,0x13c05880b8816a005c028000000010022038401f80f801ee020003f007d004801b80e181c4038a011c0218016⟩, ⟨0x6f5f5340f007302e015008704081e0072018,45,0x12b026c032403680a50190018004701ee03da039001901ac036206d80dc01b503c602f40f60022000801a0096001600bc0090021807300dc070c0e201c5032c06780460169038205900238125019c032c0f500e6⟩, ⟨0x1bd7d636a682000b805402180f006a02c0124080018,31,0x2dc05c80a501f8036003100120026002c00a80c8018c01780f08045032c067804601690382059002380ce01cc0224093006e038607100e280bd⟩, ⟨0x1bd7d4d03dc1e00b805402181020780388124072018,27,0x27c03a00e10148033c06801f0038e0204075006e0086068c0768160017a030407301690382011c093012502c8070c0e201c5⟩, ⟨0x6f5f5340f707803981700a804081e0072018,29,0x6201480198068810301fa043408b81f1032c067804601c102c8011c06581ea021004a007680e602c2022409301ef00dc070c0e201c5⟩, ⟨0x37afa9a07803981700a804081e0072018,35,0x20408681f000f80554072017302ea07c80b181be037a06e40db81e301da04a0060812603de032c0f5012501cc01b80e181c4038a010c0cf01a302d207040b20047⟩, ⟨0x37afb0bd4d08b045222110007e01e00e606c03241800b8054021c100069033019003000f,46,0xc7000e05b00b5801d02f202d00ba002b02c405c40a3017201f601900120045032c05a40c5014700d0001000b01ba00b0016402f00e603c204d80528070017a067003701c30388071404601c102c8011c021810b⟩, ⟨0x6f5f53422c11488844001f807803981b00c906002e015008e04382000f0069033019003000f,38,0x4181800130051801080f9019403bc0e381f40216009002281960314034c0a38004002c06e8050805800bc039809b00a500e002f40ce006e038607100e2808c038205900238043⟩, ⟨0xdebea6845822911088003f00f007303601920c005c02a010e08003c01c4060018,40,0x106060004880920054018004780de03ea04d804300a5014201c002c00bd008a06580ce018a00d0010c00c00720346008806f802400dc070c0e201c50008005804601c102c8011c02f00e6⟩, ⟨0xd8588842020e606081e00cc064,3,0x5f407d00fb⟩, ⟨0xdebea684462210e404041cc0d8064830415008704001e00e206903200c0052018,41,0xe5029604d40ab805200a6014404b00d50040008407c80ca01de071c0fb80850216078402281c3034205a40698147008604ec08d002201be00900e201c50008005804601c102c8011c02f00e6⟩, ⟨0x1bd7d4d03c01cc0d806482e015008703c01c4072018,50,0xb70095012c01b4015010f014a018006f008e03f0078c06281f6037c06fc0db01af037406b00d681aa035606a4019019602d2051c0340043003001c80f981a300e6008806f802400dc070c0e201c50008005804601c102c8011c02f00e6⟩, ⟨0xdebea681e00e606482e015008703c01c4072018,23,0x24004380fa039603700a981f900e4037c073004300e601b80e181c4038a06840d1808c0382059002381f3⟩, ⟨0xdebec2f5342580fc03c81e00e807303601920c005c023810e08003c01c003000f,42,0x4181800126026004c80b4024805d0015811002e20514089011d022807280e48045032c05a40c50147022e01640f080a100b001780730136014a01c005e819c00dc070c0e201c5011807040238043⟩, ⟨0xdebea683f01c807903c01d00e606c03241800b8054021c1000780380140060018,38,0x418180013005180108111019403bc0e381fb003600880120045032c0628069814700080058050805800bc039809b00a500e002f40ce006e038607100e2808c038205900238043⟩]
def os : List (Nat × Nat) := [(460,0x35340e60708324170018), (461,0x35340e607082e00cc018), (462,0x1a9a0730384170018), (463,0xd4d03840e206a03400e0060019), (464,0x6a681cc0e106b8324170050), (465,0x6a681c2068033815c070019), (466,0x1a9a07303841920b8), (467,0xd4d03981c20b8), (468,0xdebea681c20b8), (469,0x1a9a0708324170018), (470,0x22c080839c1c20c1), (471,0x1a9a10a8384170018), (472,0xd4d0384170018), (473,0x35342310708318162019), (474,0x35340e106002e011e050), (475,0x1a9a0708324170050), (476,0xd4d03841920b8), (477,0x6a681c20b8), (478,0xd4d03981c2018), (479,0x6a681cc0e1), (480,0x6a681c2018), (481,0x35340e1), (482,0x1e00c905402040c2041), (483,0xd4d07002000b80568100072018), (484,0x37afac6d4d03e01cc0d606a03241600ad050022010e08103881a405200c), (485,0x1f00f007301e00e0066), (486,0x37afa9a0db03e01e00e606b03501920b8054021c1020780330160060018), (487,0x1bd7d4d01600ae0550268090010006), (488,0x37afa9a07c03c01cc0d606a03241600ad050021c0f00690338160052024), (489,0xdebea681e00e606482e015008704081e0072018), (490,0x6f5f5340f007303241700a804081e0072018), (491,0x1bd7d856a682000f907903a81cc0d805c02d415008702480e406c018), (492,0xdebea681e00e605c02a010e0810248104072018), (493,0xdebea684440a804c821c0e205802480c005a029), (494,0x1bd7d4d08b43680f007303041700ad04381e00e0069024809003000c), (495,0x6f5f5340f007302e015008704081e0072018), (496,0x1bd7d636a682000b805402180f006a02c0124080018), (497,0x1bd7d4d03dc1e00b805402181020780388124072018), (498,0x6f5f5340f707803981700a804081e0072018), (499,0x37afa9a07803981700a804081e0072018), (500,0x37afb0bd4d08b045222110007e01e00e606c03241800b8054021c100069033019003000f), (501,0x6f5f53422c11488844001f807803981b00c906002e015008e04382000f0069033019003000f), (502,0xdebea6845822911088003f00f007303601920c005c02a010e08003c01c4060018), (503,0xd8588842020e606081e00cc064), (504,0xdebea684462210e404041cc0d8064830415008704001e00e206903200c0052018), (505,0x1bd7d4d03c01cc0d806482e015008703c01c4072018), (506,0xdebea681e00e606482e015008703c01c4072018), (507,0xdebec2f5342580fc03c81e00e807303601920c005c023810e08003c01c003000f), (508,0xdebea683f01c807903c01d00e606c03241800b8054021c1000780380140060018)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 460 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<8 then (if page<4 then (if page<2 then (if page<1 then 0x1c88e2c7103841bd8ddc6e636f1b70d986ca3571a60c4c6142d716a0b484ae244118087c42e20e0f507a42fa1700a5850827212a094049824811c08c045c22c10f08684301f00e006d833c19c0c905e82d815c0ad051828413806a034015009e04e02580a003a00c else 0x3a41d14e867403991cc4e5e7083789b88dc06dd3699b40d926a13491a40cc465932698a4c5061d30b1838be65df2eb9754b9e5c42e116dcafe57c2b2958ca885342931488a1e50628113c09884b6252123c8d245d22d90f88624121e58f287903c01df0ebc734397) else (if page<3 then 0x55e2add550a8d5442a1d4d4a5751f28253f49eb4f527a53ca9c04dfa6f936c9b34d926a53509914c1a6052e296a4a8a525270937493242919e8c445c22b514a89c44d226511087643221850c08304141ff4fcc7e13ef9e24f0877d3bb9dbced67663ab1d44ea074b else 0x740b9f1cf0e72734397dcbae5872ab929c8ae44721b909c82e3f71bb8b9c40e0f7073831c12e086fcb7e1aead6469eb4dda42d01672333998ecc2652328d880c38600aff17f2bcb5e12e5571ab8a5c32df96f2b775b42d49696b37599ac395feac5561ab09580abd)) else (if page<6 then (if page<5 then 0x87ec3c21dd0ed872c3121750b585942be1590ab85542a613b099843c21a0ef06f82bc15609d04681fc0f603d01780b40320110017f83f69fa6fca7e3bee5f60fa47d1be85f40f987a43c21e08f0077e3ba9dc0ed3768bb01d6eeb5759bac9d5ce9d74e3a65d28e83 else 0xa5f52568f7479a3c51c28db46ba26512e893446a1c508e8393ff9fe4fa67d13d09e4cf227893aa9d3ce8a7133809bd4d4664f31b98c4c5661f30c985cbf25ef2d1967ca9654329f94e49f24f727a919c8c24211dc8e046fe3471708b745a22ab14a89dc46e227111) else (if page<7 then 0xb86dc32dd76b5b5a5aced476a2b50da82d3f69eb46da2ed11680b3fd9becc3660b2fd97acbb65cb26d932c9764ab1ed8eac4f612afed7c6bdf5deaee576ebb55d8adf56a2b4b5a4acfd656b27592ac8d63eb1b577abb55baab9545aa0d4d2a6352fa95d4929ed4bf else 0xb955ca6e51724b91dc8ae4171fb8f5c62e2370f))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg384 : ∀ k : Fin 64, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 5934 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg448 : ∀ k : Fin 12, 0 ≤ seedRef (448+k.val) ∧ seedRef (448+k.val) < 5934 ∧ seedMask (448+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (448+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 460) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5934 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5934) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (i-0) := by
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5934, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
  have v := h (seedRef i) (by omega)
  rw [origin0Lift (seedRef i) lo hi, ← eq] at v
  unfold seedMask at v
  rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
  exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 49 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 49, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State1]
  by_cases h : i<5934
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5934 < 49 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5934) hj
    change Sat f (wantedMask (i-5934))
    rw [q]
    exact outGood f good _ hj
