import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x6f5c08802400a0030010006, 0x2a812408a006, 0x13c01e007, 0x1b806402e007, 0x33812408e007, 0x6f5c13008602300e006a026010005801c008, 0x32009, 0x11a00d, 0xa703380dc05e028013c08c00e, 0xfc03e00f, 0x460130038010006402c014, 0x1a8074032015, 0x2c8154032015, 0x1a80cc04a015, 0x4d807c03801b80c804c016, 0x4d80ec03801b80c804c016, 0xd603f41d80ad0508264058018, 0xff07c83a01b00d505c02d41600a90520264068018, 0xc80508264090018, 0x4b80f907403941c20d006002e01600a204402180c0018, 0x1f106802e01600a2050022010c018, 0x1c906c03401600a2050022010c018, 0x7c83a01ca0e106802e016a0b0051022010c018, 0x26010c018, 0x6601b00a004c824c110018, 0x6601b00b804c824c110018, 0xcc03601700a004c8250110018, 0x384142018, 0x492018, 0xa0030010004101e00a4040019, 0x218042019, 0x2080e4052019, 0x4901180308154070019, 0x1bd607f83e41d00e506c03001700a104301f4082019, 0x308164092019, 0x3c8164092019, 0x3081640aa019, 0x3c81640aa019, 0x3c81640ae019, 0x3c81840b2019, 0x920132019, 0x21803c01c, 0x2800c0043020008203801b80d4052020, 0xa0030010007d02080d4052020, 0x50018007f02080f0070020, 0x490140060021810007f0300104070020, 0xd8583a41800a90430104070020, 0x1af4d6384601f20d90648218070020, 0x25c124050018008003e8180082020, 0x218082021, 0x2180c2021, 0x9401e40ce03501800a404c024, 0x4a00e206701c00dc052024, 0x5a81d406a025, 0x248060018007a025, 0x3380dc052027, 0x14e027, 0x4b2028, 0x15005c0100071033814005e029, 0x1bd712e03001300860300160060029, 0x5001c207f030810406e029, 0x4b80c00300104072029, 0x6f5f5900ce066028810c0680338124082029, 0xbc02000f207603a01a0082029, 0x290067030815c092029, 0x34819c092029, 0x1bd6d8581a4092029, 0x6c2f47e0e006401a40c0029, 0x3881a40ce029, 0x1bd6d8583c00d2029, 0x1b670f803e41e40f10760340152029, 0x6b01d80ad055029011802c, 0x8841d80ae056829011802c, 0xd0a679c3580ec05e029011802c, 0xd0a679c15802c, 0xd0a679c16202c, 0x4ba02c, 0xd0a679c15c02e, 0x82031, 0xd20684c168034, 0x4ca034, 0x2300980430160070035, 0x1a9cd1f850018008604001fc070035, 0xd20684c16c036, 0x6f5c1e00c805c01c00ce038, 0x4b82480700300082039, 0x5482180f2039, 0x172039, 0xdeb6c2c1720a904301f808203d, 0x17a03d, 0x68fc1d40e006001a80c0040, 0x26412e09200c0040, 0xdb3030010c040, 0x600284132040, 0xd4e68fc180040, 0xdeb68fc180040, 0x15005c00fe071034019c0a0041, 0x4081c40c2041, 0x36ca0f004081c80c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x1b0b05182040c2041, 0x1b9307c02040c2041, 0xd7a82040c2041, 0x1bd6dc982040c2041, 0x1b6704081c80e2041, 0x4081f40e2041, 0x4081fc0e2041, 0x1b9307582040e2041, 0x1b9307c02040e2041, 0x1bd6dc982040e2041, 0x36160e607202040f2041, 0x1b0b07802040f2041, 0x4b80f904302040fa041, 0x6f5b7262a012e02e4102041, 0x1b0b0780380102041, 0x1b0b07c0380102041, 0xd7a8380102041, 0x1bd6dc983e0102041, 0x1bd605c826010c041, 0x36160e906002a410c041, 0x290068030812408c044, 0x2900710340160092044, 0x18a045, 0x29006802c0140092046, 0x33813c092047, 0x1dc0ce047, 0x18e047, 0x3617a3f07482a40e0048, 0x347e0c806002040e2048, 0x1a9c064028810c048, 0x1b66d4e032010c048, 0xdeb032010c048, 0xdeb83c019c071033813c09a049, 0x1c40a2049, 0x29007103381600ae049, 0x6a742900f106881a00b0049, 0x3c81840b2049, 0x5c01e008003881b80ce049, 0x192049, 0x1ac8d4d85c01a208003881a00ce04c, 0xdeb033010c04c, 0x6a7419804c, 0x5c01e008003f81c40ce04d, 0x5c01e008003e81c40d004d, 0xdeb033810c04e, 0xe703b81bc0d0067831811c04e, 0xd646a6c19c04e, 0x6a7419c04e, 0x5c01e008003881a00ce04f, 0x3f81bc0ce04f, 0x5c01e008003881b80d0050, 0x1c40c2051, 0xd7a6b1c1a8054, 0x3c81840b2055, 0xd7a6b1c1ac056, 0x3c81dc0b2057, 0x510218100058, 0x600218100058, 0x7082040c2059, 0xd6487e02000f907402e00c2059, 0x1b2059, 0x1be05f, 0x1b0b07e03800f8060, 0xdeb034410c060, 0xdeb038010c060, 0x25c12402e4132060, 0xf004001c20de06c0340140060, 0x4c825c05c82d4152060, 0x25c12402e416e060, 0x2a012e03e4172060, 0x26412e0920180060, 0x1b0b07303901c0060, 0xdeb6e4c2e00f003881b00d0061, 0xd7a82040e2061, 0x6c2c1e00c00510218102061, 0x1af507482a4102061, 0xd7a83c0102061, 0xd7a83e0102061, 0x9241c2061, 0x36160fe07801f80e0064, 0x6bd41c8064, 0xce065, 0x1ac8d4d85c01e80f007403941b00c906202b414808804001c40d0067, 0xd6067, 0x1dc0de067, 0x347e0f807801e00e0067, 0x1ac707803900e0067, 0xe6067, 0x1ce067, 0x7f03f01e40ea03f01f00e406a, 0x5082180fa06d, 0x1de06f, 0x6d941f80f207801f00e4070, 0x46010007903c41d00e607082b4144070, 0xf804001e20e506802b4152070, 0xdeb6c2c3e00f906802b4152070, 0x1af5d1f83a4152070, 0x1fa0f907883a01b00d506802e015a070, 0xf804001e20ec074038415a070, 0xf803fc1e20ec0740340160070, 0x2000f907a03c41d80e806c0340170070, 0x1ad07c83c81e20ec07503a01a0070, 0x36ca10107c83c81c2070, 0x1bd6d8584041c2070, 0xdb283c01d6070, 0x36ca0fe07e03c81e0070, 0xd8583cc1e0070, 0xd9cec2c1e0070, 0xdeb6cdc1e0070, 0x6e4f47e0b90548264102071, 0xd7a83e0102071, 0x1bd6dc983e0102071, 0x1d20b8054826410c071, 0xa801e2071, 0xdb381f80f8072, 0x1b9307c01f80f8078, 0xd1f83e0146078, 0x1b0b07c03981c8078, 0xde06e4c1f0078, 0x1b0b07303900fc07c, 0xdeb6e4c0fc07c, 0xde06e4c1f807c, 0xfe07d, 0x1fa07d, 0xdeb6e4c1fc07e, 0x1fe07f, 0xd7a83e01e0081, 0x202081, 0x11683401600a20500248110086, 0x45a0d806802e01600a20500264110086, 0x4620d806802e01600a20500264110086, 0x22d0510248114086, 0x37ada3f06002e4130086, 0x23107083601a00b805802a4132086, 0x6082dc152086, 0x6082e0152086, 0x38c0e606b032018e086, 0xdb303501a2086, 0x3724086, 0x12e08c41a00cd056828011c088, 0xd403a01700b00548298148088, 0xd403e41ca0b805682a414c088, 0x8003e41ca0d50680324170088, 0x1f80e404001f20e50708324170088, 0x11104001f20e50708324170088, 0x1bd6d8587201d00d80678334192088, 0x2a4132089, 0x970192089, 0x15608b, 0x14208d, 0x1a208d, 0x33c15e08f, 0x6a82d4132095, 0x492098, 0x384142099, 0x5b82a4146099, 0x6082a4146099, 0x7c82e4152099, 0x25c1240380172099, 0x708364192099, 0x7c83641ae099, 0x7c83841b2099, 0x1a20a1, 0x2e01520a3, 0x1ca0a3, 0x6f5b47e0a3, 0x35ea0a3, 0x8841e80ec07403941880a4, 0x8b02020fd07403941880a4, 0x7282b41520a5, 0x5b82bc1520a7, 0x4b20a8, 0x7e83941b00d5068032415a0a9, 0x7c82e416a0a9, 0x7c82e416e0a9, 0x10007c83d01b00d006483181700a9, 0x7c83041720a9, 0x3900e507083541920a9, 0x7e82f416a0ad, 0x11083b01d00e506a831016a0ad, 0x7883b41ca0ad, 0x7e83b41ca0ad, 0x4ca0b4, 0x4580f907a03c81d40e807083601700b5, 0x7a83941aa0b5, 0x7c83d41ca0b5, 0x2000fd07c83d01d80e806e03601780b8, 0xfc04001fe0f907403601ae0b8, 0xfc03f41f20e807283841b00b8, 0x7e01fe0f907a03a01b00b8, 0x13289701820b9, 0x26412e09201c00c0, 0x7283541920c5, 0x3841a20c9, 0x3c41a20c9, 0x3841a20cd, 0x3c41a20cd, 0x7e83841ba0cd, 0x3841a20cf, 0x3c41a20cf, 0x7f83841be0cf, 0x5401f007883ac1d00d0, 0x3c41c20d1, 0x7c83d41ca0d5, 0x7f83841be0d7, 0x1bd6dc984041f20e1, 0x1b66d8583a81cc0e4, 0xdeb6c2c1cc0e4, 0x1d60e5, 0x1e60e5, 0x7e83e41ea0e5, 0x6f5b6160eb, 0x36ce0eb, 0x5420f0, 0x8083fc1f20f1, 0x35ea0f3, 0x6f5b7260f3, 0xdeb6e4c1fc0fc, 0x37ae119, 0x41a129, 0x37ae129, 0x37ae137, 0x418141, 0x420141, 0x432141, 0x37ae141, 0x41a149, 0x37ae149, 0x37ae14f, 0x422171, 0x430171, 0x41a179, 0x440199, 0x45a199, 0x462199, 0x4521a9, 0x4581a9, 0x4461ad, 0x4581ad, 0x4621ad, 0x4601c7, 0x4601c9, 0x4601cf, 0x4461dd, 0x4461e1, 0x45a1e1, 0x4581f1, 0x4601f1, 0x4401f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x9704b0248, 0xa844b8248, 0xa804b8258, 0x34259e7, 0x347da13, 0x3535a3f, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x3671af5, 0x36cdaf5, 0x3781af5, 0x366db0b, 0x36c9b0b, 0x37adb67, 0x37adbc1, 0x1a41, 0x1a15, 0xf10640300090040, 0x9401c40ce03801b80d4052006, 0x1b0b07801a4092029, 0x6c2c1800a304301e40c2019, 0x679810c067, 0x6082a4132086, 0x4b810007c83601920c105802b4144086, 0x1c008604081c80e2041, 0xe0043019c058019, 0x36ce10007c83a01c20d005c02c01440a004c822010c060, 0x1af5043019c058019, 0x6082d4152086, 0x7c83c41d00e607082e01600ad04c822010c070, 0x6f581c20d9051026410c041, 0x37adaf412e04001fe0f907403841a00c0051026410c0800338180082019, 0xf1043019c058019, 0x6f5c1b00d706a828813208603c01c40ce06002480e0058019, 0xdeb83201440860338164058019, 0x1bd705102180e206702c80e0058019, 0x25907403841b00d70678324144086, 0x1bd705102180ce05902880e0058019, 0x6f5f5e9a3f12e03c01ac0c905802b41440700338164070019, 0xdebea7342625c07803841b00d706a832415a0700338180070020, 0xf0077035810007c83941c20de06c03501920c005682900c002c]
def ts : List Step := [⟨0x1bd706b8338192086038019c0c005902800e0058019,71,0xd80000002000e03f803d8008009203a8086007f00b205800ae8114005802580908137023402d006701310144062c0ac815802a4017807a80ec019602a805d000c004a02640c500b602de012c003001e02d005180a480a1024c05f007c00cf010005a4045810e0176059c08801630274060c026004a012605980b2816402f005a80bf0173⟩, ⟨0xdeb828810c06702c80e0058019,53,0x4f0056017808900c102f403cc08880cb013202e804f8020004e02cc0c601870312062004000bb019e061805e016f02d2059c0b3016502c8012c0250178003c05a00b5017e007204400b1813a030604fc0a300a1011604980be00f8030a01300b90173⟩, ⟨0x6a7347e0a904300e4052019,4,0xbc03b000f8057⟩, ⟨0xd1f87e039010007803841920b804401e00e0067,5,0xf4017402ec0b38166⟩, ⟨0x7803841920b8058028813208804302040ce041,22,0x6e00f400d401ac036818f02c005580738126020803bc05e80e400e005a40b3816602ca05900bc00ff⟩, ⟨0xdeb83001700a2043019c058019,44,0x202640020184020c01f004d806d010c01e8043817600a802080c800ef009605f00a4007001ee00ec027005e015e05a40b38166013a06340c7016802d405f80b2816402f000e408801630274060c0260173⟩, ⟨0x6f5c1800a2043019c058019,28,0x17403480550191007601c002700af00bc03bc0b4816702cc02740c6818e022000e40b1813a030601300b4016a02fc05940b20178⟩, ⟨0x37ae0a2043019c058019,21,0x4f00a205fc0bc8192031a0638088003902c604e80c1804c02d005a80bf016502c805e009f8172⟩, ⟨0xd1f89704900b7054828c10c019,9,0x17701b203ac054811302d2059c0b30108⟩, ⟨0x37ae09804301c40ce03801b80d4052019,18,0x2807e001200380078029001a002c005000302ea001800f013f028400dc01a0141⟩, ⟨0x684c4b80a90518218068019,13,0xd902ee04480bf80a8009e01400b4816702cc05940840172⟩, ⟨0x6f5c4b80a9051826010c07103380e0052019,9,0x530328065407f0165032c05900bc0172⟩, ⟨0x1bd7043019c058019,31,0xa8029805e01a404000808197032c02ec084010903260518077816702cc00780c701100072058c09d0183009805a00b5017e02ca05900bc0172⟩, ⟨0x1bd6d7a6b1c4b20e8070836019e0a204301e40b2019,5,0x1870108026c0118026⟩, ⟨0x1f2099043019c058019,42,0x908160027c03a80c100aa0264012c09a00bd014802cc014006e01a205b8077802e02d2059c0b3018e007200780c0805e02f204400b1813a030601300b4016a02fc04280cc016502c805e00be0173⟩, ⟨0x99043019c058019,58,0xe8058028a03a8071014b02ac04f804a81160222024404200990332008c01280db033402740c0802e00dc029002f00b302f200a0077804b009400780be018e022005a00b5017e02e2042809a00bd01a205b8022819802d2059c0b3016502c805e001c81630274060c0260173⟩, ⟨0x18008603c819c058019,52,0x28a052c01580de012a01400888091014802ac04200990332009c0118025009405f00b88134017a011407f019b005c0638088003902c604e8026001e01420274037005e02d005a80bf00d102dc05a40b38166030603bc085019802ca05900bc0173⟩, ⟨0x6f584b824807e03e41e00e807083001700860338180082019,40,0x12a02440a5012d0288029c018002101bc04f800f0171008a00e40b1813a026402900ad011c023c04d005e8138023602ac09e80a1013a01b8068816e02d2059c0b300ef021405940b20178⟩, ⟨0x1800860338180058019,54,0x47814a011a0510095002d023e037408b811a01c0067408f011b0156012809a00bd01fc03a40cd802e031c044001c81630274013000f00a1013a01b802f016802d405f8068816e02d2059c0b30183021405940b201780264036c0ce0171033005f00778173⟩, ⟨0xc0043019c058019,36,0x1e603e0093009901080090011019e0264036c0ce009d00dc03a402f00ef009805f00b4016a02fc05c40850134017a03440cc016e02d2059c0b3016502c805e00c1819b⟩, ⟨0x43019c058019,29,0x27013a016c06d80d400ee045409180ec033e03f80cd80d1021405c40cc011002c604e80c180ef02dc05a40b3816602ca05900bc004c⟩, ⟨0x1ca0e106c03541920b0054828810c018,6,0xa8116024c006c07b8017⟩, ⟨0xdeb0218100079038819c0c202c,52,0x1ba00ac0290145029602dc08e811b00a004900d081250132021004d008900ac03bc02580f7021c04d005e804a006201e002f81790220005c0b4816702cc05a00b5016d02e2028404e810a02ca05900bc00d602c4011001c8161003806800260173⟩, ⟨0x1bd6d1f850018008604000e006a029,10,0x6e802b00a403bc018805f02d005a80b68171⟩, ⟨0xdeb038010c080038819c0c202c,59,0x3c00b0008c011a03f00910090009a02fc07080dd012200e80568060012a05280a201a3023c046c02800550248012807b8134017a01e002f817902d2059c0b3016a02da028404e810a02ca05900bc00d602c4011001c80980204036c0d100ef02e204400b0801c0098005c0d00173⟩, ⟨0x37ac17007c838410c080038819c0a002c,53,0xed0240024807b016002ae055404680ea002a03f0048012d0256013406000e101ba024401d009700c0025405e804b01ee01e002f817902d2059c0b300a1013a04280b2816402f003580b100440072040808801610038013000b801b034004c80778173⟩, ⟨0x37ada130a003e41ca0e105802a414808604001f4052018,24,0x1dc0058008804f01c200ac06f80ef01ee05c0018807800be05e40b4816702cc028404e810a02ca040800b8172⟩, ⟨0x6f5810c080038819c0c202c,54,0x24010f01f603c8073015002be05780ae80530242046801e00de01ba06980a2814b034a006c0d2010201b6068804c00ef009600e407b8171021c04d005e804a00f0017c0bc811002c200700260017034005a40b3816601420274085016502c805e00b90173⟩, ⟨0x6f581c20d804301c00ce02c,36,0x3003940a7815b0184031c09780cc0036012c07b813d01de042803c005f02f204400b0801c0098005c0d0011901a205b8025013402d2059c0b3016502c805e005e8173⟩, ⟨0xdeb6b1c1d00e506802e01600ad054828814008603801840b2018,24,0x24a0264042010d0134022409f00db0190030c06200e6002803bc07b801702da05c408700a1023203440b70169⟩, ⟨0x37adb9311603c41d80e806802c015a0a104c81c0058018,5,0x13e019000400ad8153⟩, ⟨0x6f5b58e0e807283401700b0056828810c0700308164058018,36,0x2220264042013e0134022406400db02b803280aa004701f203a000c814e035403e80d480f7002e04e009e80ef02da05c4087011002c2007002600a1023203440b70169⟩, ⟨0x37ac086040019c0c202c,58,0x3d811800f20534021007d0034020804880fd024e04b007701070356051c0a181a30236014002a8124020606a008c80d1034e05b8025804a007203dc0b80134017a01e002f81790220058400e004c002e06800b4816702cc05a00b5016d02e2028404e810a02ca05900bc0173⟩, ⟨0x1bd604302000ce02c,66,0x4201870114026c05c809c007e00d40488033012a00e00a5014c028003c40a2014302a2036c0d1804401ac0398009811b00a006a000d803d014c029005580a50358028404e80ef0096058801c80f7021405b40b8810e026802f4025004e00f0017c0bc811002c200700260017034005a40b3816602ca05900bc0173⟩, ⟨0xdeb02180ce02c,30,0x980a4014a01c803b0068035a01e002f8134021403bc05e816902ce05980b28164009605e00b1017901ee04400b0801c0098005c0d00173⟩, ⟨0x1d00e5070834010c081033818008202c,28,0xe002e8061806d0028004c00d80ef02d2059c0b3016502c8012c025017802f203dc0720108014c005c0880161003806800260173⟩, ⟨0xe8072834010c081033818008202c,33,0xa30020005003880ca0186046403a007302f606bc09b0135017805a40b3816602ca0590025804a02f003dc0720108014c005c0880161003806800260173⟩, ⟨0x74034010c081033818008202c,33,0x6c019a04b8099817d0028036800d806f015806c007780bd02de05a40b3816602ca0590025817802c403dc0720108014c005c0880161003806800260173⟩, ⟨0x3a01a0086040819c0c002c,33,0xc301c6034c00980b500b405a800a013902d0017402e005e036202d805c016502c8012c025017802f203dc0720108014c005c0880161003806800260173⟩, ⟨0x34410c081033818008002c,31,0x214047009401020340094012b024c04bc0b5805a02d404e40b4005c00bc02e00b4816702cc05940b2017802f204400b0801c0098005c0d001ae⟩, ⟨0xe106882e010c081033810407002c,25,0x16a007c05b0040806900880150094012b024c04bc05e016502c805e001c8179002e06b8084011002c200700d0004c⟩, ⟨0x1a2086040819c0c002c,30,0x1f0082008605a0093812c025205a80398075036800f40d9816902ce05980b2816402f000e40bc81ae0210029800b811002c200700d0004c⟩, ⟨0x86040819c0c002c,22,0xb4005e02d401e006280d5036406d4053016902ce05980b2816402f005e408801610038013000b81a0⟩, ⟨0x68fc1d20c00548218102061,8,0x2d005a802f00b000f005a40b38166⟩, ⟨0x1b6707c83c81e20ec06802c01520a20500218052018,5,0x46002803dc0810017⟩, ⟨0x86040819c08002c,53,0x10c02ba01ec05000790110010403e81740128049c09601b8023c046c09201800204046408700ae016202c805a813c021605a80b4005d00b8017805b00bd0096012801c80f7029006b807201b7036c05e400b811002c200700d0004c02ca05900bc0173⟩, ⟨0xd104302040ce02c,30,0x1f00410106049c09601290072058400e01a0009806b8032806202de05a40b3816602ca05900bc00d700c6019005e016802d4019c0dc81b6⟩, ⟨0x4302040ce02c,54,0x200012013600bc08280140192030c0dd011e02360154092011903000370081006300c80198030806200ce01940dc81b7006406d807200ef017802f40b7816902ce05980b28164009601280bc003902f203dc08801610038013000b81a0027e05200d70173⟩, ⟨0xd4e03e41e40f107283541a00b8043019c08202c,43,0xac05f005200a004ec02a8124019203180c00130017002f005e804b007203dc0a301ae014202780dd803100f005e40880161002e05a40b3816602ca059006b0162003806800260135023201280bc0173⟩, ⟨0xd4e68fc4b82480a003e01c00c004302000f0041,10,0x6c002b00a4014002a812401de00e40b08031⟩]
def os : List (Nat × Nat) := [(396,0x1bd706b8338192086038019c0c005902800e0058019), (397,0xdeb828810c06702c80e0058019), (398,0x6a7347e0a904300e4052019), (399,0xd1f87e039010007803841920b804401e00e0067), (400,0x7803841920b8058028813208804302040ce041), (401,0xdeb83001700a2043019c058019), (402,0x6f5c1800a2043019c058019), (403,0x37ae0a2043019c058019), (404,0xd1f89704900b7054828c10c019), (405,0x37ae09804301c40ce03801b80d4052019), (406,0x684c4b80a90518218068019), (407,0x6f5c4b80a9051826010c07103380e0052019), (408,0x1bd7043019c058019), (409,0x1bd6d7a6b1c4b20e8070836019e0a204301e40b2019), (410,0x1f2099043019c058019), (411,0x99043019c058019), (412,0x18008603c819c058019), (413,0x6f584b824807e03e41e00e807083001700860338180082019), (414,0x1800860338180058019), (415,0xc0043019c058019), (416,0x43019c058019), (417,0x1ca0e106c03541920b0054828810c018), (418,0xdeb0218100079038819c0c202c), (419,0x1bd6d1f850018008604000e006a029), (420,0xdeb038010c080038819c0c202c), (421,0x37ac17007c838410c080038819c0a002c), (422,0x37ada130a003e41ca0e105802a414808604001f4052018), (423,0x6f5810c080038819c0c202c), (424,0x6f581c20d804301c00ce02c), (425,0xdeb6b1c1d00e506802e01600ad054828814008603801840b2018), (426,0x37adb9311603c41d80e806802c015a0a104c81c0058018), (427,0x6f5b58e0e807283401700b0056828810c0700308164058018), (428,0x37ac086040019c0c202c), (429,0x1bd604302000ce02c), (430,0xdeb02180ce02c), (431,0x1d00e5070834010c081033818008202c), (432,0xe8072834010c081033818008202c), (433,0x74034010c081033818008202c), (434,0x3a01a0086040819c0c002c), (435,0x34410c081033818008002c), (436,0xe106882e010c081033810407002c), (437,0x1a2086040819c0c002c), (438,0x86040819c0c002c), (439,0x68fc1d20c00548218102061), (440,0x1b6707c83c81e20ec06802c01520a20500218052018), (441,0x86040819c08002c), (442,0xd104302040ce02c), (443,0x4302040ce02c), (444,0xd4e03e41e40f107283541a00b8043019c08202c), (445,0xd4e68fc4b82480a003e01c00c004302000f0041)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 396 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x33799a4ca463630f9868be45a72c41598ac85292911444a0a4d8267930c9844ba24a92507fa3fa1ed8f587a43d11e10f0076e39f1b50d4067c31818a8bc85dc2ed15b0ad05662b21548a7c51e286122891044421910806f431417c0ad038416e0860340188084006 else (if page<2 then 0x5602afd55caa555129d54d0a53529294549aa4c5252921480a3e51ea8d9468a31515a8a9450a25512288d43ca1b50d285d42ca0b4ff27f53809b04ce26312ca95b4a5a5092669174632249120888442a010fa27123881c34df86f937a9b28d806a934f9a1cd0467c else 0x771bb09d42e9e74e3a61d2ee94746b9a9ccce5b711b845c20e0c70437e9bd4dd36e4b71db8adc26dab62dae2d6f6b6b509a60d22690b449a22d0367eb3b99cac9b63e31698b0c4b62530fd832bed5f42f356fab745a72ce5642b1e588ac095d4ade56eab6d5acad5)) else (if page<5 then (if page<4 then 0x951ca524631f48e646d63271818bb45aa2bb15c8ad454a29314082f415a0a904b82540ee06f02d811408604101f80f406202d012808403a01b0067febfbdfc4fd87debef1f52fa77d33e7df24f907c6be31f16f887c3bdf1ebcf517a33cede6ef2e7963c99de6ef0 else 0xb0c5812bfd5fcaf9d7c2bd15e7ade56eeb715b2ad856bab0b57cab3d586abb55aaacd542a9954ba96d4b29f14d0a55d27e92f494a44d1ce8df466a3050ca863422a0f4ffa7dd3ea9f44f867b53d69dece567173869bc4dda6dd36099e4b7e5bd2d89684af25532a8) else (if page<6 then 0xde3eeef769b95dbb6dd769bb4ad99e84b3719b4c1b60d6fd97ebbf3df9afcb7e4bf1df86fc17dfbef5f6afb17d6be55f16f897bdbde5eeef737acbd5de52f25786bb6dd6eeab71eb8edc6ee23710b815c06dfd6e6b6adb4ed2367eb3d59aecd5668b33d94ec57627 else 0xe08f04381dc0de05f02b7fdbfbdfb6f777a9bcb))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 50, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6125 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 370) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6125 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6125) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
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
theorem origin2Pg370 : ∀ k : Fin 2, 6172 ≤ seedRef (370+k.val) ∧ seedRef (370+k.val) < 6226 ∧ seedMask (370+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (370+k.val)-6172) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 370 ≤ i) (hi : i < 372) : 6172 ≤ seedRef (i) ∧ seedRef (i) < 6226 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6172) := by
  have h := origin2Pg370 ⟨i-370,by omega⟩
  rw [show 370+(i-370)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6172 ≤ i) (hi : i < 6226) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-6172) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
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
theorem origin8Pg372 : ∀ k : Fin 2, 6560 ≤ seedRef (372+k.val) ∧ seedRef (372+k.val) < 6619 ∧ seedMask (372+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (372+k.val)-6560) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 372 ≤ i) (hi : i < 374) : 6560 ≤ seedRef (i) ∧ seedRef (i) < 6619 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-6560) := by
  have h := origin8Pg372 ⟨i-372,by omega⟩
  rw [show 372+(i-372)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6560 ≤ i) (hi : i < 6619) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (i-6560) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 6560+(i-6560)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt8 (i-6560) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg374 : ∀ k : Fin 1, 6673 ≤ seedRef (374+k.val) ∧ seedRef (374+k.val) < 6732 ∧ seedMask (374+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (374+k.val)-6673) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 374 ≤ i) (hi : i < 375) : 6673 ≤ seedRef (i) ∧ seedRef (i) < 6732 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (i)-6673) := by
  have h := origin10Pg374 ⟨i-374,by omega⟩
  rw [show 374+(i-374)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 6673 ≤ i) (hi : i < 6732) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10) (i-6673) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 6673+(i-6673)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt10 (i-6673) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg375 : ∀ k : Fin 3, 6961 ≤ seedRef (375+k.val) ∧ seedRef (375+k.val) < 7025 ∧ seedMask (375+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh15) (seedRef (375+k.val)-6961) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 375 ≤ i) (hi : i < 378) : 6961 ≤ seedRef (i) ∧ seedRef (i) < 7025 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh15) (seedRef (i)-6961) := by
  have h := origin15Pg375 ⟨i-375,by omega⟩
  rw [show 375+(i-375)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 6961 ≤ i) (hi : i < 7025) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh15) (i-6961) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  simpa only [show 6961+(i-6961)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt15 (i-6961) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Pg378 : ∀ k : Fin 3, 7025 ≤ seedRef (378+k.val) ∧ seedRef (378+k.val) < 7077 ∧ seedMask (378+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh16) (seedRef (378+k.val)-7025) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Eq (i : Nat) (hl : 378 ≤ i) (hi : i < 381) : 7025 ≤ seedRef (i) ∧ seedRef (i) < 7077 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh16) (seedRef (i)-7025) := by
  have h := origin16Pg378 ⟨i-378,by omega⟩
  rw [show 378+(i-378)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Lift (i : Nat) (hl : 7025 ≤ i) (hi : i < 7077) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh16) (i-7025) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  simpa only [show 7025+(i-7025)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt16 (i-7025) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Pg381 : ∀ k : Fin 5, 7077 ≤ seedRef (381+k.val) ∧ seedRef (381+k.val) < 7128 ∧ seedMask (381+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh17) (seedRef (381+k.val)-7077) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh17]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Eq (i : Nat) (hl : 381 ≤ i) (hi : i < 386) : 7077 ≤ seedRef (i) ∧ seedRef (i) < 7128 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh17) (seedRef (i)-7077) := by
  have h := origin17Pg381 ⟨i-381,by omega⟩
  rw [show 381+(i-381)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Lift (i : Nat) (hl : 7077 ≤ i) (hi : i < 7128) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh17) (i-7077) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited18 i (by omega)]
  simpa only [show 7077+(i-7077)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt17 (i-7077) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin18Pg386 : ∀ k : Fin 10, 7128 ≤ seedRef (386+k.val) ∧ seedRef (386+k.val) < 7186 ∧ seedMask (386+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh18) (seedRef (386+k.val)-7128) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh18]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin18Eq (i : Nat) (hl : 386 ≤ i) (hi : i < 396) : 7128 ≤ seedRef (i) ∧ seedRef (i) < 7186 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh18) (seedRef (i)-7128) := by
  have h := origin18Pg386 ⟨i-386,by omega⟩
  rw [show 386+(i-386)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin18Lift (i : Nat) (hl : 7128 ≤ i) (hi : i < 7186) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh18) (i-7128) := by
  simpa only [show 7128+(i-7128)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt18 (i-7128) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7186, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State18) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs375 : i < 375
  · by_cases hs372 : i < 372
    · by_cases hs370 : i < 370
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
    · by_cases hs374 : i < 374
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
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
    · by_cases hs378 : i < 378
      · obtain ⟨lo,hi,eq⟩ := origin15Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin15Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin16Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin16Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs386 : i < 386
      · obtain ⟨lo,hi,eq⟩ := origin17Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin17Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin18Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin18Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 50 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh19) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 50, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh19]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<50) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<50) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State19]
  by_cases h : i<7186
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7186 < 50 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7186) hj
    change Sat f (wantedMask (i-7186))
    rw [q]
    exact outGood f good _ hj
