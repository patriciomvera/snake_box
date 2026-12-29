import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x82408802400a0030010006, 0x6f5c08802400a0030010006, 0xdeb81540920350120030010006, 0x7401a006, 0xb401a006, 0x2a807402a006, 0x19805c0280132096044007402a006, 0x6c2b5340f106082f81700b5056826412c08e0440114080006, 0xf807303041780b805b829814009f044021c080006, 0x26812408a006, 0x2a812408a006, 0x32812408a006, 0x10e007, 0x6f5c0a00300100038018008, 0x8440a002f010007c018008, 0x6f5c0a002f010007c018008, 0xdeb8a804c82581240140098030010007c018008, 0xe004001840b804f018007c018008, 0x37ae25812402000c204101c007c018008, 0xdebe84811e0870280080018008, 0x6f5f3cc0c005682000a004101c00b4040008, 0xdebe7981e20c005681c40d204101c00b4040008, 0xd4d04a015008701c0098048008, 0x52009, 0x8240b803c010007402800c, 0x17c03e00f, 0x12a015, 0xd1f06601b008804380e4052018, 0x34240f006082d415a0a904f810005c018, 0xd4d06601b00b8050021c06c018, 0xc105e02dc15e09904a021c080018, 0x67981d00c105c02dc16a0ad0548280080018, 0x6c283300b80438164092018, 0x361410007c83c81d40e807002e01520a004001a00c2018, 0x10007883a01ca0d005c02c01520a6052028013209604702200e0018, 0x22311086601700b504c823c10e018, 0xcc02e016e0a004c825010e018, 0x6601aa0b804f826410e018, 0x11883601700b5050026410e018, 0x10007c83a01ca0d505c026410e018, 0x8b41f20d505c026410e018, 0xcf306601700a004b0250110018, 0xcc03541700a004c8258110018, 0x67981820bd05c02dc15a0a604c8258110018, 0x6a68130018, 0x6798142018, 0x492018, 0x6a6803c01c, 0x679813801c, 0x4900e0060010407a01d, 0x5801c0080030817809a01d, 0x3081740aa01d, 0x13a01d, 0xcf3028813c01e, 0x30817c0ae01f, 0x5402000d004101a80b4052020, 0x6f5c1800ad05402000d004101c00b4052020, 0x3c015008603401980c205001c00b4052020, 0x17105682a00d005001c00b4052020, 0x6a682800c004000f0070020, 0x50018008002080f8078020, 0xb003800f20710308170092020, 0xb003800c205e02c015409a020, 0xb0038010006102f01600a0020, 0x6a680c2021, 0x4a015006801800a404c024, 0xdeb6a681500860400104052024, 0x33cc12805401a0070024, 0x3280b4052025, 0x5480e4052025, 0x1a9a04c821c05a025, 0x1b80bc052027, 0x5480e4052027, 0x14e027, 0x6798170028, 0xcf3096028008002080dc05a029, 0x4a015006502480e005a029, 0x6a681800a804c821c10007203400e005a029, 0xdeb6c2c2e00f0040018405a029, 0x1bd6d4d02640e2064030816005e029, 0x2580b803c01000710328140060029, 0xe4062029, 0x960062029, 0x1c80dc06a029, 0x2080e406a029, 0x3c80e406a029, 0x6f5f5340c0040010406a029, 0x2080e406e029, 0x3c80e406e029, 0xdeb07002000f905c02800e60660320100072029, 0x3c8104072029, 0x3c81a4072029, 0x5481a4072029, 0x25c07001e4072029, 0x1bd60a403981c80580280124088029, 0x29007102c0124088029, 0x348194092029, 0x1bd607801a4092029, 0x3c81a40ca029, 0x3c81a40ce029, 0x28c0d2029, 0x1bd607c03c00d2029, 0x7482a414a029, 0x7482a414e029, 0x4ba02c, 0xcf3096028008002080e005e02d, 0x6a682800c003e818407002d, 0x6a682800c004001fc07002d, 0x5c01e008003881a009a02d, 0xa804c8258124013809802e, 0x4c825812401840a202e, 0x66417c0af056029811c02e, 0x684815c02e, 0x6a6815c02e, 0xa804c825812403c41a202e, 0x3881bc0ce02f, 0x1a3e07e03c81d40c105a82c81480a004e8264080034, 0x10107e82e016a0b0056828c118034, 0x11082f01700b605a8290128034, 0xda03d01780b805a8290128034, 0x6d01e60b805a82b4128034, 0x6a6b3cc25808003041700b7056828c132034, 0x1a9a0da03d01820b805902b4148034, 0x6a68168034, 0x4ca034, 0x6a6816c036, 0x25c1240380072037, 0x16e037, 0x5001800710308104078038, 0x679849012805402880ce038, 0x2f008003c81cc0d0038, 0xd1f06a01d00b00548290082039, 0x17e03f, 0x19e608003e01b00c105c02dc16a0a6050026410e040, 0x8003781820b704f826411c040, 0x3e01d20c105e02e016e0a9050027c12c040, 0x2480e004001c00c105c0274132040, 0xc105e02e016e0a3050027c132040, 0x33cc1c008003041700b705a8280132040, 0xd4d07002000b505682a4140040, 0x37adb0bcf307002000c105c02b4140040, 0x7001820be05e02e0140040, 0x7001fe0c105e02e0140040, 0x7002000c105f02e0140040, 0x4900e507002a414a040, 0x6a68180040, 0x26412e09201c0040, 0x4302000b0041, 0x4081c40c2041, 0x3e01cc0e404081e00c2041, 0x37ac0f804081e00c2041, 0x4081e40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x4302040c2041, 0x1b0b07802040c2041, 0x1bd607802040c2041, 0x1bd6dc982040c2041, 0x1bd607002040e2041, 0x960182041, 0x3e41e6041, 0x6a68190048, 0x1840a2049, 0x290068030815c0aa049, 0x3081640aa049, 0xb083c010007103381840b0049, 0x6b1819804c, 0x6b1839c0ee065032410e04e, 0x6c2819c04e, 0x3881bc0ce04f, 0x5c01e008003881b80d0050, 0x1c40c2051, 0x9904b0248047821c0c2051, 0x1ac806603200c2051, 0x1a2051, 0x1b0a06c82640ac054, 0xd7a6b1c1a8054, 0x6c281a8054, 0x6c281ac056, 0xf004301e40c2059, 0x1b2059, 0x1ba05d, 0x1be05f, 0x3534060, 0x6c281f20d904c82000d0061, 0x4081e40e2061, 0x4081f40e2061, 0x4081fc0e2061, 0x6f581e00e607202040e2061, 0x1bd6dc982040e2061, 0x37ac0fe07e02040f2061, 0x1bd607c03c0102061, 0x1bd6dc983e0102061, 0x6f5c4620e0068028011c061, 0x1b0a07c8324150061, 0x1e00e607201c00cc064, 0xeb03f01f00cc064, 0x1bd607303900cc064, 0x162064, 0x37240f207503981c8064, 0x6cd81c8064, 0xce065, 0xe6065, 0x10a01f80f8065, 0x1ca065, 0x1bd607803980e0066, 0x1bd607c03980f0066, 0xe6067, 0x10601f80f8067, 0x679810c067, 0x20503f01f00e406a, 0x37ac06b, 0x67984ba1c108003c41d00d0060822010e070, 0x4ba22308003c41d00d00500238110070, 0x37adb0b0648304132070, 0x780380152070, 0x12c07c02000f10740334160070, 0x23008003f81f80f207883a0160070, 0x3e010007883ac1a0070, 0xdeb6cdc1e0070, 0x542070, 0x162071, 0xa801e2071, 0xdeb03f81f8073, 0x1bd607883a4152078, 0x1bd607c03981c8078, 0x1bd607f03f01f0078, 0xde06e4c1f0078, 0x1f2079, 0x6f584420e607202880fc07c, 0x1b0b07303900fc07c, 0x202081, 0x9e04e0248114086, 0x6a68144086, 0x152086, 0x6a681ca086, 0x3cc1e0086, 0x88018c0a604b0238110087, 0x8a418c0a604b0238110087, 0x264112087, 0xe806302dc1600a9052026411c087, 0x27c11e087, 0x29c11e087, 0x2bc11e087, 0xdb03d81700b705902a412c087, 0x5b826412e087, 0x8741f00e605f02e016e0a6050027c132087, 0x6d817c0b705902a4132087, 0x6d81ec0be05b82a4132087, 0x146087, 0x6a01d00b805782a4148087, 0x5b82a414e087, 0x5b82bc14e087, 0x12e84001d00e506082dc152087, 0x1f20f106482e0152087, 0x12c02e0152087, 0x96045010006082f8170087, 0x8a41a00b00500238118088, 0x8c41a00b00500238118088, 0x8a41e20cd056828011c088, 0xcc03e41aa0b5050026412c088, 0xd403a01700b00548298148088, 0x152089, 0x353408b, 0x8841b80bc050027412808c, 0x11483b01780b005702b414808c, 0x2480d603c41ca0bc05a82b415408c, 0x2b413a08d, 0x33415a08d, 0x1a208d, 0x8741bc0be050027c12c08e, 0x3534093, 0x8841e80d806b0354188094, 0x7501e80dc06c0354188094, 0x5a8274132095, 0x6a82d4132095, 0x6c8354132095, 0x36c0f305c02dc14c096, 0x7c8364192099, 0x7c83641ae099, 0x679813c09c, 0x6082fc16e09f, 0x33210007c83c81d40e806c02e016e0a2, 0x2a011603c81e20e807303901a00a2, 0x4420f207503981c80a2, 0x4580f207503981c80a2, 0x4600f207503981c80a2, 0x22107e83981c80a2, 0x22107f83981c80a2, 0x14a0a3, 0x1520a3, 0x1660a3, 0x1ca0a3, 0x1d60a3, 0x1e60a3, 0xd6039419a0bc05802b41540a4, 0x13208841e80bc05c02d816a0a4, 0x5a82b41520a5, 0x124039416a0a5, 0x6a01d00b805a82b41520a6, 0x7a01f00e907303901900a8, 0x4b20a8, 0xf907983c41700a9, 0x7483941920a9, 0x7c83a41ca0a9, 0x6a815c0ab, 0x4ba0ac, 0x6082f416a0ad, 0x6082fc16e0af, 0x1820b1, 0x1e20b1, 0x6c81680b3, 0x6c816c0b3, 0x4ca0b4, 0x7c83d41ca0b5, 0x7e83d41ca0b5, 0x7f83dc1ae0b7, 0x7e02000f907a03a01ae0b8, 0x4041fe0bf, 0x23008083e41ca0c1, 0x8083e41e20c1, 0x8083f41e20c1, 0x1bd6d8584041e20c1, 0x37adb6508083e41e40c1, 0x3a41ca0c5, 0x38c0e606b03381900c7, 0xdc903e41c00c9, 0x1d60cb, 0x3c41a20cd, 0x3c41a20cf, 0xcf309701e20d1, 0x4041fa0dd, 0x8002020fe07e03e01e00e0, 0xdeb6c2c1cc0e4, 0x3b41d20e5, 0x3d41d20e5, 0x1d60e5, 0x3d41da0e5, 0x1e60e5, 0x8083e41ea0e9, 0x8083e41ee0e9, 0x46010107c83c81e20ea, 0x23007f03f01e40ea, 0x1da0eb, 0x1de0eb, 0x5420f0, 0x410129, 0x41a129, 0x428129, 0x432129, 0x37ae129, 0x410141, 0x418141, 0x37ae141, 0x408149, 0x410149, 0x41a149, 0x42a149, 0x420161, 0x42a161, 0x37ae161, 0x430171, 0x430179, 0x438199, 0x440199, 0x444199, 0x450199, 0x45a199, 0x462199, 0x4381a9, 0x4401a9, 0x4441a9, 0x4521a9, 0x4581a9, 0x4621a9, 0x4421ab, 0x4421ad, 0x4421b3, 0x4421b5, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4461c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x43a1c7, 0x4401c7, 0x4521c7, 0x4521cf, 0x4601d5, 0x4521e9, 0x4401f1, 0x4601f1, 0x4601f9, 0x446201, 0x9704b0248, 0x9944ba259, 0x542259, 0x34259e7, 0x347da13, 0x3535a3f, 0x3615ac7, 0x35e9ac9, 0x3781af5, 0x36c9b0b, 0x3725b0b, 0x37adbc1, 0x35340e1, 0x1e00c905402040c2041, 0xd4d07002000b80568100072018, 0x11483e41e20e807283501900b5056828011c088, 0x6f5f5340e605c01e0072018, 0x1bd6d4d03c00f0051, 0x1b0a11682e016e0a004c821c0e2049014809003000c, 0x1b0a0cc02e016e0a004c821c0e2049014809003000c, 0x6f581fc0fc07301a4092029, 0x6a6810007103401540920300148090018006, 0x37ac10107c03c4182078, 0x6a681cc0b805401e0072018, 0xd856a684b222911083e41e40f0073039016a0a9053026412c080034014004c008, 0x6a683520f807302e016e0b503c01c4072018, 0x3615a9a11483c014c096044021c100071034019c0aa05002480c0052024, 0xd856a681e00b805b82d414c08804382000e206803381600aa05002480c0048018, 0xd4d03c01cc0b803c0104072018, 0x35340f907803a01cc0e405c01e0072018]
def ts : List Step := [⟨0x6c2b5340f907803a41cc0e405c02dc1520800280100072018,34,0xcd0154026403d004901370272069008a80f50330005c01700ff009005b80bc816c02f605ac0bf016d003602e005b802c00b8041807500670094063c0c80191⟩, ⟨0x1a9a07c83c01cc0e405c01e0072018,39,0x54c03d008b00f604c8029807e027001f40d50066035205f80bd017902da05b000d80b80178053405b802e005800b4075010600b801280c781900322035c0d18198033a067004881a8⟩, ⟨0x6f5b5340f907282e01520810388100072018,37,0x17e00b205cc06800d201f405900b1007000be013c00500a4014202c40a30196004e02e805d80bd01ce02dc025002c005a063c0c8019101a6003007500cc012000b80cc0130⟩, ⟨0x353410007403941700b705802a4080018,19,0x2280bf013902e6024808280fd01f600b0016818f032006440750106012202400170198⟩, ⟨0x6f5b617a9a07c83941700b00548100072018,27,0x4a00be813a011804cc03d818d0264014c03f007d035a050c0ca804a005a063c0c8019101fe03a80488152012000b80cc0130⟩, ⟨0xd4d03e41e00e605c01e0072018,28,0x2e004fc00d8021017006b80d6013002a405400d580b7005800b40ce00ea020c0170025018f0320064406e80d70346066004881a8⟩, ⟨0x1a9a07803a01cc0b805b81e0072018,37,0x71009e04d005a00f7003604dc0b7817b02f206940ba817102e4041407d80b70094063c0c80191005803a808300dd01ae024406480ce012003840d7819c005c06a00cc01a3⟩, ⟨0x37ac2640cc83e01ca0c105e02e016c0b505202800f0040,7,0x388047013b02fc04a00b6816c⟩, ⟨0xd4d03c01d00e605c01e0072018,41,0x76022405c808c00fa003801c002780b4003606c4099807b031a04c8029807e00fa06c005b804a005800b40c781900322041807f80ea01ae024406480ce012003840d7819c005c06a00cc01a3⟩, ⟨0x37ada9a07c03d01e00d806202e016e0b505482980f00670248100072018,39,0x3e009e013e01c4052c0888110022602c40bd81a6030c05ac0b7016c010a009800d802d00a2041802e00450094063c0c8019101ae06600ce8091017e02dc0cb00e3032e03d4075002c⟩, ⟨0x1bd6d4d03e01e80f006202e016e0b505482980f00670248100072018,35,0x4cc00f006f022800a809a00f3016201c00d3804f016806cc0168051020c0170022804a031e06400c880d70330067404880bf016e03240cb00e3032e03d4075002c⟩, ⟨0x37ada9a07c03d01e00ec07483101700b705482900f00670248100072018,37,0x1090268042c046811802dc0600043819f033c00ac002013200d0024809c81b401ea00b8016002d020c011400600ea01ba035c0cc0091032c038c0cb80670094063c0c80191⟩, ⟨0x6a681e00e605c01e0072018,59,0xfc01b0035014a02bc0128020003602c40d881a10266001003d818d026401a0029807e00fa06d4050814e0288053c09781b2032c024005f80e301c203380d780910350067406b8040016e0660017002c005a01440cb819c020c048807f805c008a01280c781900322003007501a3⟩, ⟨0x67983320f207883a01cc0e405c02d41520a6,11,0x4c80a5012b023605d00b7816e0244063807f80ea⟩, ⟨0x1a9a07c83981c80b803c0104072018,42,0xb180000006028c0050030016402c4089001a022e0410012001b036e053405b8017005a041802e0045001803800ce012e014203f80db007b00a803d401600fb00fa015c025018f0320064407501a3⟩, ⟨0xd4d03e41cc0b803c0104072018,45,0x149028a04f401100f002aa0628011816f030405d80b9817502e205c8041813a025405400dc00fb01ea01f403d805700a80128017002c005a063c0c80191020c04d8070019c01bc063807f80fe01d404b80db01a3⟩, ⟨0x1c108003c81e20e80730390144070,6,0x6c811f024006040be8136⟩, ⟨0x6a6838010005c0100072018,16,0xfa046403f011802640220047819a033000b8016002d031e06400c88091⟩, ⟨0x6a681f20e605c01e0072018,40,0x33601ec099005300fc03c803e8105035a02400140174037406000bf81bb028002440dc812e01fc0660025002e005800b40c7819003220418091013601c0067006f01b6031c03fc07501a3⟩, ⟨0x6a681cc0b803c0104072018,51,0x57c00c003c006204640420033000603d801801180162044800d002a004805bc0ba8171010603ec07a812a00fa01ec04b005700a8010005b8198009400b8016002d031e06400c88106001803a809b00e0036c068c070819601c606f00cb819c⟩, ⟨0x35340e605c01e0072018,40,0x2140434099813100f6035009900fa00a601f80ba017802ee01f40bf817d035a06ec0d10090012206f407081bc01bc038009b01b6031c03fc08300ea034606700cc004a031e06400c8802e⟩, ⟨0x353412807803981c80b8054021c072018,40,0x33405300c5817e023e04800b6816c0052044808c00080092010407a804601de003007c802c005a0144072005b00d001f402c0133026401740cc009100b401ec02a81be0094063c0c80191⟩, ⟨0x353425807802e016e0ad0430100068018,22,0x3a8074021603a00448079024a048c09080ec01d2041c087802c005a063c0c80191026601ec09a8091⟩, ⟨0x6f584c825812405c01e00e607202000e206803080c005a029,9,0x6d00e602a4062806c015401400558159⟩, ⟨0x37ac26412c09202e00f0073039010006803080c005a029,5,0xc80192036c06681c1⟩, ⟨0xd4d03c01cc0e405c02a0072018,27,0x7080b480bf02ba05780df80b7005c0144072005b00d001f00e0012d00fa0160099005d0330016802a81be0094063c0c80191⟩, ⟨0x19e607283041700b705a82b413a0990438100068018,17,0x15100ee04240bd016e02d800780148112021600b4099813501de03d4095002e⟩, ⟨0x6a681e00e605c02a0072018,60,0x14c06480190127009c02d80988169017e059c087017802ee05740af015c02f805f4020808d01f8012408c800801e200c008c01c40254070c07a804601de00300e000b7005c00b0016805101c8016c034007d00b004cc099005d033001ec02a8135012201680df004a031e06400c8812d⟩, ⟨0xdebea681cc0b8054021c072018,50,0x8080ac015c003c038816e003c00a4089010b006a046000400490082001007a804601de003007c8040016e005c017002c005a0144072005b00d001f003e8058026604c802e819800f6015409a809100b406f8025018f03200644096815e⟩, ⟨0x353425807882e016e0ad0430100068018,20,0xe803a00a0808900f204980928123024203a4083810f005800b40c78190032204cc048807b⟩, ⟨0x67981cc0e406082e016e0b5056829013a0990438100068018,20,0x2ae055803c0109023e04800bd017002dc05b000f00290224042c0168133026a03e407780f5⟩, ⟨0xd856a681cc0b80540270072018,44,0xc00000b7815a0300010404680070092046400400f10060046000b802d00a2039002d8133012201ec077804601ea00b0002000c038e0714096807d00b004c802d005500d001740df004a031e06400c88198⟩, ⟨0x358da9a0e703b819408703c81c40b8030017807c018008,11,0x284053803d0022059800700b90156010005b8198⟩, ⟨0x6a681cc0e405c02a0072018,65,0x149023604b005400dc014e004405f01ca028e056005a815600f0061c0c28108023e04800bd007102de05c00b7016c003c00a40178112021600d00e48192029a02dc00b802d00a20390099809100f603e407780f500580718002000c038e0714096807d00b004c802d005500d001740df004a031e06400c88198⟩, ⟨0x35340e605c02a0072018,63,0x2b406b003f009e02d00b3801b02b805bc08180b600e201040c00100010c030007e0049011805080cb0119001003c40e481180326071006601940396065c0e3004601de00300e381c5025a010005b802c005a0144072005b00d001f402c0133026401740cc009100b401ec02a81be0094063c0c80191⟩, ⟨0x1a9a07302e0072018,27,0x7200e20118010e03d400f812901d40730099809100fa01ec099005a00b0015402e80e4037c0660025002c005a063c0c80191⟩, ⟨0x1a9a0a004a01e00e607202a00cc04101e00e005a029,10,0x50804c0332030c01d8080008002dc04f812d⟩, ⟨0x6f5f53424807803981c80a80438104070029,25,0x4c0142030c0cc8094002400bc01881ce010205840af018f0320064405b8198002e027c07c8004001801a00c6012d⟩, ⟨0x6f5b53424807c83c01cc0e40540104070029,18,0x3e01c2007400dc03080a101840674072004000a401a0099018c025a053404e00b7⟩, ⟨0x6a684900f007303901500990438104070029,19,0x5a8041015d009a010c03280e103a002700e78046031e06400c880b700d0063004f812d⟩, ⟨0x353424807803981c80a804c8104070029,20,0x33a00e001c80b300c8024c04d00d101d207440c781900322010005b80680264063004f812d⟩, ⟨0x37afa9a07c83c81e20e607202e016e0a804381f80f8018,44,0x28a045c0a4801d018203b40c1816c023c0470062001300c0028805080c201cc010005b8198005a03bc002000c010203e40218049002c05780230068031804b401700170094063c0c80191039a01fc07a802c⟩, ⟨0x6a682800c003f810407002d,3,0x1ac04c80b7⟩, ⟨0x37afa9a07c83981c80b8054021c082018,50,0x1007c016201c801400c1023a0478062001300c0028802380a100fa03080e980a0033000b4002000c002c020407c80dc002a010c0af00460080005c09901d2005801280c78190032203980ea006a02c2027c034018c025a00b805b81cd⟩, ⟨0xdebea684b02480400104070029,16,0xdc01f003480560028063c0c80191008002dc00b80680264063004f8161⟩, ⟨0x1bd7d4d03981c80b8054021c082018,12,0x12a025c0eb01d5016e01280c78190032200b80e6812d⟩, ⟨0x6f583300e607202e016e0a004c821c0a0049014809003000c,14,0xb1805e00000028058801a0054009007a8017001803bc010014d⟩, ⟨0x37ac14907303900fc07c,5,0xc501a0032c0b20165⟩, ⟨0xdeb6a681e40f107303901700870408124082018,28,0x290036805300c70012002c02f01d9004006200b600e50130026404e809e01ce0660025018f0320064407c800c0324053405100b7⟩, ⟨0x37ada9a11083981c80c0054026410e08002480e005a029,6,0x2680df0340047c09000f9⟩, ⟨0x1a9a07c83981c80b8054021c082018,35,0x314026008102b60580025807d03b005b00ed81da0144028406100a0016e00b404f81d2039a01280c78190032203e4023002c00080030034018c025a00b80a681d7⟩, ⟨0x37ac0e607201e40d2029,3,0x3140310063⟩, ⟨0xd4d03981c80b8054021c082018,21,0xc50194033c02681dd012e03840ee01d7016e01280c78190032200b00e68068031800b804f812d⟩, ⟨0x6a681cc0e405c02a0082018,17,0x44018a01080eb009a01a2077805b804a031e06400c881cd00d00630096802e⟩, ⟨0x1bd7d4d0a804900f006a02a01020410180090010006,24,0x7c0064008002f000a0004006807c014800280510002014202c40cc809b008002dc0cc000400d006300968168⟩, ⟨0x4ba19908003e41e40f107503a01cc0b805b82981440a004c823810e070,12,0x292051408b811601aa03b80c2011a02da05b807780f5⟩, ⟨0xdebebd353425808003e41e20e807303941700b705302380e0018,39,0x62408100d80290043005300b00014002400080a100340458012001d03c2005c025002d031e06400c8813202a0054809200c6019803bc0230004001801a00c6002e004e03ac016007f⟩]
def os : List (Nat × Nat) := [(426,0x6c2b5340f907803a41cc0e405c02dc1520800280100072018), (427,0x1a9a07c83c01cc0e405c01e0072018), (428,0x6f5b5340f907282e01520810388100072018), (429,0x353410007403941700b705802a4080018), (430,0x6f5b617a9a07c83941700b00548100072018), (431,0xd4d03e41e00e605c01e0072018), (432,0x1a9a07803a01cc0b805b81e0072018), (433,0x37ac2640cc83e01ca0c105e02e016c0b505202800f0040), (434,0xd4d03c01d00e605c01e0072018), (435,0x37ada9a07c03d01e00d806202e016e0b505482980f00670248100072018), (436,0x1bd6d4d03e01e80f006202e016e0b505482980f00670248100072018), (437,0x37ada9a07c03d01e00ec07483101700b705482900f00670248100072018), (438,0x6a681e00e605c01e0072018), (439,0x67983320f207883a01cc0e405c02d41520a6), (440,0x1a9a07c83981c80b803c0104072018), (441,0xd4d03e41cc0b803c0104072018), (442,0x1c108003c81e20e80730390144070), (443,0x6a6838010005c0100072018), (444,0x6a681f20e605c01e0072018), (445,0x6a681cc0b803c0104072018), (446,0x35340e605c01e0072018), (447,0x353412807803981c80b8054021c072018), (448,0x353425807802e016e0ad0430100068018), (449,0x6f584c825812405c01e00e607202000e206803080c005a029), (450,0x37ac26412c09202e00f0073039010006803080c005a029), (451,0xd4d03c01cc0e405c02a0072018), (452,0x19e607283041700b705a82b413a0990438100068018), (453,0x6a681e00e605c02a0072018), (454,0xdebea681cc0b8054021c072018), (455,0x353425807882e016e0ad0430100068018), (456,0x67981cc0e406082e016e0b5056829013a0990438100068018), (457,0xd856a681cc0b80540270072018), (458,0x358da9a0e703b819408703c81c40b8030017807c018008), (459,0x6a681cc0e405c02a0072018), (460,0x35340e605c02a0072018), (461,0x1a9a07302e0072018), (462,0x1a9a0a004a01e00e607202a00cc04101e00e005a029), (463,0x6f5f53424807803981c80a80438104070029), (464,0x6f5b53424807c83c01cc0e40540104070029), (465,0x6a684900f007303901500990438104070029), (466,0x353424807803981c80a804c8104070029), (467,0x37afa9a07c83c81e20e607202e016e0a804381f80f8018), (468,0x6a682800c003f810407002d), (469,0x37afa9a07c83981c80b8054021c082018), (470,0xdebea684b02480400104070029), (471,0x1bd7d4d03981c80b8054021c082018), (472,0x6f583300e607202e016e0a004c821c0a0049014809003000c), (473,0x37ac14907303900fc07c), (474,0xdeb6a681e40f107303901700870408124082018), (475,0x37ada9a11083981c80c0054026410e08002480e005a029), (476,0x1a9a07c83981c80b8054021c082018), (477,0x37ac0e607201e40d2029), (478,0xd4d03981c80b8054021c082018), (479,0x6a681cc0e405c02a0082018), (480,0x1bd7d4d0a804900f006a02a01020410180090010006), (481,0x4ba19908003e41e40f107503a01cc0b805b82981440a004c823810e070), (482,0xdebebd353425808003e41e20e807303941700b705302380e0018)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 426 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x2c695fcaf65752b194e0a6e5352999488a044fa27a13c09cc4d12620f2c7903be1d78eb07483911c78e106f83771ba8d6c6a634319b8cbc65031d1898b4843218c0b8058c2ba15c0a104c425e128093849823010c06783381980c906381ac0d404e0260074018007 else (if page<2 then 0x4c2a5e52e293849ba4bd24891548524252008e34572275134899441a1950c0828405a010fce7e13cd1e5cf147843b61d9ce987433971cb0e3871a38c9c44e1a6f33789ba4dc66e236e9b68da66d03649afcd566a33509a40cc464631f9874c2860e2fe1780b885b7 else 0x712b871c28e0d704b821c0ee046fc35d5adcd646a9b4dda42d1f68733f59d0ce6672333995aca363eb0e171cb865c2adf96d0b0257fab51590ac4561aafd57aabc55daae9572ab75592aa5550a965442a11500a77537a9654b0a5752a294948ea0b4eb26f937a987)) else (if page<5 then (if page<4 then 0x88043fa1f90f1877439a1cb0c386142ea15f0a884ec26e13308c837c15a0a904882340fe07b02680f40160050017febfe9fe4fe77e8bf11f72fa57d0be51ed4f637a5bcc1e3af107753b4dd6aeb47593a7dd3ae94749ba3dd06e8173eb9f1cd2e6172c38ddc66e29 else 0xa3e51ae877429a0ed072811401a004ff67f93e99e44f1277d3b49d4ce6670137b9accd4668d3349984ca264f32598fcc6262d30e986cc32617308982cbf25a32a5950ca72467216909c8423fd1fd8f746fe3771b08d0c65e32918b8c445c229514689fc4ba25910c) else (if page<6 then 0xb50da82d3f69eb46da22d05677b38d9becdd66db3659aecd5661b30597ecbd65db2e5936c79627b12d892bdf5edaf657aebbd5daaecd6a2b4f5a6ad2568eadd55faaf5576aaf555aaa54e2a6f535a9a54caa5f520a8dd3ea9dd4e0a6dd32e94f4a2a41d2068ff47e else 0x306b833c1960bf05d82cc15609b02d80fbff5feefe37d0bbd5d16e89743b96dcaae53727b925c8ee4171fb8f5c62e2f711b86dc32df96f8b75db3ad896adb55daaad476a2))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg384 : ∀ k : Fin 24, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 5934 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 408) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5934 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5934) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg408 : ∀ k : Fin 3, 5934 ≤ seedRef (408+k.val) ∧ seedRef (408+k.val) < 5983 ∧ seedMask (408+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (408+k.val)-5934) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 408 ≤ i) (hi : i < 411) : 5934 ≤ seedRef (i) ∧ seedRef (i) < 5983 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-5934) := by
  have h := origin1Pg408 ⟨i-408,by omega⟩
  rw [show 408+(i-408)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5934 ≤ i) (hi : i < 5983) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (i-5934) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 5934+(i-5934)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt1 (i-5934) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg411 : ∀ k : Fin 1, 5983 ≤ seedRef (411+k.val) ∧ seedRef (411+k.val) < 6036 ∧ seedMask (411+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (411+k.val)-5983) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 411 ≤ i) (hi : i < 412) : 5983 ≤ seedRef (i) ∧ seedRef (i) < 6036 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-5983) := by
  have h := origin2Pg411 ⟨i-411,by omega⟩
  rw [show 411+(i-411)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5983 ≤ i) (hi : i < 6036) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (i-5983) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 5983+(i-5983)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt2 (i-5983) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg412 : ∀ k : Fin 4, 6088 ≤ seedRef (412+k.val) ∧ seedRef (412+k.val) < 6147 ∧ seedMask (412+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (412+k.val)-6088) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 412 ≤ i) (hi : i < 416) : 6088 ≤ seedRef (i) ∧ seedRef (i) < 6147 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-6088) := by
  have h := origin4Pg412 ⟨i-412,by omega⟩
  rw [show 412+(i-412)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6088 ≤ i) (hi : i < 6147) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (i-6088) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 6088+(i-6088)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt4 (i-6088) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg416 : ∀ k : Fin 10, 6147 ≤ seedRef (416+k.val) ∧ seedRef (416+k.val) < 6198 ∧ seedMask (416+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (416+k.val)-6147) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 416 ≤ i) (hi : i < 426) : 6147 ≤ seedRef (i) ∧ seedRef (i) < 6198 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-6147) := by
  have h := origin5Pg416 ⟨i-416,by omega⟩
  rw [show 416+(i-416)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6147 ≤ i) (hi : i < 6198) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (i-6147) := by
  simpa only [show 6147+(i-6147)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt5 (i-6147) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6198, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State5) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs411 : i < 411
  · by_cases hs408 : i < 408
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
  · by_cases hs412 : i < 412
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs416 : i < 416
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
theorem osLen : os.length = 57 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 57, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<57) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<57) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State6]
  by_cases h : i<6198
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6198 < 57 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6198) hj
    change Sat f (wantedMask (i-6198))
    rw [q]
    exact outGood f good _ hj
