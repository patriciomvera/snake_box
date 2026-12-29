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
def ws : List Nat := [0x6f5c08802400a0030010006, 0x6f5c0ca0490148050018006, 0xb401a006, 0x1a807402a006, 0x2a807402a006, 0x19805c0280132096044007402a006, 0x11402a006, 0x24c06601b00b804e006, 0xf807303041780b805b829814009f044021c080006, 0x26812408a006, 0x2a812408a006, 0x9c01e007, 0x10e007, 0xdeb81c40c202d0100038018008, 0x6f5c0a00300100038018008, 0x6f5c0a002f010007c018008, 0xdeb8a804c82581240140098030010007c018008, 0xdeb81c409e030010007c018008, 0x6f5c1c008003081600a0030010007c018008, 0x6f5c0c204f0178080018008, 0xdebe84811e0870280080018008, 0x6f5f3cc0e004001840b005002680c0018008, 0x6f5f61426412c09204520f1056828011008702780bc040008, 0x52009, 0x6a682980cc028013c09a047022005401e00c, 0x6f5c0b803c010007402800c, 0x6f5c0c205c01e007402800c, 0x4b00d603c01800b404800c, 0xd63053019806c02e014008800c, 0x5681b405a00d, 0x13c03e00f, 0x1f80bc04e00f, 0x3780bc04e00f, 0x27c07e01f80d805c00f, 0x5200d0058028013409200f, 0x6f5c0c205502080b403a014, 0x17403a015, 0x12a015, 0xd1f06601b008804380e4052018, 0x9603800f907883241820ad04c821c05a018, 0x6c2b53419807c82e013e099043811406c018, 0x38214805c029814009904b02381100870340140092018, 0x37af9e611883801a00b805a821c0c2018, 0x3a01b00d006482e01600a004c823010e018, 0x1aa0c605c029814009904b023810e018, 0x1b00c605c029814009904b023810e018, 0xcf3035c1920b8053023810e018, 0xcc02e016e0a004c825010e018, 0xe906883241700a604c825810e018, 0x3920d806802e01600ad050026410e018, 0x7241d00d806803241700b0050026410e018, 0x4440e806c03401920b8050026410e018, 0x22d07403601a00c905c026410e018, 0x12c03601a00cd05c02c014009904b0238110018, 0x15009901ca0d505e02e016a0a004c8258110018, 0x67981820bd05c02dc15a0a604c8258110018, 0x6a68130018, 0x6798142018, 0x492018, 0x6a6803c01c, 0x679813801c, 0x2080f405a01d, 0x4900e0060010407a01d, 0x17407a01d, 0x5801c0080030816009a01d, 0x5801c0080030817809a01d, 0x3081740aa01d, 0x3e81840ba01d, 0x13a01d, 0xcf3028813c01e, 0x663413c01e, 0xa0030010004101a80b4052020, 0x347c2480a003801800b40400104052020, 0x50018008002080f8078020, 0xb0038010006102e01600a0020, 0xb0038010006102f01600a0020, 0xb0038010006102f01700a0020, 0xd8505801e20d1030815c0aa020, 0x6a680c2021, 0x4a015006801800a404c024, 0x9402a00de06702480c0052024, 0x2500a803400dc052024, 0x3280b4052025, 0x5681b405a025, 0x1a9a04c821c05a025, 0x35340c105f819c052027, 0x14e027, 0x6798170028, 0xcf3096028008002080dc05a029, 0xd858a802e00a3038818405a029, 0x1af5078018405a029, 0x2580b803c01000710328140060029, 0x6c2c4c825812405c02500f807903c01000780340140060029, 0xe4062029, 0x1c80dc06a029, 0x2080e406a029, 0x6f5f5340c0040010406a029, 0x2080e406e029, 0x1b930798104072029, 0x348194092029, 0x34819c092029, 0x36160f803501a4092029, 0x3881a4092029, 0x1b0b07801a4092029, 0x3881a40ce029, 0x1b0b07c01c40d2029, 0x28c0d2029, 0x4ba02c, 0x6a682500a804381a006e02d, 0x114834017a0ad050023811002d, 0x5682ac11a02d, 0xa804c8258124033809802e, 0x2dc07e037819809c02e, 0x6b81dc0af055029811c02e, 0x684835c0be055029811c02e, 0x6b81dc0be057829811c02e, 0x6a681700b7051827c13202e, 0x684815c02e, 0x6a6815c02e, 0xa804c8258124033819802e, 0xa804c825812403c41a202e, 0x7782fc15e02f, 0x9741f00f107403501a00b805a828013a099047021c0e0034, 0x6a683680f906a828c132034, 0x6a68168034, 0x4ca034, 0x6a682500c0054028c0d0035, 0x36159e607c83dc0ac036, 0x6a6816c036, 0x40810407a039, 0x3534140060020007c03c, 0x9740da03d, 0x1fc0be03f, 0x17e03f, 0x1fa0f107403401820b805682800e0040, 0x7001820be05e02e0140040, 0x6a68180040, 0x4081c40c2041, 0x3e01cc0e404081e00c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x7982040c2041, 0xd7a82040c2041, 0x960182041, 0x290058028012408c044, 0x290068028012408c044, 0x29006802c0140092044, 0x18a045, 0x29006802c0140092046, 0x2900680308160092046, 0x18e047, 0x6bd01b20cc04c8150098048, 0xd6307201d00d8044021c09c048, 0x6a68190048, 0x1840a2049, 0xdb3052014606a03401840aa049, 0x1b660a403a810c06a03401840ae049, 0x192049, 0xa804c825812402b809c04c, 0x1ac8078834409c04c, 0x3b01d00cd06483101600a0047023010e04c, 0x358c0e807283241600ad050023810e04c, 0x3a01ca0d006683241880b0056828010e04c, 0x6b183980f106e031015a04c, 0x6b1819804c, 0x1840a204d, 0x6b1839c0ee065032410e04e, 0x6c2819c04e, 0x1840a204f, 0xcf305801c0080030815c0aa050, 0x1b0acf305801b20c904c82000c2050, 0x5c01e008003881b00d0050, 0x5c01e008003881b80d0050, 0x1c40c2051, 0x9904b0248047821c0c2051, 0x1ac806703300c2051, 0x7f83c419e0cd064821c0e0051, 0x7882040e2051, 0x1a2051, 0x1af4d6387201d00d0064821c0ac054, 0xdb3035010c054, 0xd7a6b1c1a8054, 0x6c281a8054, 0x6c281ac056, 0x30817c0b2057, 0x4081840ba059, 0x1b2059, 0x1ba05d, 0x1be05f, 0x3534060, 0x6c281f20d904c82000d0061, 0xd8567982c00f906c8264100061, 0x1b0a07c832410c061, 0xdeb87241c00d0051028011c061, 0x6f5c4620e0068028011c061, 0x1b0a07c8324150061, 0x1f00f003c01c00cc064, 0x1e00e607201c00cc064, 0x1f00e607201e00cc064, 0x1b0b07c01e00cc064, 0xeb03f01f00cc064, 0x10481fc0cc064, 0x1b0b07303900cc064, 0x6bd40cc064, 0x36160f003f01f00e0064, 0x1e00e607202180e0064, 0x36160f803f01f00f0064, 0x162064, 0x1b0b07c03980f0065, 0x1ca065, 0x1b0b07803980e0066, 0x6bd41cc066, 0x358e0f807801e00e0067, 0x679810c067, 0x7881c40da069, 0x7882040e2069, 0x1d2069, 0x78028c0e006b, 0x1f00f007303900f0070, 0x1b3707c03c00f0070, 0x67984ba1c108003c41d00d0060822010e070, 0x4ba22308003c41d00d00500238110070, 0x4421f00db04001f80f106803041700b7053028812c070, 0xf803fc1e20ec0740340160070, 0x36ca10107c83c8182070, 0x1b0b07c83a4192070, 0x7c01e20ee07603a01a0070, 0x7c02000f107603a01a0070, 0x3e010007883ac1d0070, 0xd8583cc1e0070, 0x6d9c1e0070, 0x6e481e0070, 0x542070, 0xa801e2071, 0x1b9307c01f80f8078, 0x1b9307e03e00f8078, 0x1b0b07c03981c8078, 0x36ca0fe07e03e01e4078, 0x6d9c1f0078, 0x202081, 0xcc60248114086, 0x6a68144086, 0x353422108083e4182086, 0x6a681ca086, 0x1a00c605802981400960470230110087, 0x87418c0a604b0238110087, 0x88818c0a604b0238110087, 0x8a418c0a604b0238110087, 0x264112087, 0x88c1e20cd056826411c087, 0x31c11e087, 0x33c11e087, 0x4f826412e087, 0x5b826412e087, 0x31c12e087, 0x8741f00e605f02e016e0a6050027c132087, 0x146087, 0x5b82bc14e087, 0x7201d00d80680324188087, 0x67832418e087, 0x7201d00d806b8340192087, 0x8701a00b00500238118088, 0x8a41a00b00500238118088, 0x67984520d00608238118088, 0x150837019a0c4056828011c088, 0x8a41e20cd056828011c088, 0x7201d00d8068032418c088, 0x324132089, 0x353408b, 0x11e08d, 0x2b413a08d, 0x33415a08d, 0x9741da08d, 0x88c1bc0be050027c12c08e, 0x8a01bc0c105b827c12c08e, 0x3534093, 0x5a8274132095, 0x36c0f305c02dc14c096, 0x36c0f906b82dc146099, 0x7201d00d8068032418c099, 0x6c8354192099, 0x6c835c192099, 0x7c8364192099, 0x7c83641aa099, 0x7c83641ae099, 0x679813c09c, 0x3b80fc07003741a809c, 0x13e09d, 0x6082f415a09d, 0x37c0fe05f82d815c09e, 0x6082fc15e09f, 0x6082fc16e09f, 0x4420f207503981c80a2, 0x4600f207503981c80a2, 0x22107e83981c80a2, 0x1d60a3, 0x7a01e00e907303901900a8, 0x4b20a8, 0x1d60ab, 0x4ba0ac, 0x7e82f416a0ad, 0x4520f907603a01ca0d4066032016a0ad, 0x7883b419a0ad, 0x7883b41ca0ad, 0x3dc0fe077839819c0ae, 0x1620af, 0x6082fc16e0af, 0x7883bc19e0af, 0x1820b1, 0x1e20b1, 0x7c83d41ca0b5, 0x2210fc04001f20e807283601700b7, 0x7f83e41ee0b7, 0x7e01f20f607a03a01b00b8, 0x7e01fe0f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x7e02000f907b03d01d00b8, 0x8a02000fd07a03b01b80bc, 0x8002020fe07e03c01c00c0, 0x22108083e41ca0c1, 0x7283341920c5, 0x38c0e606b03381900c7, 0x6c83441920c7, 0x7483641920c7, 0x77837c19e0c7, 0x3c41a20c9, 0x7883a41ca0c9, 0x7c83c41d20c9, 0x1d60cb, 0x3bc0fe070037c1ac0ce, 0x3c41a20cf, 0x22807f03f01e40ea, 0x1de0eb, 0x5420f0, 0x6d9b6160f3, 0x410127, 0x422127, 0x432127, 0x37ae129, 0x37ae12d, 0x42013f, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae161, 0x43016f, 0x37ae171, 0x438199, 0x440199, 0x444199, 0x450199, 0x45a199, 0x462199, 0x4521af, 0x4421b5, 0x43a1b7, 0x4401b7, 0x4501b7, 0x4621b7, 0x4501bf, 0x4381c1, 0x4401c1, 0x4461c1, 0x4501c1, 0x4581c1, 0x4521c7, 0x4521c9, 0x4601cd, 0x4521cf, 0x4601dd, 0x4461df, 0x4521e9, 0x4581ef, 0x4521f1, 0x4581f1, 0x4601f1, 0x4501f9, 0x4601f9, 0x446201, 0x9704b0248, 0x34259e7, 0x347da13, 0x3535a3f, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0x366db0b, 0x36c9b0b, 0x3725b0b, 0x35340e1, 0xd4d07002000b80568100072018, 0x1f00f007301e00e0066, 0x37afa9a07c03c01cc0d606a03241600ad050021c0f00690338160052024, 0x37afa9a07803981700a804081e0072018, 0xdebea681e00e606482e015008703c01c4072018, 0xdebea683f01c807903c01d00e606c03241800b8054021c1000780380140060018]
def ts : List Step := [⟨0x37afa9a07803a01cc0d806483001700a804381e0072018,44,0x6a02bc0988103013c045c05700a8014a02c80c580fd010001f40310058008e0220027003900ba05540a6818000b402f4035817b025200e80c480e7031405b80af017902c00098085803800ae05f00be817e⟩, ⟨0x361610107803040f0070,5,0xe001b603940c18182⟩, ⟨0x1bd7d636a684460e807283241820ad04382000a004f0180060018008,24,0x22202f009100fc0082011401d80a1003c003800a0185007000e40be0158020004d003a8013009c02f40be817e⟩, ⟨0x1bd7d4d03c01d00e606c03241700a804381e0072018,34,0x54018e01b40260061817f031a0618047818c017a005c02e812b03120274001000c00d605ec094803a031405b80af016a02ba0098085803800ae05f00be817e⟩, ⟨0x6f5f61626412c09201e40f007483241000780380140060029,5,0x5c01c205480ad00d8⟩, ⟨0x37afa9a11483c81e00e907303241800b8054021c1000780380140060018,44,0x16c00d805480da016e030c0c8006d005c005000b803902b004ac0a6810b000400300180056009e015007e808000d803600a900380090061403e804700ae05f00be817e00d605ec094803a009c02f40440155⟩, ⟨0x37afa9a11483c81e00e907303601920c005c02a010e08003c01c0060018,39,0x2bc01a8103026203dc04f00ae015002940c8807d008e0220027003902aa05340c0005a017a042c0180056009e015002b817c02fa05f807e808000d803600a9006b02f604a401d0038⟩, ⟨0xdebea681e00e606c03241700a804381e0072018,41,0x187018601540c68087030c00dc0478192022a03f402b0080009e01b006c018f02d4058c0ae815b02bc009805e803900ba015c0be017d02fc0548095818902160150035817b025200e801c018a⟩, ⟨0x6f5f5340f007303241700a804381e0072018,47,0x3d007e810301f6043c02b0080014e0290027806c0150029405901880154033c06a018201a2061c06d80da0234046008c80ba0326062802a00bd0072017402b817c02fa05f80a9015800d604ac0bd8129007406240858038⟩, ⟨0x5c01e00e607203241500a304001e00e206603080c005a029,7,0x31802d80c3015a0164094814d⟩, ⟨0x37afa9a07803981920b805401e0072018,20,0x18003480c3819501e603540788194017a017402b817c02fa05f80ad006b02f604a401d0189⟩, ⟨0x6f5f5340f005c02a010e0800388124060018,50,0x438132006e023c041002102a803240148150029e03f4003807500ac020001000500106013c03600ac00b602ac033003902a405540ab015a025603e002a003800280038001000c00d605ec094803a009c005c02b817c02fa05f804d00bd⟩, ⟨0x353426411088003f016007803981b00c005c02d415a09604402000f0070034812406c018,27,0xd805b012c015204f803f813a027204d809b80c4018a019c032006301b0061402b8038007205f00be817e029a026805e8080⟩, ⟨0x37afa9a11188843f01ae07803981b00c005c02a010e08003c0124060018,56,0xe6051003780750222007c0428082007c011401d80100012024404b002d00ac013c0cc00fd010001f40240058008e02200c2803902a405540ab01580256053408000f800a800e000a000e00040030035817b025200e8027001700ae05f00be817e013402f40cb817a⟩, ⟨0x442101078039818207803801a4092029,5,0x13f018a03100320063⟩, ⟨0x6f5f5340f007303601700a804381e0072018,50,0x7804500ec048c0990087006e03f402b0080009e01b00cd0186011e06640bc816a02c205800ae815e02b80098027001700720548095809a017a040007c005400700008006006b02f604a401d0197013206580c4805d00ae05f00be817e⟩, ⟨0x35342580a003c01800b804f823810e08003e01e00e006402f8114078018,22,0x14015d01d403300888084010a0160041008800ae00e40be017d02fc01ac0bd803a01ce02f007e0038⟩, ⟨0xd4d05801e00d904c82000f00700348190092029,8,0x17e0310033806402f805f40bf00bd⟩, ⟨0x37afa9a07803981700a804381e0072018,53,0xf70224025802b0080012a013c036019d0338000000080fc007e009002180bc008a00ec025004b002402e80cd81970028000802a00f8001804000270185002e00e002e805702f805f40bf015202aa05580ac006b02f604a401d0189013402640cb00bd⟩, ⟨0x6f5f53598d07802e015a0a80518264100071033014006002d,31,0x1c00ac80c9002205440a78046000e01d004000200016013c028800e00a60074056005b0156013805e801702a40568094806a00ae05f00be817e⟩, ⟨0x1bd7d4d03c01cc0b805401e0072018,54,0x79013b00fc04a003d817902e605880b3016502c8045803f808000a202d005b80be00a4026c04e00d2030e033406c80e6033e01a809380f301aa03c0078819e013402640cb01890218044c05e803800ba015c0be017d02fc05480ab006b025605ec094803a⟩, ⟨0x6f5f5340f107302e015008704081c4072018,48,0x23a043800401070234050804c80f60052009801b80fd02be0158040016a02d805ac027806c030c022000a00d7011202c402700bd002e00e402e805702f805f40bf015202ac04ac07c005400700008006006b02f604a401d00ef⟩, ⟨0x12e84001e20e806c03241700a004c821c0e0018,9,0xfa01ba04280188033025604d407c0145⟩, ⟨0x37afa9a07c03a01cc0d005c02a010e08103c0104072018,20,0x2ee038c015012f00f8022802f80bd030a015c0be017d02fc04ac0bd8129007403bc0d081a0⟩, ⟨0xdebea681d00e606482e015008704081e0072018,20,0x1b8061804401a30234068801c817c02fa05f8095817b025200e807c003801de06840a281a0⟩, ⟨0x6f5f5340e606482e015008704081e0072018,38,0x6f016302ea04980b4016b02d203f40c3008800ac0200045004f00d805180a380d80348051405e805d00ae05f00be817e02a404ac080005400d605ec094803a007003bc0d081a0⟩, ⟨0x37afa9a12c03c41cc0d805c021c1020700348124072018,50,0x53801600ca01e009b801b010001f4092008100c2017c046814a030c03900bc80dd02d405d40b0015d02bc0570013003900ba054c095810001f0015001c00ef01d0005004d001700ae05f00be817e00040030035817b0074013805e80d8⟩, ⟨0x11483e41e20e807283501900b5056828011c088,3,0x4b4084812f⟩, ⟨0x6f5f53410007c83c81e20ea07403941a80c805c02dc16a0ad04380f003000c,29,0xbb027a04b000d014b007804e008a0025027800bc0bc015e034e04bc09b003901f000e000a009a0132005c02b817c02fa05f802700bd⟩, ⟨0x1bd7d4d04001f20f207883a81d00e606c83201700b705a82b410e06603200f003000c,24,0x9a030805b80b6024a03280d4011c0236061401c003902b0040000a009a0132005c02b817c02fa05f802700bd⟩, ⟨0xdebea681cc0b8054021c1020780348104072018,46,0x980a700f005280d180650352032000d808000f801f4045808c0102018402f808d009c02f400b805d02a604ac02a003800040030035817b007403bc07400d800c6019002b817c02fa05f80d30099034a06840d00129⟩, ⟨0x6f5f591a9a10e86601e20d106302e016e087024809003000c,23,0x27c009800900ec0000080802501ea00bc07e8039001803e001c00140134005c02b817c02fa05f802700bd⟩, ⟨0xdebea6854025811488743300f907883a01cc0d906883201700870330190072018,37,0xa70194004c0d3807800f801f402f00800356050408e011b007204ac07c00540070005004d0099002e015c0be017d02fc0008006006b02f600e802700bd0300032c0b6814a⟩, ⟨0x6f5f5340e605c02a010e08103c01a4072018,54,0xc00900000002405200a702fe031c0d6014a02be042406e016c02d005ac0c30088035402e80d3006400c6036001c815602ae04ac07c0054007003bc07401a103400050007009a0132069402700bd002e0008006006b02f604a401d005d00ae05f00be817e⟩, ⟨0x37afa9a15009904b024804081a009204601e00c0010006,15,0xec00800190012001805c8091012801380ab000200d605ec04d00bd⟩, ⟨0x37afa9a07302e015008704081e0072018,54,0x5a800a0148024801100f9017403d8016002d012c06b803e808e0102017c0c3002901fa0158040004f00d806b40070014013402640d280e8034203bc02700bd002e00e402e805702f805f40bf015202ac04ac0d000f800a800e0001000c00d605ec094803a⟩, ⟨0xdebebd35340f107403601920b8056821c10006c028009003000c,33,0xb301700070026004a00480010000003c0126043807c8102005600cc01c015702b004d400600c10028005c02b804e0200061405e8145007205f00be817e⟩, ⟨0x37afa9a07883981920b8056821c100071034809003000c,16,0xd202a808d01b001a6035803400d800ae05f00be817e0070056005680bd⟩, ⟨0x684835c0aa04700fc04e00f,4,0xe4007c0428056⟩, ⟨0x12c050010004101f00b404001d,3,0x12401e808f⟩, ⟨0x6a684b01990a003c41cc0c905c02dc11c087040009c03000f,31,0x9c0040088036606c801e011d021c01b80b5006d020c05840ae815e009c02f401c817c02fa05f8035812b02f600e809a800c01f000e00a28056⟩, ⟨0x6f5f5340e606482e015008703c01c4072018,52,0x12e04200498181008402ec01d800001dc00540250012004a046805d002f004c06d0040004f00d806c400a000d015a03a402700bd030a005c01c805d00ae05f00be817e02a405540ac012b034003e002a003800040030035817b025200e80d7809d⟩, ⟨0xdebea684b00f107403981b00c905c021c0e0018,48,0xee01e403e8111000604c00a480000078047407100df0126040c07f010e021e0440086817202ec05d0081010a005600cc01a01040064061400b8057007205f00be817e025604d407c005400700008006006b02f600e80a280e8⟩, ⟨0x6a682c00e606c832413208003c014007e01d,15,0x33804200d00086012c055004a02f805f40bf004e017a061405d011a⟩, ⟨0x6f5f53425807883a01cc0c905c023810e08003c01c0082018,51,0x25c011810f000a04140ad80ff0202027805401b7010a06cc020003c023a03f403d007d010001200300058011e013805e818500ae00e40be017d02fc05540ac006b025605ec01d0135001803e004e814501d002e808c018101dc04680db0038⟩, ⟨0xdebea681f80d9064826410007802800c0018008,16,0x8603ac01d8184002402a8025017c02fa05f802700bd030a056005d011a⟩, ⟨0x6c2c3e00fc07c03c41d00e606802b40f0070,8,0x1be04bc07680ec029c060c09a80ee⟩, ⟨0xdebeb183b81cc07e03c41c00d4056815409802400e8030010006,6,0x930008028c08f0044⟩, ⟨0x6f5f53425807883a01cc0c905c023810e08003c01c0060018,58,0x90802f010e047c099802500000480049803c01c405ac0b3815d014006ec087812e021203e405800a4016c029c0bf81ba015002940dc8086011006e00bb817102de030805e8185002e015c01c817c02fa05f8095813501f00150001000c00d605ec01d0145023004680db0038⟩, ⟨0x37afa9a12c03c41d00e606482e010e08003c01c0060018,32,0x144050007600a701500294057801401f606f00c0018101dc04680db004e017a005c02b8038007205f00be817e025604d4001000c00d605ec01d0145⟩, ⟨0x1bd7d636a683320e607203241700b7053025810e00c,25,0x7100ea005000980a8014c04a80a4014c024804540b1817002c2056c0af015c009c02f400b805702f805f40bf0100⟩, ⟨0x37afa9a07303241700a804381e0072018,46,0x7a00fb021e029c05200a8014a02a80a18026037c03f40bf8056010003b0027806c028c051c06c01bd036a051405e803900ba015c0be017d02fc05480ac012b026a068007c005400700008006006b02f604a401d01af⟩, ⟨0xd4d096035c140056823811a08002080b404e00f,10,0xd9803c03640438037017c02fa05f802700bd⟩]
def os : List (Nat × Nat) := [(396,0x37afa9a07803a01cc0d806483001700a804381e0072018), (397,0x361610107803040f0070), (398,0x1bd7d636a684460e807283241820ad04382000a004f0180060018008), (399,0x1bd7d4d03c01d00e606c03241700a804381e0072018), (400,0x6f5f61626412c09201e40f007483241000780380140060029), (401,0x37afa9a11483c81e00e907303241800b8054021c1000780380140060018), (402,0x37afa9a11483c81e00e907303601920c005c02a010e08003c01c0060018), (403,0xdebea681e00e606c03241700a804381e0072018), (404,0x6f5f5340f007303241700a804381e0072018), (405,0x5c01e00e607203241500a304001e00e206603080c005a029), (406,0x37afa9a07803981920b805401e0072018), (407,0x6f5f5340f005c02a010e0800388124060018), (408,0x353426411088003f016007803981b00c005c02d415a09604402000f0070034812406c018), (409,0x37afa9a11188843f01ae07803981b00c005c02a010e08003c0124060018), (410,0x442101078039818207803801a4092029), (411,0x6f5f5340f007303601700a804381e0072018), (412,0x35342580a003c01800b804f823810e08003e01e00e006402f8114078018), (413,0xd4d05801e00d904c82000f00700348190092029), (414,0x37afa9a07803981700a804381e0072018), (415,0x6f5f53598d07802e015a0a80518264100071033014006002d), (416,0x1bd7d4d03c01cc0b805401e0072018), (417,0x6f5f5340f107302e015008704081c4072018), (418,0x12e84001e20e806c03241700a004c821c0e0018), (419,0x37afa9a07c03a01cc0d005c02a010e08103c0104072018), (420,0xdebea681d00e606482e015008704081e0072018), (421,0x6f5f5340e606482e015008704081e0072018), (422,0x37afa9a12c03c41cc0d805c021c1020700348124072018), (423,0x11483e41e20e807283501900b5056828011c088), (424,0x6f5f53410007c83c81e20ea07403941a80c805c02dc16a0ad04380f003000c), (425,0x1bd7d4d04001f20f207883a81d00e606c83201700b705a82b410e06603200f003000c), (426,0xdebea681cc0b8054021c1020780348104072018), (427,0x6f5f591a9a10e86601e20d106302e016e087024809003000c), (428,0xdebea6854025811488743300f907883a01cc0d906883201700870330190072018), (429,0x6f5f5340e605c02a010e08103c01a4072018), (430,0x37afa9a15009904b024804081a009204601e00c0010006), (431,0x37afa9a07302e015008704081e0072018), (432,0xdebebd35340f107403601920b8056821c10006c028009003000c), (433,0x37afa9a07883981920b8056821c100071034809003000c), (434,0x684835c0aa04700fc04e00f), (435,0x12c050010004101f00b404001d), (436,0x6a684b01990a003c41cc0c905c02dc11c087040009c03000f), (437,0x6f5f5340e606482e015008703c01c4072018), (438,0xdebea684b00f107403981b00c905c021c0e0018), (439,0x6a682c00e606c832413208003c014007e01d), (440,0x6f5f53425807883a01cc0c905c023810e08003c01c0082018), (441,0xdebea681f80d9064826410007802800c0018008), (442,0x6c2c3e00fc07c03c41d00e606802b40f0070), (443,0xdebeb183b81cc07e03c41c00d4056815409802400e8030010006), (444,0x6f5f53425807883a01cc0c905c023810e08003c01c0060018), (445,0x37afa9a12c03c41d00e606482e010e08003c01c0060018), (446,0x1bd7d636a683320e607203241700b7053025810e00c), (447,0x37afa9a07303241700a804381e0072018), (448,0xd4d096035c140056823811a08002080b404e00f)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 396 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x27393989b64d12620f2c7903be1d78eac73c3891c38e087003791bb8dcc6de36e1b50d5868232618e0c4c5a42bd13988e045021f10f08583c81d00d906583221800b8058028814209c84ac254128093846021e10c07403381980c905b01c80d606a034813807e00c else (if page<2 then 0x4b5255527093749323cd16689d44e226913289044422050fe862430a12108c7fd3f09e10eee76b3a59d20e8c7453a19c54de26e93711b74da66d13681b08d7c6a13481988c9a61d30e1838baa5d12e216dcb2058f2c6962caea54429a140ca044fa27b93d09e04ed else 0x70f3811bf0d756b73591a9ad3869bb485a3ed1e684b3f59e6cf2675b3999c8cce666b309980ca4651b1f5880c3861430057f2bf65e9af35784b8d5c42df96d0b525a72d2d66eb35599ac39608b0357fab1d58aabd55e2ae556eaa854028d9416a074fca7ad392971)) else (if page<5 then (if page<4 then 0x85d42da15f0ac850c27e12506f82b41560a704d823410607b02b80f3ff1feaff17eebf6df88fa57d23e8df3af9a7c6be2def0f757b33cb1e3af107843c11dc0ed1764bb05d6aead7503a71d28e9173e39e5cf0e76737b9a1cc8e6172fb975cb0e5571bb8cdc64e2e else 0xa3dd1b68b944da24d11a88b42da11d0727fb3fc9f74fa67d13e49ee4f6a7a33c99e24f0270137a993cc36619308968cb3e5832b69574ab254b2a194fca7253529994bc9d24672108f7471a3811bc8d846863351888b7459627f13d897c4b225311b888c43e1e30e5) else (if page<6 then 0xb91dc82e3f71eb88dc36e1970ab7e5beedf56f5b75db7edb96c4b605aced5b6a2b50da82d3f69eb4dda4ad2168eb46da22cff661b30597ecbd65db2e58f6c6d627afed7c6bbd5d6ad9d6a2b4359faced5eaadd55faadd3ba9d94dba6953329854afa5652aa94f495 else 0xbaf5d72eab74aba3dd16e8772ab94dca2e4d724))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg384 : ∀ k : Fin 5, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 5934 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 389) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5934 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5934) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg389 : ∀ k : Fin 7, 5934 ≤ seedRef (389+k.val) ∧ seedRef (389+k.val) < 5983 ∧ seedMask (389+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (389+k.val)-5934) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 389 ≤ i) (hi : i < 396) : 5934 ≤ seedRef (i) ∧ seedRef (i) < 5983 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-5934) := by
  have h := origin1Pg389 ⟨i-389,by omega⟩
  rw [show 389+(i-389)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5934 ≤ i) (hi : i < 5983) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (i-5934) := by
  simpa only [show 5934+(i-5934)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt1 (i-5934) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5983, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State1) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs389 : i < 389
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
theorem osLen : os.length = 53 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 53, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<53) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<53) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State2]
  by_cases h : i<5983
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5983 < 53 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5983) hj
    change Sat f (wantedMask (i-5983))
    rw [q]
    exact outGood f good _ hj
