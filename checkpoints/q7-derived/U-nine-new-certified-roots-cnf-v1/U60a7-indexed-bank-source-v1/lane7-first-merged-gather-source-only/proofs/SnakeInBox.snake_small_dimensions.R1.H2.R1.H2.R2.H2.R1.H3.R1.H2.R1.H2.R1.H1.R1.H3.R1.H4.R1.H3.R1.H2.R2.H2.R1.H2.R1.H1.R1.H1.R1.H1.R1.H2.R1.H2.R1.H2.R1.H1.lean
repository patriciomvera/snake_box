import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x82408802400a0030010006, 0x83408802400a0030010006, 0x6f5c08802400a0030010006, 0xdebebd03300e106002e014009904b022008002400c0030010006, 0xb401a006, 0x40a04e017007801e006, 0xe806402a006, 0x1a806402a006, 0x2a806402a006, 0x1a807402a006, 0x11402a006, 0x1680a404a006, 0x2a813408a006, 0x32813408a006, 0x32815408a006, 0x10e007, 0xdeb81c40c202d0100038018008, 0x8540a00300100038018008, 0x8640a00300100038018008, 0x6f5c0a00300100038018008, 0xdeb8a800e20610100038018008, 0xdeb813c09a030010007c018008, 0x6f5c0c204f0178080018008, 0x6f5c0e204f0178080018008, 0xd1f04a01f20b904c80bc048008, 0x52009, 0x6f5c0c205c01e007402800c, 0x10481b007803001700b404800c, 0x1ac8d4d853019c0cc036017008800c, 0xdeb896049005002680a404000e, 0x13c03e00f, 0x13c05e00f, 0x11e00f, 0x4600c205701c00dc032014, 0x6f5c0b8035016808003a014, 0x4c80e4032015, 0x8403a015, 0x17403a015, 0x5a80e406a015, 0x12a015, 0x5580ec05e02c015c08c016, 0x55810207f02c015c08c016, 0x4c80e4032017, 0xd1f06601b008804380e4052018, 0x54012806c03401920c605c0280132096047021c052018, 0x3a01b00d006482e01600a004c823010e018, 0x4620d806802e01600a004c823010e018, 0x1aa0c605c029814009904b023810e018, 0x1b00c605c029814009904b023810e018, 0xd706482e014c0a004c823810e018, 0x22311086601b00b804e026410e018, 0x6c03181700a604f826410e018, 0x7241d00d806803241700b0050026410e018, 0x67983300d806a82e010e018, 0x3601a00b805802801320940470230110018, 0xcc03601700a004c8250110018, 0xcc03601700a004c8258110018, 0x492018, 0x6798042019, 0x1c80d4052019, 0x1c80dc052019, 0x3c80e4052019, 0x68f82500b4054019c05a019, 0x68f82500b405401a005a019, 0x4c8164072019, 0xd7a031c1800870308164080019, 0x5c826412e019, 0x920132019, 0x679803c01c, 0x679813801c, 0x1e80d405a01d, 0x17407a01d, 0x30817409a01d, 0x5801c006102b815409e01d, 0xcf3028813c01e, 0x679813801f, 0x17105682a00d005001c00b4052020, 0xb0038010006102c015c09e020, 0xb003800c205e02e01600a0020, 0xb0038010006102e01600a0020, 0xb003800fa06102f01600a0020, 0xb0038010006102f01700a0020, 0x67980c2021, 0x4a015006801800a404c024, 0x2500a801c00a404c024, 0x2500a803400dc052024, 0x2500a803400e0052024, 0x8240e806c0340194088024, 0x3380bc052027, 0x1bc0ce027, 0x1dc0ce027, 0x14e027, 0xcf302e010e028, 0xb803c00e206502780bc05a029, 0x4a015007903400d405a029, 0x1b66cf404a015006a03400e005a029, 0xdeb6c2c2500a803400e005a029, 0xdeb6c2c2e00f0040018405a029, 0x960062029, 0x1b66d9b83841920c0054021c1000790388198072029, 0xc90588180080029, 0x36160f007001a40c0029, 0x35ea2580b803c00c2029, 0x3881a40ca029, 0x3c81a40ca029, 0x3881a40ce029, 0x3c81a40ce029, 0x1af507801c40d2029, 0x1b0b07c01c40d2029, 0x1bd6d8583c00d2029, 0x960152029, 0x4ba02c, 0xf006002a006202d, 0x3e80f406a02d, 0x67982500a8051019c07002d, 0xb803c00e2068033813c09a02d, 0x5c01e008003881a009a02d, 0x3881b409a02d, 0x3881b40ca02d, 0x4c825812401840a202e, 0x684815c02e, 0xa804c8258124033819802e, 0x3881bc0ce02f, 0xb803c00fa071034019c09e030, 0x68f8168034, 0x4ca034, 0x68f816c036, 0x679849012805402880ce038, 0x172039, 0x6b2018e0c00438138090040, 0x600284132040, 0xd4e68fc180040, 0x6a68180040, 0x1a40ca045, 0x18a045, 0x53819c06e02f013c094046, 0x2ac07302f01600ae046, 0x18e047, 0x52809804b, 0x3591a9b15009904b024811183841a00b0056822010e04c, 0x1d00e506683241600ad050023810e04c, 0x3591a9b07083541920b0056828010e04c, 0xe603b01b80d0066831011804c, 0x7301ca0cd065032415a04c, 0xd646a6c19804c, 0x1840a204d, 0x1c40a204d, 0x9602e00f003881b80d004d, 0xf003fc1d00e106c034019e0c9050021c0c004e, 0x36cc222074039c1b00d006482200ca04e, 0x10e83781a00cf066031811c04e, 0xd646a6c19c04e, 0x1840a204f, 0x1c40a204f, 0x30817c0ae04f, 0x5c01e008003881a00ce04f, 0x3881bc0ce04f, 0xcf305801c0080030815c0aa050, 0xf003881ac0d0050, 0x5c01e007f03881b00d0050, 0x5c01e008003881b00d0050, 0xdeb6c2c4b017007802000d0050, 0x1c40c2051, 0x1ac8d4d8338198051, 0x1a2051, 0xd7a6b1c1a8054, 0x3c81d40ca055, 0xd7a6b1c1ac056, 0x1ba05d, 0x1b0b07001980c8060, 0x1b0b07203800c8060, 0x1b0b07803800e0060, 0x12e88843c010007e83841b00d0067828010e060, 0x19907e83841b00d005c02dc1640a6050027c132060, 0xe484001f20f207503a01c20d806802e0140060, 0xf003f41f20e106c0334140060, 0xf003f41c20de06c0340140060, 0xdeb6c2c1c0060, 0xd6383e01e40f007002040c8061, 0x4081f40e2061, 0x4081fc0e2061, 0x1bd6dc982040e2061, 0x1bd7cf407241c00d0051028011c061, 0x9241c2061, 0x9601c2061, 0xfc07c03901a80cc064, 0x1b66d8581a80cc064, 0x1b0b07801c00cc064, 0x1b0b07303900cc064, 0x36160f003f01f00e0064, 0x2c40e0064, 0xd9c6c2c1c8064, 0xce065, 0x1b40d2065, 0x1b0b07301f80f8065, 0x1ca065, 0x36cdb3707503980d4066, 0x1b0b07803980e0066, 0x1dc0d2067, 0x366e0f807801e00e0067, 0x1ac707803900e0067, 0x1ce067, 0x4081c40da069, 0x1d2069, 0x20c03f01f00e406a, 0xd8583c00e006b, 0x37ac06b, 0x1da06d, 0x6b23537a12047821c0e206f, 0x6cdc1f00f207803a80f0070, 0x36ca0f807903c00f0070, 0x1b0b07803981c8070, 0xdb283c01d6070, 0xd8583cc1e0070, 0xd9cec2c1e0070, 0xdeb6c2c1e0070, 0x6d9c1e0070, 0x1b0b07c0380102071, 0x1bd6dc983e0102071, 0x6d9b616073, 0x6f5b726073, 0xde06e4c1f0078, 0x1b0b07303900fc07c, 0xde06e4c1f807c, 0x202081, 0x1a00c605802981400960470230110087, 0x11183841a00b00470230110087, 0x87418c0a604b0238110087, 0x8b418c0a604b0238110087, 0x264112087, 0x324112087, 0x11888841c20cf06482c0118087, 0xe806c032418c0c4053025811c087, 0x25c11e087, 0x27c11e087, 0x2bc11e087, 0x31c11e087, 0xa804c8258124033011e087, 0x33c11e087, 0x4f826412e087, 0x5b826412e087, 0x31c12e087, 0x43a0c6053027c132087, 0xe407101f20e706a0324132087, 0x146087, 0x31c14e087, 0x12c02e0152087, 0x67832418e087, 0x6b832418e087, 0x73832418e087, 0x7201f20e706c0340192087, 0x8801a00b00500238118088, 0x88c1a00b00500238118088, 0x8a41a00b00500238118088, 0x8c41a00b00500238118088, 0x1d00e5066832418c0b0056828011c088, 0xcc03601700a004c8258128088, 0xcc03e41aa0b5050026412c088, 0x7201d00e10648318132088, 0x7c83941b00cd06482d415a088, 0x7201b00d00648318188088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x7201ca0e106c032418c088, 0x7201d00e506c0334192088, 0x7201d00e706c033c192088, 0x324132089, 0x2b413a08d, 0x33415a08d, 0x10e83e01cc0c705f02e016e0a6050027c12c08e, 0x8741fe0e105b827c12c08e, 0x5a8274132095, 0x6a82d4132095, 0x36c0f305c02dc14c096, 0x4460dc05a82b413a099, 0x7c82e416a099, 0x7c82e416e099, 0x7201f20e80680324188099, 0x6c8354192099, 0x708364192099, 0x7c8364192099, 0x679813c09c, 0x70837419a09d, 0x37c17e09f, 0x70837c19e09f, 0x3a41ce0a7, 0x4ba0ac, 0x1620af, 0x6c81680b3, 0x4ca0b4, 0xfc03f41f20e807083601700b5, 0x3900e806c032418c0c4, 0x6a83341920c5, 0x34419a0c9, 0x34419e0c9, 0x3841a20c9, 0x7c83a41ca0c9, 0x36cdb0b07c83a81d20c9, 0x1bd6d8583e41d20c9, 0x72819c0cb, 0x1bd6dc984041f20e1, 0xdeb6c2c1cc0e4, 0x11083f81f80e5, 0x22807f03f01e40ea, 0x6f5b6160eb, 0x5420f0, 0x6f5b7260f3, 0x37ae119, 0x408129, 0x410129, 0x41a129, 0x428129, 0x432129, 0x37ae129, 0x40a14b, 0x37ae14d, 0x40a14f, 0x37ae157, 0x42a161, 0x37ae161, 0x408171, 0x418171, 0x428171, 0x430171, 0x37ae171, 0x438199, 0x440199, 0x444199, 0x450199, 0x462199, 0x4421b3, 0x4581b7, 0x4381c5, 0x4421c5, 0x4381c9, 0x4401c9, 0x4441c9, 0x4521c9, 0x4601c9, 0x4421cb, 0x4381cd, 0x4421cd, 0x4461e1, 0x4601f9, 0xa804b8258, 0x34259e7, 0x347da13, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0x3781af5, 0x366db0b, 0x36c9b0b, 0x3725b0b, 0x6f5b727b39, 0x37adb67, 0x37adbc1, 0x19e9, 0xe106c033c1920c40580230110087, 0x372607e03e01c80d805002780f006002d0120080018008, 0x37ae26512e82a00e406a02780a402a00f, 0x6f5c0aa04d0120050010006, 0x6f5c0d20650148050018006, 0x53019806c030815409a006, 0x4a01f20b904c81a0052024, 0x640300090040, 0x37afaf5d1f09601e00c9054028013208702000c0052018, 0x6b23537a120b803c011e087038819405a029, 0x1bd7d646a6f42408f0438184018008, 0x1bd7d1f09601e00c005c026410e0680328120080018]
def ts : List Step := [⟨0xdebe8f84b00f006002e01320870328120080018,53,0x44004a0054029001c0120025c03281240212048c08100f302a205340a40146006e046007c80d2004e034c06a80c1010a01a00b60067019605cc061816202ba056c042010a0008003c00c813b02bc05c002e015902b401c00378158026203d8041016f⟩, ⟨0x6f5f591a9bd1f09601e00c906302c01500a004c821c0e00690338184052018,45,0x7902d400580010097010c0498091810602a20520015801d0122046004800d201fe01a80658162023c0428005805202e40064002000f00de056009880d5019a036c06c015d0190056c03f80f4007204e40ac815a⟩, ⟨0x1bd7d7a6a6f47c258078032418c0b8050026410e0700320184060018,44,0xee01f404e805e016403440528118014e00bc018003101e0016002d807e00a601540ba80be0176035006a816102c405740ad80f6001600e409c813f017005c80af001900b805640ad0004001e01bc0ac0131⟩, ⟨0xd7a6b1f47c16009403801920c605c02a0140099047021c0e206803080c0048018,18,0x6c809d014a0460053802f006000c4078005b00fc014c02a815d00b805640ad00a2⟩, ⟨0x1ac8d4d8530198071030815405a006,3,0x1d40b68090⟩, ⟨0xdeb83a01c00d8068032418c0a20500238110061,3,0x41805b0167⟩, ⟨0xdebebd3537a3e12c03c01920c605c02801320870320184060018,41,0x1a00120120023007d008801e400a8017012e0240093012502f2046003600cb02ee05d80b900b800a405740ad810a01e803d80020019001601700ac815a00de0560098800f007204e409f815e⟩, ⟨0x6b235361700780344192064030013405a029,9,0x73012e02a40558065024c049c0ae815b⟩, ⟨0x36162580b803c01c0068032018009a027,4,0xb2024c05480ab⟩, ⟨0x6f5f47c25807803301920c606002e01320870340190080018,43,0x804300260208048403e815101da05200160003022e05f0078007e00a6015402b015d02b6042800200190016003c01c813902f602400bd015e02e001c007b0082028801700ac815a00de05600988084⟩, ⟨0x37afa3e12c03c01980c906303001700990438190080018,26,0x1a011702040194065817d02f602400ae815b021405100af006402f405c003800f600de05600988082010801700ac815a⟩, ⟨0x36160f006803241700b005002641180870348180052018,4,0x22e00b403280cb⟩, ⟨0x1bd7d1f09601e00c906303001700990438190080018,50,0x458121012604480a380d00234000c05d80a900b0046403c00ea01d60384078005b00fc014c02a817f021804940bf006402f405740ad8084023c042800200190016003c01c8139028805780b8005c02b20568038006f02b004c407b0082⟩, ⟨0x37afaf412c03c019c0cd064830017009904b023810e0640300100052018,32,0x11e05f0055012b000605540a9814700a603ec07e017f021804940ae815b01080478041010a000801c007b0019001601bc0ac0131001e04e40a20064⟩, ⟨0xcc83981ca0e1068032418e0b805b829814009f04c825811c060,17,0x12202500434090011b015a02c00970117029405180ab014702ae05240870145⟩, ⟨0x6f5f47c25807803241800b804c821c0d0064030013c080018,45,0x7301a602f00c10119021603f40a4000302f801f8029805502ba056c08f010a00080064005800f027203d407c806402f602400c080f701d803c40c0015e02e001c007b0082028801700ac815a00de05600988084⟩, ⟨0x37afa3e12c03c01920c005c026410e064030013c080018,48,0x3e01e4009807d004800240010086020a011401a010b022e05fc03280cb030605ec0518090030201900ae815b0108047808500040032002c0078039028805780b8005c02b20568038006f02b004c407b008201e203b007b8180⟩, ⟨0x1bd7d646a6c5402581240338198061017008003a006,8,0x12008803e804800f202400378158⟩, ⟨0x6f5f47c25807803001700990438120080018,47,0x3f40860125030a052001a8116014a0124022011f003c01e00098016013002e00290184014e020407b80f801d806000ba015e02e004fc0ad8084023c0208085016f0008003c03800f600de0560098801900b805640ad0039⟩, ⟨0xdeb6e4f3cc25807803380e206803381840ae04f02300c0018008,20,0x9002280220051010e007809f013c027400480a101400286026c04d00b50170014804c809c⟩, ⟨0x68f84b00f006383001700990438120080018,60,0xaa04d803f01410304024c08c80900216043007e81480070045c09380640162061c04e00a7018804b404080f701f003e407600f501e202240b08163023c0208085016f000801c007b0019001601bc0ac0131001e0594067013000da01700ac815a01ae05740ad808402bc05800b30186⟩, ⟨0x3920d806802e01600ad050026410e018,7,0x42c019002e029205400a9014f⟩, ⟨0x37ada1212e83c01920c606002e01500990438180080018,52,0x6c009c0b880000282042c09a81360232017c0198063023a032406e80da017e04b40950086020e04080820189022e049c03200b102c20478041010a00080064005806f001e0594067016402c601b402e015901ae05740ad808402bc05800b30167⟩, ⟨0x347c25807803001700990438120080018,38,0xbb8020027c004809b01420286050403080a2016a02e0029018a0310058006b806d02cc06180b1815d02b602100b78082000801c007b0019001601700ac815a00de0560098800f⟩, ⟨0x37adb0bd1f09741e00c906302a013208703080c0052019,37,0xe801e00218094811800b601f800080dd0040014c01e0023007a004809b004c0286050403080a2016a035c036813002ca05980b1811e00080064005806f001e00e80ac815a⟩, ⟨0x6c2c1c00c9063031016a0a6050026412c08e04382040e2061,14,0x9400e801bc03cc0808118016802cc06c814502980538071810a⟩, ⟨0x3591a9b12e85c02c00f0070032418c0c405a829814009904b023810e07103401840b0020,18,0x47010c024a02a00678090009e028003a018d014405740ad806f023c0550071810a⟩, ⟨0x1ac8d4de8f84ba0f0070032418c0b805402801320870340184060019,42,0x9181180252034806a00d8031c04440a5814e01c8038c04300f00004016c03f0023007a010001f805300aa01580b1010a001600e809c813f028805c80c6015d02b6006402e015902b40010007806f⟩, ⟨0x37afaf4d4de8f84ba0f006483181500a004c823810e0700348114052019,38,0x808149014a0548078016b024601f80480118007803fc0638072007c01a805f80be01760028042808602c2047808500f402b2056800c800b00de003c09c815e019603580ae815b⟩, ⟨0x6f5f5e9a9bcf303a01c00c90630288140099047018406001900a8030010006,15,0x7804b8013024c02900bc811600880294003000802b6042801d015e⟩, ⟨0x1a9bd1f09601e00c906302e01400990438184060019,50,0x3e0101004403bc024004a008800780528149012e05e00480152024c04940918179023000500360190010c00080c880cb031e05c80af0066028804ec0c600b802ba056c08500f401ec001000c800b00b801bc0ac0131001e00e80ac815a⟩, ⟨0xd7a83c00d2029,3,0x360035815f⟩, ⟨0x6bd3537a3e10e86602500d806302e015a0a8050026411a0880438114048019,20,0x180240052811000f800ec02a005b020003c80778119021604300ad800f00b805640ad015e⟩, ⟨0x6b23537a3e12e88c41c20c906202e01600a8050027413208703881a0060019,25,0x137007e004408780990200025c074802002d003f8085811e02140010007806f0032017001d015902b4049c08b8149⟩, ⟨0x1bd6d7a6a6f47c25807803841920c605c02c01400990438114060019,49,0x500f401cc04980110174050c049000d027004dc09a00900328043007100ea009604640ca814902a005480a70104023c042807b00040032002c03781580262003c01d015e02ca0338036805c02b2056806b815d02b602180938117⟩, ⟨0x6f5b591a9b12c05c01e00e506482c014008e04381b80d0050,13,0x8c0254024006d00930142058c08f01580262035c0ae815b⟩, ⟨0x1bd6d7a68f84b00f00708300170099043812008a040,48,0x15c0454096012a01ba00f4026019701380264062012d010203e4076019600c8045c09380b702c205bc08f008200e003d80378158026200e8021818b02bc05980b280ce026004c80b1806d00b805640ad00d702ba056c0420086⟩, ⟨0x37adaf4d1f09601e00c0054026410e0610240100052019,30,0xc380a70188020407b80f801f202240c6016102c605bc002000f00e001bc0ac013102b2056800c815e02ca0338098006d01ae05740ad8084⟩, ⟨0xdeb6bd04b020d07803841800990438120080029,22,0x80230330062c0400060026c0010041815c02bc0064037000b00de0560098800f00da05740ad8084⟩, ⟨0x6f5b591a9b12c07202e00f007083241600a004c821c0d004f,22,0x4e0197018804b407600fa020405840730165019c04c0093811702540368050809901ae058c0ae815b⟩, ⟨0x1bc0d646a6c3c017007c83c01c20d805001c40d0067030013c06002d,8,0x15e037c048007b00e6058c0ae815b⟩, ⟨0x6f5b591a9bd1f09604180f006482c0140099043818009e029,43,0x1c4066001b013e017403b00ba033804d403e016e022605580570150033604a806d00e001420264002000b00de0560098800f00c405980b280ce02600370099016300da035c0938117016205740ad8141⟩, ⟨0xdeb6c2c4ba0f906c033c1920a004381980c004e,21,0x12f012802b00ab0151029e025407d012c025403980990163024e02c405d00c4019c05940b08130⟩, ⟨0x1bd6d7a6a6c4ba17007803601920c005802a0140087033018009c029,31,0x15c053000e026a029402f808d00c601d006e80da033c01d805d016102c60478005806f001e05980b280ce00da035c058815d02b6025c0af0167⟩, ⟨0x6f5b5e825807803001320870300120080029,40,0x238046404b010b0218039c0a9014e029e041c05f80c0033e03b804b8081033a05040cd0117024e02c4032011e02b004c4073016f02b20568041815c02bc01b8041016402c605740ad8084⟩, ⟨0x37adaf412c03c01800990438120080029,25,0x800098062c0308199014402d402901a001ae01b40b1815d02b60210037811e02b004c40ac815a010605700af006e⟩, ⟨0x6f5c4b00f0060026410e0680308120080029,48,0x13c02e405e80c200b400a404400500050013404d0098014e020407c00f9011200a8020019203160200029805602ba056c0420082027204f409f806e00c402e0029015902b4020c0ae015e00cc0510005800f00de0560098816f⟩, ⟨0x1af412c05801f20f0060026410e06603201840a004802000e405200f,36,0x90013804800440134040c00f00a7017801f004080f801f200ec0200192031602000ae815b01080208031011e02b004c405c005202b20568041815c02bc039408c016f⟩, ⟨0x37afaf412c03c01800b804c821c0fc07c03881b00c204802000c0048008,36,0x2d2011c044004e0088026800f00a70082020407c00890324062c0b1815d02b60210041013d027e02e00b780a2002001480ac815a010605700af0004001e01bc0ac0131⟩, ⟨0x6f5f5e9ac707403601920b9053026411c08703080e006e0350120064018008,10,0x7c00e8014e02180108002000e0108099800f⟩, ⟨0x37afb0b15009904b024807403601920c7050023811008703301900c202e,10,0x5b0108024a01e405e00f701f202e007a0167⟩, ⟨0x1bd7d7a6b1f47c2a012c03e41d00c905c8298140099047021c0cc06403080e0048008,23,0x1e4093012502f2069801c81a500fc01f009080180228044c0ae8139017003d00728004001e01bc0ac0118⟩, ⟨0x6f5c4b00f0060026410e0710308120080029,48,0x34802d006500b3009a029c020808101f006480c581a700b601500d18010014401b0034806702ba056c0410139027e01b803100b800a4056400581720008003c0378158026200640ad008302b805780330144010805bc06581a2⟩, ⟨0x6f5f5e825807803001700a804c821c0e00690308120080030,30,0x150028013401c806300a7018a010404080f801f202240c9018b02ba056c0420082027204f40378158026205640ad008302b8057807a016f⟩]
def os : List (Nat × Nat) := [(372,0xdebe8f84b00f006002e01320870328120080018), (373,0x6f5f591a9bd1f09601e00c906302c01500a004c821c0e00690338184052018), (374,0x1bd7d7a6a6f47c258078032418c0b8050026410e0700320184060018), (375,0xd7a6b1f47c16009403801920c605c02a0140099047021c0e206803080c0048018), (376,0x1ac8d4d8530198071030815405a006), (377,0xdeb83a01c00d8068032418c0a20500238110061), (378,0xdebebd3537a3e12c03c01920c605c02801320870320184060018), (379,0x6b235361700780344192064030013405a029), (380,0x36162580b803c01c0068032018009a027), (381,0x6f5f47c25807803301920c606002e01320870340190080018), (382,0x37afa3e12c03c01980c906303001700990438190080018), (383,0x36160f006803241700b005002641180870348180052018), (384,0x1bd7d1f09601e00c906303001700990438190080018), (385,0x37afaf412c03c019c0cd064830017009904b023810e0640300100052018), (386,0xcc83981ca0e1068032418e0b805b829814009f04c825811c060), (387,0x6f5f47c25807803241800b804c821c0d0064030013c080018), (388,0x37afa3e12c03c01920c005c026410e064030013c080018), (389,0x1bd7d646a6c5402581240338198061017008003a006), (390,0x6f5f47c25807803001700990438120080018), (391,0xdeb6e4f3cc25807803380e206803381840ae04f02300c0018008), (392,0x68f84b00f006383001700990438120080018), (393,0x3920d806802e01600ad050026410e018), (394,0x37ada1212e83c01920c606002e01500990438180080018), (395,0x347c25807803001700990438120080018), (396,0x37adb0bd1f09741e00c906302a013208703080c0052019), (397,0x6c2c1c00c9063031016a0a6050026412c08e04382040e2061), (398,0x3591a9b12e85c02c00f0070032418c0c405a829814009904b023810e07103401840b0020), (399,0x1ac8d4de8f84ba0f0070032418c0b805402801320870340184060019), (400,0x37afaf4d4de8f84ba0f006483181500a004c823810e0700348114052019), (401,0x6f5f5e9a9bcf303a01c00c90630288140099047018406001900a8030010006), (402,0x1a9bd1f09601e00c906302e01400990438184060019), (403,0xd7a83c00d2029), (404,0x6bd3537a3e10e86602500d806302e015a0a8050026411a0880438114048019), (405,0x6b23537a3e12e88c41c20c906202e01600a8050027413208703881a0060019), (406,0x1bd6d7a6a6f47c25807803841920c605c02c01400990438114060019), (407,0x6f5b591a9b12c05c01e00e506482c014008e04381b80d0050), (408,0x1bd6d7a68f84b00f00708300170099043812008a040), (409,0x37adaf4d1f09601e00c0054026410e0610240100052019), (410,0xdeb6bd04b020d07803841800990438120080029), (411,0x6f5b591a9b12c07202e00f007083241600a004c821c0d004f), (412,0x1bc0d646a6c3c017007c83c01c20d805001c40d0067030013c06002d), (413,0x6f5b591a9bd1f09604180f006482c0140099043818009e029), (414,0xdeb6c2c4ba0f906c033c1920a004381980c004e), (415,0x1bd6d7a6a6c4ba17007803601920c005802a0140087033018009c029), (416,0x6f5b5e825807803001320870300120080029), (417,0x37adaf412c03c01800990438120080029), (418,0x6f5c4b00f0060026410e0680308120080029), (419,0x1af412c05801f20f0060026410e06603201840a004802000e405200f), (420,0x37afaf412c03c01800b804c821c0fc07c03881b00c204802000c0048008), (421,0x6f5f5e9ac707403601920b9053026411c08703080e006e0350120064018008), (422,0x37afb0b15009904b024807403601920c7050023811008703301900c202e), (423,0x1bd7d7a6b1f47c2a012c03e41d00c905c8298140099047021c0cc06403080e0048008), (424,0x6f5c4b00f0060026410e0710308120080029), (425,0x6f5f5e825807803001700a804c821c0e00690308120080030)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 372 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1c10e046da3671b20d5c6302fb1790bac5d02d01648b2057e2be15e8aec57428414109784a825311c08a444021b10c07643a61bb0d006302ce13308a84141c60d405782b814609d04d8268132093048011808a044018009404202000f807802c0110040018004001 else (if page<2 then 0x48ca3211108863fd9fa8faa7d23c99da8eaa7523a51cd4e4a71f3891b2cd806b33591aa8d526a63529a90d4066632f1898c2a60730317f0be65d12d39694b485852a114aca5452629294589d84ea274939c9c048f240916088443e21a907c8284071fd0fd07683a7 else 0x733b971cb4e4f71fb8d9c50e24711b851bf6df26f83785bb8db46d73691b12d786b23541a94d3b67eb3d99cacc1660326d906c7b63d31d98dec5962c314d8a0c4f62530f181cc0a5f5af6d7b4bcc5deae81716b835c02d41580aaa5542a8953ca004fea7012f694b)) else (if page<4 then 0x89f44be25b12c895c46621910b88543f21ed0e8869c30617f0b885ac2aa1530a8853428a14308f845c1fa0f5069832c1820bf01f8074019ffafcf7e6be9df44f947c8be41f1af8b7c4bbfddfaeea772bb71daaec57603ab1d42e9c74d3a49d08e7f73db9e1cd8e6a else (if page<5 then 0xb5edaeed4968cb45d9fec5762ab14d89ec4d625b0c57fabe15e7aef56fab655aeaa054faa75536a9654a6a514f4a73d19e8c1454a1e506279931d98dcc025c92d996c4b5a5a52ca9634a624b9231917476a39d1bf8d7c5de2d916b8b4459e2c515e8aac51e28b142 else 0xced675f3a99d3ce8e61b1a58b8c50e2130eb86ac1bdfb2fd77e9bf45f9efcd7e5bf25f86fc17dfbef5f62fad7cabdede4aec7762baedd6eeb3758babdd5ae9774ab9adc9ae05700b7fdbfadfb6d6b6adb52da56d0))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 39, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6125 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 359) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6125 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6125) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (i-0) := by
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
theorem origin2Pg359 : ∀ k : Fin 1, 6172 ≤ seedRef (359+k.val) ∧ seedRef (359+k.val) < 6226 ∧ seedMask (359+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (359+k.val)-6172) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 359 ≤ i) (hi : i < 360) : 6172 ≤ seedRef (i) ∧ seedRef (i) < 6226 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6172) := by
  have h := origin2Pg359 ⟨i-359,by omega⟩
  rw [show 359+(i-359)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6172 ≤ i) (hi : i < 6226) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-6172) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 6172+(i-6172)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-6172) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg360 : ∀ k : Fin 4, 6226 ≤ seedRef (360+k.val) ∧ seedRef (360+k.val) < 6310 ∧ seedMask (360+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (360+k.val)-6226) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 360 ≤ i) (hi : i < 364) : 6226 ≤ seedRef (i) ∧ seedRef (i) < 6310 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-6226) := by
  have h := origin3Pg360 ⟨i-360,by omega⟩
  rw [show 360+(i-360)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6226 ≤ i) (hi : i < 6310) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (i-6226) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 6226+(i-6226)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt3 (i-6226) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg364 : ∀ k : Fin 2, 6310 ≤ seedRef (364+k.val) ∧ seedRef (364+k.val) < 6378 ∧ seedMask (364+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (364+k.val)-6310) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 364 ≤ i) (hi : i < 366) : 6310 ≤ seedRef (i) ∧ seedRef (i) < 6378 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-6310) := by
  have h := origin4Pg364 ⟨i-364,by omega⟩
  rw [show 364+(i-364)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6310 ≤ i) (hi : i < 6378) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (i-6310) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 6310+(i-6310)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt4 (i-6310) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg366 : ∀ k : Fin 1, 6492 ≤ seedRef (366+k.val) ∧ seedRef (366+k.val) < 6560 ∧ seedMask (366+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (366+k.val)-6492) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 366 ≤ i) (hi : i < 367) : 6492 ≤ seedRef (i) ∧ seedRef (i) < 6560 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-6492) := by
  have h := origin7Pg366 ⟨i-366,by omega⟩
  rw [show 366+(i-366)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6492 ≤ i) (hi : i < 6560) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (i-6492) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 6492+(i-6492)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt7 (i-6492) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg367 : ∀ k : Fin 5, 6560 ≤ seedRef (367+k.val) ∧ seedRef (367+k.val) < 6619 ∧ seedMask (367+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (367+k.val)-6560) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 367 ≤ i) (hi : i < 372) : 6560 ≤ seedRef (i) ∧ seedRef (i) < 6619 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-6560) := by
  have h := origin8Pg367 ⟨i-367,by omega⟩
  rw [show 367+(i-367)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6560 ≤ i) (hi : i < 6619) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (i-6560) := by
  simpa only [show 6560+(i-6560)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt8 (i-6560) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6619, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State8) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs364 : i < 364
  · by_cases hs359 : i < 359
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs360 : i < 360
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
  · by_cases hs366 : i < 366
    · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin4Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs367 : i < 367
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
theorem osLen : os.length = 54 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh9) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 54, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<54) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<54) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State9]
  by_cases h : i<6619
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6619 < 54 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6619) hj
    change Sat f (wantedMask (i-6619))
    rw [q]
    exact outGood f good _ hj
