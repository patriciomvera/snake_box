import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x43204e017007801e006, 0x8440a00300100038018008, 0x6f5c0c204f0178080018008, 0x1ac6108823c10e0710180080018008, 0xcc6046013005801c0080028008, 0xd4d04a015008701c0098048008, 0x42009, 0x8240b803c010007402800c, 0x8540b803c010007402800c, 0x1ac8d4d853019c0cc036017008800c, 0x4200d, 0x13405a01f40f203801a80b4048014, 0x9a02d007803801a80c8048014, 0x13405a01e40ca03c01c00d405a014, 0x12a015, 0x8540bc03e017808003e016, 0x1b807c032017, 0xfc03e017, 0x3b80dc066017, 0x1a9c0600260080018, 0x1a9a0cc036014009604a022010e018, 0x11883601700b5050026410e018, 0xcc02e014009904b0250110018, 0xcc03541700a004c8258110018, 0xcc03601700a004c8258110018, 0x6630130018, 0x492018, 0x3c80e4052019, 0x50018008002080dc05e019, 0x3c8104072019, 0x12e050013208003c810407c019, 0x679803c01c, 0x33d00a8051027005001c, 0x679813801c, 0x2080f405a01d, 0x2080f406a01d, 0x3e817409a01d, 0x1f80f806701f80d805c01e, 0xcf3028813c01e, 0x679813801f, 0xa0030010007d02080d4052020, 0x97428008002080d4052020, 0xa003000fe07102080e005e020, 0x97428008003c810406a020, 0x50018008002080f0070020, 0x50018008002080f8070020, 0x50018008002080f8078020, 0x12c0500100079036810407c020, 0x33d00a80510104050021, 0x62021, 0xa2021, 0x67980c2021, 0x142021, 0x4a01e20b10328104052024, 0x361413404e826412a07901e00e006a024, 0x5480e4052025, 0x14a025, 0x3380bc052027, 0x1a40ce027, 0x1bc0ce027, 0x1dc0ce027, 0x14e027, 0xd4d02a010e028, 0x5c02a410e028, 0x6a01d00a90530290110028, 0x33d00a80510278138028, 0x6798150028, 0x6798162028, 0x4b2028, 0x6f5c0fa079032811005a029, 0x12400e4062029, 0x3c80e406a029, 0x3c80e406e029, 0x3c8104072029, 0x25c03c8180072029, 0x3c81a4072029, 0x5200ca0580278124088029, 0x348194092029, 0x3c81a4092029, 0x3881a40ca029, 0x3881a40ce029, 0x3c81c40d2029, 0x684815802c, 0x6a6815802c, 0x684816202c, 0x4ba02c, 0xcf3050018008002080e005e02d, 0x2080f406a02d, 0x6a682800c005a020007002d, 0x3e810407a02d, 0xa603300ca05c028013408802d, 0x3e81c40da02d, 0x56829411a02d, 0x5682ac11a02d, 0x1a14cf386b817c0b7055023810e02e, 0x34241ae07582a410e02e, 0x6b81dc0af055029811c02e, 0x6b81dc0be057829811c02e, 0x684815c02e, 0x3f810407e02f, 0x10007103581a00a0030, 0xb802000e206e03601a00a0030, 0x82031, 0xda03d01780b805a8290128034, 0x6a683680f305e02e0148034, 0xd20684c168034, 0x68f8168034, 0x4ca034, 0xcf3050018008003f8104070035, 0x3c8104072035, 0x3c81d40ca035, 0xd20684c16c036, 0x68f816c036, 0x3c8104072037, 0x3f810407e037, 0x3c81dc0ce037, 0x3f81e40ee037, 0x16e037, 0x42008003c81c80d406802c00fc07a038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x2f008003c81cc0b0038, 0xd4d67982800c005a02b0100038, 0x172039, 0x1f40da03d, 0x1f40ea03d, 0x17a03d, 0x81410007f03b01b80bc03e, 0x1fc0ee03f, 0x17e03f, 0x1a9c0640300090040, 0x7e03000fe040, 0x18a045, 0x6a68190048, 0x3c81a40ca049, 0x3c81a40ce049, 0x3591a9b11083b01c80d0065032015a04c, 0xd646a6c19804c, 0x1ac8d4d87381dc0de068032811c04e, 0x5580fe06702c015c0a404f, 0x358c0e806c02c015a0a0044021c0e2051, 0x5480a8053, 0x35e80e106c82640ac054, 0xd7a6b1c1a8054, 0x6c281a8054, 0x3e81e40ea055, 0x1aa055, 0x6c281ac056, 0x3c81dc0ce057, 0x1f40ea05d, 0x1ba05d, 0x1be05f, 0xf003841bc0dc06c0340140060, 0x8083841be061, 0x9601c2061, 0x1b9203901a80cc064, 0x1fc0fc07c01e00cc064, 0x1b0b07f03f00cc064, 0x8083c4162064, 0x1b0b07301f80f8065, 0x1ca065, 0x1bc0d2067, 0x3f81e40ee067, 0x1ce067, 0x372407903901c40d4069, 0x37ac06b, 0x542070, 0x8083c41de071, 0xdeb03f81f8073, 0x1bc007e03e00f8078, 0x1b9308083c41c2078, 0x1bd607f03f00fc07c, 0xde06e4c1f807c, 0x6f041fc07e, 0x202081, 0x264112087, 0x2a4112087, 0x970112087, 0x116087, 0x7403841ae0c9053025811c087, 0x27c11e087, 0x29c11e087, 0x2bc11e087, 0x37c0fe06002fc11e087, 0x31c11e087, 0x33c11e087, 0x126087, 0x5b826412e087, 0x6b82dc12e087, 0x31c12e087, 0x4620de05f027c132087, 0x3cc1d00d70680324132087, 0x88c1c20cf05f02dc13e087, 0x146087, 0x5b82a414e087, 0x31c14e087, 0x7201e20d806b8324152087, 0x67832418e087, 0x6b832418e087, 0x7201d00d806b8340192087, 0x88c1a00b00500238118088, 0x8a41a00b00500238118088, 0x118834015a0a9050027411c088, 0x19806b83541700b5050026412c088, 0xd403a01700b00548298148088, 0x7201b00d00648318188088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x221070833416a0ad04f026412408a, 0x22804f027012408a, 0x22207403601a00c9063028812408a, 0x8841b80bc050027412808c, 0x11e08d, 0x2b413a08d, 0x33413a08d, 0x12c88841fc0fc079033419008f, 0x7501e80dc06c0354188094, 0x5a8274132095, 0x36c0f305c02dc14c096, 0x7581ec0de06c035c18c096, 0x492098, 0x5c82d4152099, 0x5c82dc152099, 0x5c82dc16a099, 0x708364192099, 0x679813c09c, 0x13e09d, 0x7083741aa09d, 0x5f82dc15e09f, 0x70837c1ae09f, 0x67981c20a1, 0x6a681c20a1, 0x4440f207503981c80a2, 0x6a01e20c905c02a414c0a4, 0x5a82b41520a5, 0x7482d41520a5, 0x4b20a8, 0x5c82dc16a0a9, 0x3900f106c032418c0a9, 0x7883a41920a9, 0x1d60ab, 0x4ba0ac, 0x3c41620ad, 0xa804c825812403381980ae, 0x3dc0fe077839819c0ae, 0x3ec0fe07c03dc1cc0b6, 0x8083c41c20c1, 0x1c407203301900c5, 0x1c407203501980c5, 0x1d60cb, 0x5401f007883ac1d00d0, 0x3c41c20d1, 0x7083641ae0d5, 0x8083841ba0d9, 0x8083841be0d9, 0x8083e41e20e1, 0x8083f41e20e1, 0x8083fc1e20e1, 0xd7a84041e20e1, 0x11083f81f80e5, 0x1d60e7, 0x11083f81f80e7, 0x8083c41da0e9, 0xa842020e9, 0x22307f03f01e40ea, 0x22807f03f01e40ea, 0x22c07f03f01e40ea, 0x1da0eb, 0x1de0eb, 0x1ee0f3, 0xdeb6c2c1fc0fc, 0xdeb6e4c1fc0fc, 0x41a119, 0x42a119, 0x37ae119, 0x41a129, 0x422129, 0x37ae129, 0x41a135, 0x408141, 0x410141, 0x418141, 0x420141, 0x428141, 0x432141, 0x37ae141, 0x422149, 0x37ae149, 0x37ae14d, 0x42a153, 0x42a157, 0x422171, 0x37ae171, 0x41a179, 0x428179, 0x430179, 0x37ae179, 0x438199, 0x440199, 0x444199, 0x450199, 0x45a199, 0x462199, 0x4521a9, 0x4401af, 0x4461af, 0x4521af, 0x4581af, 0x4421b5, 0x43a1b7, 0x43a1bf, 0x4421c5, 0x4521c9, 0x4601c9, 0x4521cf, 0x4421d5, 0x4501d7, 0x4501e1, 0x4521ef, 0x4521f1, 0x43a1f7, 0x4501f7, 0x9704b0248, 0xa804b8258, 0x542259, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x3725b0b, 0x21803f01f00e406a, 0x20503901a80cc064, 0x21103901a80cc064, 0x6a68180040, 0x92009, 0xd4e68fc190048, 0x3535a3f, 0x19e8cc682a0144028, 0xd4e68fc180040, 0x679b31a0a2, 0x384142018, 0x6a6803c01c, 0x6f5c1e207102c0124070029, 0x52009, 0x20d05402600d005801c00a4040019, 0x3539a41, 0x6c2839c0ee070835c10e04e, 0x1010788384042019, 0x6a68180021, 0x12c02e0152087, 0x1ac8d4d8338198051, 0x1bd607f03f01f0078, 0x353424807f03f01f00c004001e00c0038, 0x1a9ad2003841ae0d006302c0118088043810407e01f, 0xa804c825812403c41d60e106c03181700b705a826410e018, 0x1a9a11405002500fe07c03ac1c20d806002dc16a0990438200070029, 0x6a6845822108083c41c20d805c02b414809d04c825810e034, 0x372407903901a80d2029, 0x19e6118834015a0a9050026412e087, 0x6a68168034, 0x6a6816c036, 0xd4e0300130021, 0x1a9c0588180080029, 0x19e8044821c050018, 0x2900710340160092044, 0x2500a803400e0052024, 0x4a015006801c00c0052026, 0x4a00d003801800a404c024, 0x46013005801c0080032016, 0x4600b0038010006402c014, 0x46013005801c0080032014, 0x4a015006801800a404c024, 0x4a01500790328104052024, 0x6a682800c004001f407001d, 0x6f5c0fa04d016808003a014, 0x8a41e20cd056828011c088, 0x6a6813208702080fc07a028, 0x8c01600ae03701a8080032014, 0xd8585201cc0e4034016009a049, 0x1a3e08c02d816805802b8080032014, 0xf607903841ae0c6053027c110087, 0x28011806002000b004101c007c032014, 0x10e007, 0x7401a006, 0xb401a006, 0x9401a006, 0x11402a006, 0x11404a006, 0x9402a006, 0x32813408a006, 0x3280a404a006, 0x1680a404a006, 0x2a812408a006, 0xe806402a006, 0x1a806402a006, 0x3280b404a006, 0x1a80a404a006, 0x1a80b404a006, 0x1a807402a006, 0x6f5c08802400a0030010006, 0x4460dc05a82b413a099, 0x8a41ae0cf0530258110087, 0x74035c1a00c9053026411c087, 0x7083601a00b805a82c015a09d04c825811c087, 0x11683a01c80d806a03401920b0056828011c088, 0xdebeb2353622906802c015a0a80500274110087024810405000c, 0x101078838410e059, 0x3539a3e08c03001720b70548160070006, 0x6f5f5399e606002d813008002c00e0040006, 0x3616101078838410e038, 0xd4e68fc1f00e106802f81700b705a82c010e079034819c050018, 0xfb06d81fc0f8073032418e0be05c02dc12c087, 0x36179e708083c41cc0e106482f810e068, 0x1b0bd6468fc4600fe07e03e01e20e6068032017c0b805b82b4140096044021c0d0058]
def ts : List Step := [⟨0xd85e79c2020f107082f810e067,48,0x8202f806c80fe002c005409701a10340067807d810001fe04040cd015802de01a403680bb00de01c400c8155028c05200ae80c1007e01ec07900f10284006800e8044009205580a3814501ec05280a60102015405340ce80a3⟩, ⟨0x19e80a003f81a00c005f82e016a0b0050025810e08002080a0040018,22,0x5b8136019204a4096001601b203540100022005c02040b7801902aa030401f805501e2050800d0044⟩, ⟨0xd646a6c29814007083401800b805a82c012c08704001e40ca04101f00a0040018,38,0x481890172025804480c901a60340096012a002c036406a80e20040008803f002f005c02c805d015802de00640aa8146029005740a500c1007e03c40c20055028400680220182⟩, ⟨0xdebeb2347e19908083901c20d005a82c015a0a80500274132088043810405000c,21,0xf8019a02e007e80e302a60324068019403320354071014a016402e80aa012b026e04a809c012c⟩, ⟨0x1b0bcf386642020f107082f810e03f,64,0x48027c02d006303120178044805d02c405ec06400c00168010401001a502640414095812c025403ec090010e02a805600b7806f00e201a4036801902aa05180a4015d018200fc03d818400aa060807900f10284006800e8044009205580a3814501ec05280a60102015405340ce80a0013a06880800101⟩, ⟨0x6c2f3ce101078838410e020,60,0x32605480c60153011e03800070017003000580d301a4031e02740d101a301e406100788055017600640a1006900de055401f816f0088056000d006d00e2012400e814902ac05500a3814501f602b807b0146029005740a5014c020403040c100aa029a0474090010e0202040003d819d⟩, ⟨0xcf302e010e028,2,0x21003f⟩, ⟨0xdebebd03300e106002e014009904b022008002400c0030010006,13,0x18c0104064c04780e0001c005c00c0016029405300a48151⟩, ⟨0x6c2f5902210a403b01cc0e406803281900c005681a00b0040,5,0x17e011002080a50151⟩, ⟨0x6f5f591a9bcf308a41e20e106482e016a0b0056826412c08703e811405a020,15,0x5e80108089032e05ec05c00cd030c021007d818201cc02bc09c00e0⟩, ⟨0x1b0b08083c41c20b5054026410e020,68,0xc002d80310039013a01140d581aa01e003e4086010b0214036809a8132020a040c0968129025804a80d4803d02ee062c0c200f100aa05b80a1009a01d803ec0c1019a022a047c08700e602b6012c0a88147008c006800d80ac015a020c0808100015e02ec0380156009203d80a5014c020401200d401a700f60674055014d⟩, ⟨0x1b0b0cc84041e20e1054825810e020,58,0x4500020132035c0c2004a01120148078817e0354020807780fa00be03e4086010b0214036809a813f027404c80828103025a04a4096012a01f606080cd011f021c0404080015b009605440a380c200e0055802480f60294053008100480350069c055014d0288058403d819d⟩, ⟨0xd8584041e20e105a826410e020,31,0x840c180d9035200580d68037035806080870101020003980ad801b015e02ec0380156009203d80a5014c020401200d401a700f60674055014d⟩, ⟨0x3616101078838410e020,17,0x1ae002601a80ab0047003601240d401a701ec05280a601020154053403d819d⟩, ⟨0xd85eb204582210db06a02020fe07e03c41a00c005c02dc16a0b005682a412c08804381a00b0040,13,0xf90354041808500e90198036807500c2023e04380818105⟩, ⟨0x6c2c540101078838410e029,72,0x1c80384079819702f6067c05c00c502cc03fc00d006b028003b007001aa01f2042c08500da007a05dc0d8012f025805b80350047022a00c409a8129025a0414081812a0352062c02a800a017601c002400af02be001801a007b030403c40250033028a051c0ab0049009602a80a6819d023e04380808100033403ec0b681af01ec05280a60102⟩, ⟨0x3616101078838410e029,75,0x274022803b01080194067005b020e02980d880e0035403e4085810a01b400f40bb81b0026a04bc09c0105020604b4094812c025406a40c580f100aa05b80250033015802ec0a280ad00e0051c035008302ac011c024804b009003ec0570182033402a80a68115023e04900870101020001ec0ce803100640028003003402be02bc0b681af01ec05280a60102⟩, ⟨0x1b0b08083c41c2087,18,0xa38156028a00c00d4003f036406bc03d819d01ec05180a4015d0294053008100c1⟩, ⟨0x361422907403601a00c906002b414009904382000b0028,38,0x88017f0232006801601420324008c02a802100b8035406480400170030c04980cf018e04bc09c018202a20580022004300f602c006f006a01ba06a00a28147007c05500a4814b⟩, ⟨0x6a6b4801d607f03f01ec0e8070835c1a00c906002981320960438200050019,32,0x2360070007801002ca017c0988026012e035008400d20300036c0cb00bf018c02c805d00c102a2058002180b000e003780d40145028e00f80aa00e0⟩, ⟨0x8083d81e20e106b832415a09904b021c050019,31,0x34406500b501ca04e40da80db01880318080010102ba05280a60102016402e8058013c03680380077803e01ce05240a581b3033403d805700fb⟩, ⟨0x4041ec0f1070832415a09904b021c050019,34,0xbe002c003c00ac08d8163022204480be8093036c0638057010001fe04040c1019a02a2058007b007b00e0037803500dd035005140a3803e02a805240a581b3⟩, ⟨0xd8508a01fc0fc07c03841b00d0060026412c0870400160050018,56,0xfe025c050809800f002580390074000e05400a70021001a002c01b00a8014a0458092811c0230045c08e811a0232015c0c8818400560154007014202c8005000d018202a2039c0b0009a008801ec058007001bc01a806e81a8028a051c01f01540292052c096013d⟩, ⟨0x10107883841920ad04c825810e028,27,0x41008480f5021a06dc0dc0141036803ec057010001ec03fc080819a01ce03780d40145028e0550077803e0292052c0d980e0⟩, ⟨0x1a9a12c03f81f80f806002d015808002c00e006e006,30,0x90078001805d4052018e02c602a008780a5022c049408800a60034047408c80570322050c0a1007a00a603c40a88160028a051c0350154⟩, ⟨0x6a682800c004c821c100028,10,0xbe002c005a05440b0007b035005140a38154⟩, ⟨0xbc02000f206702c0124070037,3,0x1e00438073⟩, ⟨0x6e482f008003c81c80d405802480e006e035,5,0x77010c01b804d81bc⟩, ⟨0x2020f1070826410e028,40,0x27203b80b500bd0372038004281bd02c602a008780a5024a047408c81bb037401a803800dd01bc03ec057010001ec03fc08081820334039c022003e00f606a00a2814702a805240a581b3⟩, ⟨0x37ada9a0a003f81f80c004000e006e02d,7,0x2ac02c8072005800b40a88160⟩, ⟨0x1a9cd4d03f81f80c004c02000b003801b80b4032006,14,0xf8010031a05d00bb0110023206fc0ce007502c005140a38154⟩, ⟨0x101078838410e028,33,0x11b022201600cd80ed02d8070002a8142003203700df007b007c06a002200ae020003d8080814a029804080c1019a02ae05140a381540292052c0d980c1⟩, ⟨0xd4e68f82820fe07e03e01800b905b82600b00380148080032006,10,0xae01690336058c054010f014a044008e8119⟩, ⟨0x19e608c02600b003f01c0080032006,5,0x1f002206340ba0176⟩, ⟨0x1a9cd1f66301fc0fc07c03001720b704c02000b004101c00a4040006,20,0x15601f4040007700f005a409301630150043c05281110224070c016002d038400640a28147⟩, ⟨0x33cc14007f03f01f00c0054020008203801a80a4048020,12,0x2e2014408a80a9014c02ac056814300d800a001480ec⟩, ⟨0x19e607f03f01f00c0054020008203801a80a4048020,10,0xb4817102c602a008780a50226047408c81c5⟩, ⟨0xd4e68fb3180fe07e03e01800b905b82000b004101c00a4040006,8,0x38c064003500df01bc07100a28147⟩, ⟨0x19e607f03f01f00c0054020008203801a80a4040006,2,0xe30190⟩, ⟨0xa083f81f80f805400e0052024,9,0x16902e2058c054010f014a044c08e8119⟩, ⟨0xdeb03f81f80f805402000b003f01e80e0052024,8,0x22805c403b016902c602a008780a5⟩, ⟨0x4041e20e105c02a013209604381e4070024,42,0xcb80b600420188011005601e201540a180e0014c021404f0051009c05e007d80ec02d607200a2814702a806080b88115039400b001681c902c005440a4814b036603d80cd010101fe040005701c1⟩, ⟨0x101078838416e0a804c821c070024,53,0x197016c0084031002200ac03c402a80e002860214053004d006a013c04e01cb017603ec0e38157018205280a6010201d805ac0e40145028e05500c1003a02e2001408a81ca005800b40e4816002a203d80cd010101fe0400057015b038205240a581b3⟩, ⟨0x8083c41c20b7054021c070024,26,0xc81c3039804480e5002c005a0724057010001fe04040c1019a02a2058007b0157028a051c0aa0149029606cc06081c1⟩, ⟨0xd4d05002500fe07e03e01dc0e106c03001700b7054029013208e04382000f80780388190070029,32,0xd003a00b38103026804c4099013000c2018801e802a02e402b402800a301520270060806602d607200a2814702a80608040802d00fc00b00a88160⟩, ⟨0x1bd70a004041e20e105b82a010e038,64,0x78054003c017200ec01900288079039c023005a017901c000980ac8085030205680940112022a039c03301c702ae0514060819a02940530081010101fe040001c01880314014802a014702a802c400d00dc0284041c05380a6028601540c581cd03820608076002d0058054405701600292052c0d980f6⟩, ⟨0xa004041e20e1054021c070036,93,0x920330040c046808b004a01f0099813002440484000002700ca00040308126024e024c0cb808c00c401e005980e0007600e401e003d010a05c80b800030246045008f0076013605a40b180a8021e02940e78081005800b407d80e700cc056c0e38157018206680a5014c020405ac0e4014502c0054408080ff01ec04000570185030e06280290054028e05500588107017603700a100a7014c050c02a818b039a05b00a4814b036607040c100ec⟩, ⟨0x4041e20e1054021c070036,31,0xf003c017202d2053c0b180a8021e02940928113022e047408c81d003140734057010001fe04040c1019a00cc054407b01c102d805240a581b3⟩, ⟨0x14108083c41c20b7044021c0ce038,64,0x2d004b4095002101960020047009002d601480020095012201f405e0190031606200c280380156024c0b980a2012800f0073806602b6071c0ab8145028e03040b0015102a805240a581b3030405280a6010201ec046c088011300f001dc0b4810f0150070405280ae0334049408c8163023a03fc0800101⟩, ⟨0x33214808083c41c20d806b82b81520a604b021c0ca044,20,0x9802140af00c401e8065409f013a02700414096012a020004040cd0149029606cc0e080b0⟩, ⟨0x22107a03901c20d706a82f01700b5054829814009d04b025010e034,13,0xb301ee03ac06b00d400ce03600698137026804ec07e00e3⟩]
def os : List (Nat × Nat) := [(418,0xd85e79c2020f107082f810e067), (419,0x19e80a003f81a00c005f82e016a0b0050025810e08002080a0040018), (420,0xd646a6c29814007083401800b805a82c012c08704001e40ca04101f00a0040018), (421,0xdebeb2347e19908083901c20d005a82c015a0a80500274132088043810405000c), (422,0x1b0bcf386642020f107082f810e03f), (423,0x6c2f3ce101078838410e020), (424,0xcf302e010e028), (425,0xdebebd03300e106002e014009904b022008002400c0030010006), (426,0x6c2f5902210a403b01cc0e406803281900c005681a00b0040), (427,0x6f5f591a9bcf308a41e20e106482e016a0b0056826412c08703e811405a020), (428,0x1b0b08083c41c20b5054026410e020), (429,0x1b0b0cc84041e20e1054825810e020), (430,0xd8584041e20e105a826410e020), (431,0x3616101078838410e020), (432,0xd85eb204582210db06a02020fe07e03c41a00c005c02dc16a0b005682a412c08804381a00b0040), (433,0x6c2c540101078838410e029), (434,0x3616101078838410e029), (435,0x1b0b08083c41c2087), (436,0x361422907403601a00c906002b414009904382000b0028), (437,0x6a6b4801d607f03f01ec0e8070835c1a00c906002981320960438200050019), (438,0x8083d81e20e106b832415a09904b021c050019), (439,0x4041ec0f1070832415a09904b021c050019), (440,0xd8508a01fc0fc07c03841b00d0060026412c0870400160050018), (441,0x10107883841920ad04c825810e028), (442,0x1a9a12c03f81f80f806002d015808002c00e006e006), (443,0x6a682800c004c821c100028), (444,0xbc02000f206702c0124070037), (445,0x6e482f008003c81c80d405802480e006e035), (446,0x2020f1070826410e028), (447,0x37ada9a0a003f81f80c004000e006e02d), (448,0x1a9cd4d03f81f80c004c02000b003801b80b4032006), (449,0x101078838410e028), (450,0xd4e68f82820fe07e03e01800b905b82600b00380148080032006), (451,0x19e608c02600b003f01c0080032006), (452,0x1a9cd1f66301fc0fc07c03001720b704c02000b004101c00a4040006), (453,0x33cc14007f03f01f00c0054020008203801a80a4048020), (454,0x19e607f03f01f00c0054020008203801a80a4048020), (455,0xd4e68fb3180fe07e03e01800b905b82000b004101c00a4040006), (456,0x19e607f03f01f00c0054020008203801a80a4040006), (457,0xa083f81f80f805400e0052024), (458,0xdeb03f81f80f805402000b003f01e80e0052024), (459,0x4041e20e105c02a013209604381e4070024), (460,0x101078838416e0a804c821c070024), (461,0x8083c41c20b7054021c070024), (462,0xd4d05002500fe07e03e01dc0e106c03001700b7054029013208e04382000f80780388190070029), (463,0x1bd70a004041e20e105b82a010e038), (464,0xa004041e20e1054021c070036), (465,0x4041e20e1054021c070036), (466,0x14108083c41c20b7044021c0ce038), (467,0x33214808083c41c20d806b82b81520a604b021c0ca044), (468,0x22107a03901c20d706a82f01700b5054829814009d04b025010e034)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 418 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x1a2068719a06661994664191c632187860317d45cb17285c316945a315f457b15ac5671574556150454014e051114204f913984e113404c6131047a11a044710d03e90f703c90f1c3bd0e9038b0db833f0ce43300c4c3120b4c2c30b04236089c1f307c01c00578131044810e03d4086 else (if page<2 then 0x288ca202874a1b26bc98d2610983260896a258095e25709562548949251c92a2470914244090e243090a235c896224889121c0864214084620f0837203480c20147dc1f487cb1ef47af1eb07ab1ea47a81d347471d0c7281c8c7171c086ff1be46e51b706d21b146ae1ab06a91a7068b else 0x43710d1433d0ce43210c042f90bc42ed0ba42e50b6429d09c426d098425903540b1024408500a3fe0fe53f58fb63c20ed73b40ecf3b10eae3ab0e953a24e7e39a4e65398cdf7361cd823600d52352cd453510d3534ccd233440d013298c95309cc172e64b952db0b392990a3d28dca35)) else (if page<5 then (if page<4 then 0x56b5596565557e55c156a552950253d94dc51f943e50f1423508941e50354024fa13df4e7d39a4e053584d3134b4c953184c1d2f44ba52dd4b212c14b012a749d926a48ed22548051b946dd1af4679193463918a45b1167458d14d451513444bd12e446d112444510643fd0f843c10ec else 0x5ed57af5e757875dfd7755d957635d557485ced7365cb572c5cad72a5c6970c5c2d70a5c257085c1d6f45bcd6f25bc16e05b756ac5a7d6955a2168559d567459cd67259c567059bd65158d163158c1621587d61d583560c58015eb57a95e8579d5e657895da574d5cc571d5b056bd5ae) else (if page<6 then 0x7671d5e74f9d037301cbd7285c987251c937249c91723dc8e7151c4b70f5c3c70c9c2970a1bd66f15bbb6ec5b916dbdb676d99b3e6cc997d65e197364e5921645590a633d8bd623d88a622187d61e9866613583b60e98335fd97ef5fb97ed5fb17e95fa17e75f997d75f557cf5f017bd else 0x7e31f8b7e29f887e1df807df9f6e7da9f397cdded87ae9eb07a49e917a41e8f7a35e897a21e877a11e837a01e7f79f1e7b79e1e7679d1e73770dda8))) else 0; (w >>> (14*(i%64))) &&& 16383
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6140 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6140 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6140 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6140 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6140 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 14, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6140 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 334) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6140 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6140) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg334 : ∀ k : Fin 19, 6176 ≤ seedRef (334+k.val) ∧ seedRef (334+k.val) < 6576 ∧ seedMask (334+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (334+k.val)-6176) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 334 ≤ i) (hi : i < 353) : 6176 ≤ seedRef (i) ∧ seedRef (i) < 6576 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6176) := by
  have h := origin2Pg334 ⟨i-334,by omega⟩
  rw [show 334+(i-334)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6176 ≤ i) (hi : i < 6576) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-6176) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 6176+(i-6176)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-6176) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg353 : ∀ k : Fin 2, 6893 ≤ seedRef (353+k.val) ∧ seedRef (353+k.val) < 6993 ∧ seedMask (353+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (353+k.val)-6893) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 353 ≤ i) (hi : i < 355) : 6893 ≤ seedRef (i) ∧ seedRef (i) < 6993 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-6893) := by
  have h := origin8Pg353 ⟨i-353,by omega⟩
  rw [show 353+(i-353)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6893 ≤ i) (hi : i < 6993) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8) (i-6893) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 6893+(i-6893)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt8 (i-6893) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg355 : ∀ k : Fin 4, 6993 ≤ seedRef (355+k.val) ∧ seedRef (355+k.val) < 7070 ∧ seedMask (355+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (355+k.val)-6993) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 355 ≤ i) (hi : i < 359) : 6993 ≤ seedRef (i) ∧ seedRef (i) < 7070 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (i)-6993) := by
  have h := origin9Pg355 ⟨i-355,by omega⟩
  rw [show 355+(i-355)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 6993 ≤ i) (hi : i < 7070) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9) (i-6993) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 6993+(i-6993)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt9 (i-6993) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg359 : ∀ k : Fin 4, 7070 ≤ seedRef (359+k.val) ∧ seedRef (359+k.val) < 7128 ∧ seedMask (359+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (359+k.val)-7070) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 359 ≤ i) (hi : i < 363) : 7070 ≤ seedRef (i) ∧ seedRef (i) < 7128 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (i)-7070) := by
  have h := origin10Pg359 ⟨i-359,by omega⟩
  rw [show 359+(i-359)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 7070 ≤ i) (hi : i < 7128) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh10) (i-7070) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 7070+(i-7070)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt10 (i-7070) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg363 : ∀ k : Fin 21, 7188 ≤ seedRef (363+k.val) ∧ seedRef (363+k.val) < 7588 ∧ seedMask (363+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (363+k.val)-7188) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 363 ≤ i) (hi : i < 384) : 7188 ≤ seedRef (i) ∧ seedRef (i) < 7588 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (i)-7188) := by
  have h := origin12Pg363 ⟨i-363,by omega⟩
  rw [show 363+(i-363)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 7188 ≤ i) (hi : i < 7588) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12) (i-7188) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  simpa only [show 7188+(i-7188)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt12 (i-7188) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg384 : ∀ k : Fin 23, 7588 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 7988 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh13) (seedRef (384+k.val)-7588) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 384 ≤ i) (hi : i < 407) : 7588 ≤ seedRef (i) ∧ seedRef (i) < 7988 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh13) (seedRef (i)-7588) := by
  have h := origin13Pg384 ⟨i-384,by omega⟩
  rw [show 384+(i-384)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 7588 ≤ i) (hi : i < 7988) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh13) (i-7588) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  simpa only [show 7588+(i-7588)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt13 (i-7588) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg407 : ∀ k : Fin 11, 7988 ≤ seedRef (407+k.val) ∧ seedRef (407+k.val) < 8077 ∧ seedMask (407+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh14) (seedRef (407+k.val)-7988) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 407 ≤ i) (hi : i < 418) : 7988 ≤ seedRef (i) ∧ seedRef (i) < 8077 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh14) (seedRef (i)-7988) := by
  have h := origin14Pg407 ⟨i-407,by omega⟩
  rw [show 407+(i-407)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 7988 ≤ i) (hi : i < 8077) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh14) (i-7988) := by
  simpa only [show 7988+(i-7988)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt14 (i-7988) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<8077, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State14) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs359 : i < 359
  · by_cases hs353 : i < 353
    · by_cases hs334 : i < 334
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
    · by_cases hs355 : i < 355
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
  · by_cases hs384 : i < 384
    · by_cases hs363 : i < 363
      · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin10Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin12Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs407 : i < 407
      · obtain ⟨lo,hi,eq⟩ := origin13Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin13Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin14Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin14Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 51 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh15) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 51, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh15]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State15]
  by_cases h : i<8077
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-8077 < 51 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-8077) hj
    change Sat f (wantedMask (i-8077))
    rw [q]
    exact outGood f good _ hj
