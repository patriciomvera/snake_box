import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x6f5c08802400a0030010006, 0xb401a006, 0x19805c0280132096044007402a006, 0x4b015806c01e00b4052006, 0xf807303041780b805b829814009f044021c080006, 0x26812408a006, 0x2a812408a006, 0x32812408a006, 0x6c2b53419806602e016a09904b022008a006, 0x29006802c0134092006, 0x1780a404e007, 0x353421d07c03041700a304c80a404e007, 0x10e007, 0x6f5c0a00300100038018008, 0x6f5f53422906002b413208701f8070018008, 0x6f5c0a002f010007c018008, 0xdeb81c409e030010007c018008, 0x6f5c1c008003081600a0030010007c018008, 0x37ae26412c09200c204101f807c018008, 0x6f5c0c204f0178080018008, 0xdebe84811e0870280080018008, 0x6f5f3cc0e004001840b005002680c0018008, 0xdeb82a010c068028010407e02f01680a4040008, 0x52009, 0x17c03e00f, 0x1f80bc04e00f, 0xcf30a804b0248066010407a00f, 0x6f5c0c205502080b403a014, 0x37ae07d03080b403a014, 0x17403a015, 0x12a015, 0xd1f06601b008804380e4052018, 0x19e608003c41cc0d806802e016a0ad054828013208703800d005a018, 0x1b00b805a82b414609d04c8220068018, 0xc105e02dc15e09904a021c080018, 0x67981d00c105c02dc16a0ad0548280080018, 0x38214805c029814009904b02381100870340140092018, 0x1b0a11682e01400880438164092018, 0x6c283300b80438164092018, 0x36142200a402dc1600a9053029014009904701a00a0018, 0x1af5d6384001d00d806882e013208703c01580a8018, 0x37af9e611883801a00b805a821c0c2018, 0x1aa0c605c029814009904b023810e018, 0x1b00c605c029814009904b023810e018, 0xd806302dc1520a004c823810e018, 0x19e60cc02e016a0a004c823c10e018, 0x6601aa0b804f826410e018, 0x22d07403601a00c905c026410e018, 0x198c07402dc16a0ad054827410e018, 0xcf306601700a004b0250110018, 0x67981820bd05c02dc15a0a604c8258110018, 0xcc686601b00b705a8264110018, 0x6a68130018, 0x6798142018, 0x492018, 0x6a6803c01c, 0x679813801c, 0xdc9033809c01d, 0xb0038010006102c01540a001d, 0xcf3028813c01e, 0x663413c01e, 0x6f5c4ba05001780a404a020, 0x347c2480a003801800b40400104052020, 0x50018008002080f8078020, 0xb0038010006102f01540a0020, 0xb0038010006102e01600a0020, 0xb0038010006102f01600a0020, 0xb0038010006102f01700a0020, 0x6a680c2021, 0x4a015006801800a404c024, 0x2500a803400dc052024, 0x1a80b4052025, 0x3280b4052025, 0x5480e4052025, 0x1a9a04c821c05a025, 0x3380bc052027, 0x14e027, 0x6798170028, 0xcf3096028008002080dc05a029, 0xe4062029, 0x1c80dc06a029, 0x2080e406a029, 0x6f5f5340c0040010406a029, 0x2080e406e029, 0x6a684b00f907883241460990380100072029, 0x4b80e00408104072029, 0x5481a4072029, 0x29007102c0124088029, 0x5200e206102c012408c029, 0x14809402a00d006702c0140092029, 0x348194092029, 0x34819c092029, 0x3881a4092029, 0x28c0d2029, 0x7482a414e029, 0xd4d04001fa0f1068030415209904381c006802c, 0x3320d005e02b41520a4050023010e02c, 0xd4d09904420fc07303901780b805a829014402c, 0xd4d09904420fe07e03981780b805a829014402c, 0xd4d03f41cc0e406082d414402c, 0x6a6815802c, 0x4ba02c, 0x6a682500a804381a006e02d, 0x97015a02d, 0x35359e607882e016e0ad051826406802e, 0x353410007c83c41820b8056828c06802e, 0x6a6835c0ff078830414602e, 0x684815c02e, 0x6a6815c02e, 0xa804c825812403c41a202e, 0x11082f01700b605a8290128034, 0x6a683680f305e02e0148034, 0x6a68168034, 0x4ca034, 0x5a80f4072035, 0x6a6816c036, 0x25c1240380072037, 0x218082037, 0xd1f06a01d00b00548290082039, 0x33cc25d12c83a016e0b5054826408203d, 0x17e03f, 0x3727b0b13209202020f906081a00c2040, 0x1f80f207883a01a00c105c02d415a0a9053021c0e0040, 0x1fa0f107403401820b805682800e0040, 0x1b930e003c41820bc05c02800f0040, 0x3e01d20c105e02e016e0a9050027c12c040, 0x33cc1c008003041700b705a8280132040, 0xd4d07002000b505682a4140040, 0xcf30a8045a2210f807b836c1a808003c41d00e606803041700b705a82a4140040, 0x7001820be05e02e0140040, 0x7001fe0c105e02e0140040, 0x10007883341820bc05c02b4146040, 0x1fe0f906082dc146040, 0x6a68180040, 0x26412e09201c0040, 0x4302000b0041, 0x3e01cc0e404081e00c2041, 0x4302040c2041, 0xd7a82040c2041, 0x30410c041, 0x6a681a00c105c02d415a0a904e826410e041, 0x960182041, 0x974182041, 0x290068028012408c044, 0x29006802c0140092044, 0x348164092045, 0x18a045, 0x29006802c0140092046, 0x2900710340154092046, 0x2900680308160092046, 0x18e047, 0x6a68190048, 0x1840a2049, 0x3081640ae049, 0xa804c825812402b809c04c, 0x1ac8067033009c04c, 0x3b01b80d006683101600a0047023011004c, 0x6b183980f106e031015a04c, 0x6b1819804c, 0x1840a204d, 0xf107583a019e0c605802380e004e, 0xdb3033810c04e, 0xd6307381bc0d0065031811c04e, 0x6c2819c04e, 0x1840a204f, 0x1c40c2051, 0x7882040e2051, 0x1a2051, 0x1af5d63836413207c03c01840be054, 0xd7a6b1c1a8054, 0x6c281a8054, 0xd7a6b1c1ac056, 0x1b2059, 0x1ba05d, 0x1be05f, 0x3534060, 0x1b9307c02040e2061, 0x1f00e607201e00cc064, 0x1b0b07c01e00cc064, 0x1b0b07303900cc064, 0x6bd41cc066, 0x679810c067, 0x1da06d, 0x67984ba1c108003c41d00d0060822010e070, 0x4ba22308003c41d00d00500238110070, 0x2000f107283401700ad0548298110070, 0x4421f00db04001f80f106803041700b7053028812c070, 0x7c02000f10770334192070, 0x7c02000f107603a01a0070, 0x3e010007883ac1a0070, 0x3e010007883ac1d0070, 0x542070, 0x7883a41a2071, 0x8083c41a2071, 0xa801e2071, 0x1b0b07883a4152078, 0x1b9308083c4182078, 0x6d9c1f0078, 0x202081, 0x9e04e0248114086, 0xcc60248114086, 0x6a68144086, 0x152086, 0x6a681ca086, 0x1a9a11083f81f8086, 0xdb36b1f534086, 0x3724086, 0x88818c0a604b0238110087, 0x1a906802c015a0a004f0238110087, 0x8a41ae0cf0530258110087, 0x264112087, 0x88c1fc0e8070032417c0b705802a41480a004f826411c087, 0xe806302dc1600a9052026411c087, 0x88c1e20cd056826411c087, 0x27c11e087, 0x33c11e087, 0x5b826412e087, 0x8741f00e605f02e016e0a6050027c132087, 0x43a0c6053027c132087, 0x37ae0f005c02a4132087, 0x3b01a00cd05e02c015c0ad0538290140087, 0x146087, 0x5782a414e087, 0x5b82a414e087, 0x31c14e087, 0xd403a01700b505782b4152087, 0x1f20f106482e0152087, 0x12c02e0152087, 0x67832418e087, 0x8801a00b00500238118088, 0x8a41a00b00500238118088, 0x8a41e20cd056828011c088, 0x7201d00d00648318188088, 0x11803a01c80d0066032418c088, 0x324132089, 0x152089, 0x353408b, 0x2480d603c41ca0bc05a82b415408c, 0x2b413a08d, 0x33415a08d, 0x1a208d, 0x8741bc0be050027c12c08e, 0x8b42020ff050027c12c08e, 0x3534093, 0x6c826412e095, 0x5a8274132095, 0x6a82d4132095, 0x7a835416a095, 0x70417c0b805b82d014c096, 0x36c0f305c02dc14c096, 0x36c0c105b828c13e099, 0xdb02f81700b7059029813e099, 0x7e02000f9074035416a099, 0x679813c09c, 0x3580fd07882b414609d, 0x5f82dc15e09f, 0x6082fc16e09f, 0x37c17e09f, 0xe004001820be05c02d415a0a0, 0x4420fd07883a41520a2, 0x4600f207503981c80a2, 0x22107f83981c80a2, 0x679b31a0a2, 0x14e0a3, 0x1520a3, 0xfe06082f415a0a3, 0x1660a3, 0x6a01e20c905c02a414c0a4, 0x13208841e80bc05c02d816a0a4, 0x5a82b41520a5, 0x6a01d00b805a82b41520a6, 0x4b20a8, 0x3900f106c032418c0a9, 0x7883a41920a9, 0x19e612e03c41a20a9, 0x7883a41ca0a9, 0x7c83c41d20a9, 0x6a815c0ab, 0x4ba0ac, 0x6082f416a0ad, 0x3880f1076836418a0ad, 0x7883b41ca0ad, 0x6082fc16e0af, 0x1e20b1, 0x4ca0b4, 0x8002020fe07e03e01c00c0, 0x26412e09201c00c0, 0x8083e41e20c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x3c41a20c9, 0x7281980cb, 0x3c41a20cd, 0x3c41a20cf, 0x7f83c41de0cf, 0x8083c41d20d1, 0x3e80fc07c03d41c80d4, 0x6bd41cc0e4, 0x11083f81f80e5, 0x11803f81f80e5, 0x23007f03f01e40ea, 0x37ae129, 0x37ae12d, 0x37ae141, 0x37ae149, 0x37ae161, 0x438199, 0x440199, 0x444199, 0x450199, 0x45a199, 0x462199, 0x4381a9, 0x4401a9, 0x4441a9, 0x4521a9, 0x4581a9, 0x4421ab, 0x4421ad, 0x4521af, 0x4421b5, 0x4501b5, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4461c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4601c5, 0x4601c9, 0x4601cb, 0x4601cd, 0x4601cf, 0x4521ef, 0x4521f1, 0x4601f1, 0x4601f5, 0x4601f9, 0x460201, 0x9704b0248, 0x9944ba259, 0x542259, 0x542265, 0x34259e7, 0x347da13, 0x3535a3f, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0x3725b0b, 0x35340e1, 0xd4d07002000b80568100072018, 0xdebea684440a804c821c0e205802480c005a029, 0x1bd7d4d03c01cc0b805401e0072018, 0x37afa9a07302e015008704081e0072018, 0x12c050010004101f00b404001d, 0xdebea681f80d9064826410007802800c0018008, 0x37afa9a07303241700a804381e0072018, 0xd4d096035c140056823811a08002080b404e00f]
def ts : List Step := [⟨0x358fa9a12c08a43f014007c83c41d00d805c023810e08003c01c40ac054020809c03000f,24,0x15203f001400c101cc059c01f008d008802bc0af804d006a05600ac815a00ca04580aa00360236034801a013f⟩, ⟨0x6c2f5342640e003e41700ad0340100072018,6,0x3c8160010a02bc01b015e⟩, ⟨0x1ac7d4d096038014007c83c41b00b8047021c10007803881a00ac05401c809c03000f,25,0xc001cc05a00b38169006a019408b0154006c046c0ab80c2027e04d40a90137003e034801a004d02b005640ad015b⟩, ⟨0x6f5f5340e606c02e015008703c01c4072018,65,0xff01b200ec008009b01a201ac055815c0096057405900c502d4056c04f0005000e026404780930128039c04b0132026a00ac00f812f022c058806e8163001a009006c007300cc005000b80010018011004c00af01a400d4098004c008a017004b8166009e04b4025006502a8043c01b0034009a05600ac815a⟩, ⟨0x37afa9a07302e015008703c01c4072018,45,0xa9005402d004f0096000c035402c800900b0015c0b080ac02d603600260073008a019802e0035009e04b4098011602c4012801a00140130025c0b30017009a05600ac815a000200300328154021e00d802200af⟩, ⟨0x6f5f5342a012c08a443a0cc04382000d204902080a403000f,40,0x24400e8042008602b8078803b01b00038009007800e201cc01f801a00a40138046815f006a05600978131022c037402500340028026000b815902b40004006006502a800d802200af⟩, ⟨0x6f5f53419907302e015008703c01a4072018,43,0x4a805881200242047c0b0008502da05140738134026404d40998035022c0588069003402c600500068098008802bc00b8001001801940aa010f006c013c05f816c00b4016c04b8166009a05600ac815a⟩, ⟨0x37afa9a07302e015008703c01a4072018,54,0x4e012401de046404f00b3012402a40550000005c007401d003b006e02b400a8011008202b000f816e0168016c02d015f006a013c09881160236058806e80d2009400d00b180140130025c0b30017009a05600ac815a000200300328154021e00d802200af⟩, ⟨0x37afa9a15009604520f10470220100041014809c03000f,23,0x1b400c80e600e200fc0b3801a00a4023402200af025e019408d813f01ce00d40ac015902b404580aa0036⟩, ⟨0xdebea68540258078836017009604382000f006802480e404e018,37,0xc402c002140b8015e02b60278002808f01ce025809a802b003e0458006804f0048013000a0017009a0004006006502a800d80220098015e034801a003502b005640ad0130⟩, ⟨0x1bd7d4d03981700a804381e0072018,49,0x9e01aa02a4067802a016802580030059012a024000480ac02e203600260073008a01980b780bf02d8005004c009702cc058c000804a01a4003002200af002e00d001a804f009a05600ac815a025a04c0032811602a8043c01b0162⟩, ⟨0x35342210db03e41e20b7056826410c040,10,0x7f00cc018e021007d00ec01e60324042813e⟩, ⟨0x1bd7d4d09744421b607882e015009904302040e2039,22,0x1e8069008c0140039817301600298022012d022c033802e80c9009a05600ac815a018c021404480af⟩, ⟨0xdebea6844221d0d703c41700ad054026410c05002000c005a024,29,0x6a001e033000080fe001600f0063817301f401cc0228046008802bc00b812d019003cc076005d019201340ac015902b4021409f0142⟩, ⟨0x1bd7d4d097444221d0d704001e20e605c02a013208603c0140080030,18,0x3480b1007a01200238175008802bc0268065022c032405a815802b205680658085⟩, ⟨0x1bd7d4d03981700a804081e0072018,39,0x49808480bb0106027805080cd018a015004b80a40130027c0bb01740284053c09f8143028c05100b00085011203180578034009e01340ac015902b404580aa010f006c05880648172⟩, ⟨0x37afa9a07882e016e0ad054026410c080028010405a027,20,0x6e003c0b20001002c00280340052011601100578017025e043c02e80c9009a05600ac815a⟩, ⟨0x37afa9a07302e01500780280100072018,21,0x176027e050c0a3014402c003100428034009e01340ac015902b404580aa010f006c05880670172⟩, ⟨0x1bd7d4d03981700a803c0140072018,28,0x8a00f40bc006800e60148045807502f201100578034009e04b4032811602a8043c01b016200ba03240b9004d02b005640ad0177⟩, ⟨0x1a9a12c03c41920b804301e00e004e0260100072018,24,0x24c042405d8083029e02780a300a1019a058006280c400a80214026815802b2056801a011602a800d806700c9⟩, ⟨0xdebea681cc0b805401e0072018,47,0x3fc07d814201fa04c80108033013402b00388073010e00f8029008b00ea05ec07500bf012e02940520098013e05e80bb810a020e0320064817202c404580aa010f01d803cc02200af02be01340ac015902b400d801a012f⟩, ⟨0x7883a41cc0a904081e00c2041,3,0x22008a0113⟩, ⟨0x6f5f5340e605c02b41020780280104072018,52,0xa027804b80000152048800d8002005c02e006a8136007003f409d013c006004380be801401be0360000807300e00194045005300a2015402200af02be005c01a80eb009201340060106021005600ac815a0184055807180db019405f001a00c6⟩, ⟨0x1bd7d4d07042000c105c02dc15a0a9034014005a018,27,0x2dc0888122012e009000a000100ce01100578017009a00d40ac015902b404c0075800c0184055807180db01b000d006f80ca⟩, ⟨0x1bd7d4d07042000e605c02dc15a0a90340140080018,29,0x63017402e408e0112010c01940bf80df01b005600ac815a02be00d807581080184055807180db019400d00428144029e05180a10143⟩, ⟨0x37afa9a07302e015a08103c0140072018,60,0x1da041008a80f0017c038405b80c30010000007380f4003c01bc016806e022e0434000807000ca014003a00730300007c09b014f0276050009f013d0290051c0a3014402c002140bf015f002e00d801a80eb02100158024804d02b005640ad000c0184055807180db019405f001a00c6⟩, ⟨0xd4d03e01e20e606802e015a0a904081e0082039,16,0x1be02e4039808800a602bc026815802b2056807580c202ac038c06500c6⟩, ⟨0x1bd7d4d03981700ad04081e0072018,39,0x200039811c0284053c0a7013b00e802180a38143028c051005b8160010a06080710111012e02600538181015e057c01b003502b005640ad00eb0184055807180db019405f001a00c6⟩, ⟨0xdebea681cc0b804081e0072018,45,0x113020803e405e00bd028402d80a80143000600a403f0072023801c406f80d8010c02140398055022401d0032011603060318057815f009a00d801a815802b205680970108001803080ab00e301b603280be0034⟩, ⟨0x4ba10007883241700a9053029014008e,10,0x9d00b80216044409100eb0184055807180ca⟩, ⟨0x37afa9a08003981a00b805682a414c09604001a00a004901a00c005a018,39,0x2a4015009d000c024804b00ad0120024c00a80410252053005600b9005200800af8035026004c407580c202ac038c06d803400e00050000800c002e01340ac015902b4011005780ca⟩, ⟨0x1a3e0a403c41b00cc05b82a414809904701e00a004902080e4052018,19,0x56c04f00c3000a01d8047813b012c04d4016001f006a05600ac80eb00ac0030065011b⟩, ⟨0xdebea684ba10007302e015a0780280104072018,42,0x6180d402b6025804f0093002a02b00c38124030c025c0c2815f006a013c09800560236036c0c2010d00e0014406c003401be01cc0298014000201940060017009a05600ac815a008802bc065017c⟩, ⟨0xd4d097428010107883241800b805b82d415a0a90470200082018,26,0x3c00d301e400fc068013a027801dc085811102440110057815f006a05600ac815a01d6038c08d810d01b000d006f80ca⟩, ⟨0xd4d05201d00b805802b415208e0248104072018,23,0x7c0560136012a04f004b010e01a802bc01a00eb00ac0434038005101be01cc029804d02b005640ad00ca⟩, ⟨0x6f5f5340e606002e015a0780280104072018,46,0x148153024e04740828103004e045006181130314025c0c4818800280004032811e008802bc0af8017006c00d4097813002100158006011b01b600d00c20071021a01c002880df00e6014c026815802b20568065017c⟩, ⟨0x353410007883981a00c105f02e015a0a905300d0058018,20,0x288018408100b900be00d001a815802b2056807581080184055807180ca00e2043408b8070⟩, ⟨0x37afa9a07302e015a0780280104072018,36,0x4e01880af0120024203100c6010001ac03f404600670224045c047018b006a04c008400560236036c01a0071021a01c002880df00e6014c026815802b20568065017c⟩, ⟨0x1bd7d4d03981700ad03c0104072018,37,0x9b01aa03900ae00d601b4057407e813a02700314018010b01c4044404b80a40130027c0c680df021a01cc038005300a202bc02680db019400d0083010802f805600ac815a⟩, ⟨0xdebea682000b805b82b415205002000e405a018,8,0x2c005fc02b004d02b005640ad0085⟩, ⟨0x6f5f5340e605c02dc15a07802800e405a018,42,0x7b00f8010202a8011011a008001ac00c000f007600100af011f0188063c0068001008802bc0af8017006a013c02681310210003006d81840064036006f80ca010a063801a00eb02f805600ac815a⟩, ⟨0x37afa9a07302e016e0ad03c0140072018,30,0x18806001ea03b807e807d0228008c086811c010c044803281900064037c06c015f006c00d40ac015902b403ac06d80ca02f800d0042818e⟩, ⟨0x1bd7d4d09903820f105e02e016c0ad052022010e08003c0140072018,41,0xa80152027801d0015008400700560038003e03d400f00f7026c039c037010c028e05180a20034006a013c098807000a00050000806500e801cc0af80360018005c026815802b2056802200af⟩, ⟨0x6f5f5340fc06803241700a9053029010007802800c003000c,13,0x2f027805940858111002e01340ac015902b4036c0650034⟩, ⟨0x6a681f80f107403401700ad0548298080034,13,0x14000de04e403d010e0184055807180ca021a045c0380085⟩, ⟨0x13208843e80fc07c03901780b805b02d4148034,4,0x25003dc037010c⟩, ⟨0x1bd7d856a684c80fe07e03e01a00bc05c02d815a0a905302000f005001a00c003000c,30,0x4f001501de00980728133032a025c0c9812b02a200a40af803501d6046c06d8034021a01c000a0017009a05600ac815a008802bc065015b⟩, ⟨0x1bd7d856a684c810107f03f01f00bc05c02d815a0a905302000f005001a00c003000c,24,0x4a04f000a810e013c025c093812402440658057815f002e013401a815802b2056807580db019400d0038015b⟩, ⟨0x1bd7d4d03981700ad03c0140072018,67,0x39c0918141014401bc0a6814b025800a40500125020200e401d80370026003c03600de01c001780cb815b02bc048008f8081010401f003f81920028045c086800100e00554032805000e801cc0c88044015e057c00b8036006a013c026815802b2056807581080018046c061015601c6036c065017c00680610042818e⟩, ⟨0x353425d08003c41d00d005c02b41100870380100072018,6,0x5b816002b005640ad0085⟩, ⟨0x35340f106803241700b705682a40f004e0260100072018,29,0xcf01aa039006b809e0146056c0af00c40332021808e002301be03600af8036006800d40ac015902b403ac061015601c603280428111⟩, ⟨0xdebea681cc0b805681e0072018,48,0x1b80460074811001d004ac0a5014901bc03800148117021a04840ca00700332014003a0073033401ec08880970148026004f80a7033002140c700af02be013401b003502b005640ad00eb023603080ab00e301b603280be0034⟩]
def os : List (Nat × Nat) := [(360,0x358fa9a12c08a43f014007c83c41d00d805c023810e08003c01c40ac054020809c03000f), (361,0x6c2f5342640e003e41700ad0340100072018), (362,0x1ac7d4d096038014007c83c41b00b8047021c10007803881a00ac05401c809c03000f), (363,0x6f5f5340e606c02e015008703c01c4072018), (364,0x37afa9a07302e015008703c01c4072018), (365,0x6f5f5342a012c08a443a0cc04382000d204902080a403000f), (366,0x6f5f53419907302e015008703c01a4072018), (367,0x37afa9a07302e015008703c01a4072018), (368,0x37afa9a15009604520f10470220100041014809c03000f), (369,0xdebea68540258078836017009604382000f006802480e404e018), (370,0x1bd7d4d03981700a804381e0072018), (371,0x35342210db03e41e20b7056826410c040), (372,0x1bd7d4d09744421b607882e015009904302040e2039), (373,0xdebea6844221d0d703c41700ad054026410c05002000c005a024), (374,0x1bd7d4d097444221d0d704001e20e605c02a013208603c0140080030), (375,0x1bd7d4d03981700a804081e0072018), (376,0x37afa9a07882e016e0ad054026410c080028010405a027), (377,0x37afa9a07302e01500780280100072018), (378,0x1bd7d4d03981700a803c0140072018), (379,0x1a9a12c03c41920b804301e00e004e0260100072018), (380,0xdebea681cc0b805401e0072018), (381,0x7883a41cc0a904081e00c2041), (382,0x6f5f5340e605c02b41020780280104072018), (383,0x1bd7d4d07042000c105c02dc15a0a9034014005a018), (384,0x1bd7d4d07042000e605c02dc15a0a90340140080018), (385,0x37afa9a07302e015a08103c0140072018), (386,0xd4d03e01e20e606802e015a0a904081e0082039), (387,0x1bd7d4d03981700ad04081e0072018), (388,0xdebea681cc0b804081e0072018), (389,0x4ba10007883241700a9053029014008e), (390,0x37afa9a08003981a00b805682a414c09604001a00a004901a00c005a018), (391,0x1a3e0a403c41b00cc05b82a414809904701e00a004902080e4052018), (392,0xdebea684ba10007302e015a0780280104072018), (393,0xd4d097428010107883241800b805b82d415a0a90470200082018), (394,0xd4d05201d00b805802b415208e0248104072018), (395,0x6f5f5340e606002e015a0780280104072018), (396,0x353410007883981a00c105f02e015a0a905300d0058018), (397,0x37afa9a07302e015a0780280104072018), (398,0x1bd7d4d03981700ad03c0104072018), (399,0xdebea682000b805b82b415205002000e405a018), (400,0x6f5f5340e605c02dc15a07802800e405a018), (401,0x37afa9a07302e016e0ad03c0140072018), (402,0x1bd7d4d09903820f105e02e016c0ad052022010e08003c0140072018), (403,0x6f5f5340fc06803241700a9053029010007802800c003000c), (404,0x6a681f80f107403401700ad0548298080034), (405,0x13208843e80fc07c03901780b805b02d4148034), (406,0x1bd7d856a684c80fe07e03e01a00bc05c02d815a0a905302000f005001a00c003000c), (407,0x1bd7d856a684c810107f03f01f00bc05c02d815a0a905302000f005001a00c003000c), (408,0x1bd7d4d03981700ad03c0140072018), (409,0x353425d08003c41d00d005c02b41100870380100072018), (410,0x35340f106803241700b705682a40f004e0260100072018), (411,0xdebea681cc0b805681e0072018)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 360 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2ba9510a5c50328113cc9e24d12620f2c7903be1d98ebc7483931c48df06e83711b78db86ac3481a30d0c68434119b8cbc64431a1898b4857a27413988c043c2190b8056828814209c84c825612a093849023010c07e83e81b60d406783381980c905c81ac09c00c else (if page<2 then 0x537a9654a8a3d51b28c9456a0b4fb27592f89794b8a50d270937499a42513a89a44ca24d0ae8554299ff4fc27dd3ea1f4cfa47c03d79e68f087483a29d0ce6c7313971c68e2470e3789ba4dc46dd3699a84d206623201874c2860e3069754b885b72c79634b16586 else 0x7d2be69f28f8d7bbbcb1e48f1d7883bcdd6aea0734397dcbae0f6fc35d5adcd6469ab485a3ed1a67eb3cd9c8ca4651b2498e2c6b62030e1850c065e92f35714b7e5b42d2d66eb3659aaccd640b0e5822c015feaf4579ab1d57eab95592aa5550a94547aa11500a70)) else (if page<4 then 0x9674ad254b288934499e467230911c84e42120b8f7471637f1bb8d8468632f1888b845ba2c715d89fc4b225511188043fa1eb0f487743b61cb0df86242ee1750af850c26612508c84541be0c505d82ac13209704a82340fe07b02b8134079ff8feb7f33f11f7afba else (if page<5 then 0xb3fd9dece366eb36d9b2cd766ab30d982cbf65eb2ed972c4f5f1aef56ceb5155da9ed4f2a5d4ffa7c53d29dd4e0a6bd30a90147fa3f51be8dd4089fecfa67b93d79e44f1277d3b89d9cec27593a39c04d6668d3349974c7e63931898bcc5661d30c97d4b725ab2d1 else 0xbc9de4af19786bc15dcee9f745ba1dcaae4d724b91dc82e3f71eb8cdc62e2f711b885c32e036fcb7d5bd2d8d6c0b5d5ad6d536a3b515a86d4169fb4f5a36d15688))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 31, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5934 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 351) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5934 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5934) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg351 : ∀ k : Fin 3, 5934 ≤ seedRef (351+k.val) ∧ seedRef (351+k.val) < 5983 ∧ seedMask (351+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (351+k.val)-5934) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 351 ≤ i) (hi : i < 354) : 5934 ≤ seedRef (i) ∧ seedRef (i) < 5983 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-5934) := by
  have h := origin1Pg351 ⟨i-351,by omega⟩
  rw [show 351+(i-351)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5934 ≤ i) (hi : i < 5983) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (i-5934) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 5934+(i-5934)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt1 (i-5934) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg354 : ∀ k : Fin 6, 5983 ≤ seedRef (354+k.val) ∧ seedRef (354+k.val) < 6036 ∧ seedMask (354+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (354+k.val)-5983) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 354 ≤ i) (hi : i < 360) : 5983 ≤ seedRef (i) ∧ seedRef (i) < 6036 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-5983) := by
  have h := origin2Pg354 ⟨i-354,by omega⟩
  rw [show 354+(i-354)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5983 ≤ i) (hi : i < 6036) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (i-5983) := by
  simpa only [show 5983+(i-5983)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt2 (i-5983) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6036, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State2) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs351 : i < 351
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs354 : i < 354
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 52 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 52, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<52) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<52) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State3]
  by_cases h : i<6036
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6036 < 52 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6036) hj
    change Sat f (wantedMask (i-6036))
    rw [q]
    exact outGood f good _ hj
