import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x66e800c004, 0x6f5c49005502680d4010005, 0x6f5c49004d02480d4028005, 0x4d80ec04101b80a403e007, 0x1b80a404e007, 0x8540a00300100038018008, 0x6f5c0a00300100038018008, 0x6f5c0c204f0178080018008, 0x1bd712c09200a004d014808001c008, 0x15008003401040780380148090040008, 0x9401a00700300148098048008, 0x9402a00d00300148098048008, 0x4a015006801b80a4048008, 0x69033ce12805b02d015c06801c00b4052008, 0xc30248048014009, 0x66e8052009, 0x1bd7cdd030c0c2009, 0x33d19ba054028810c009, 0x112009, 0x361400b, 0x8300b803c010007402800c, 0x6f5c0b803c010007402800c, 0x13403a00d, 0x13405a00d, 0xcdd03601aa0c3056826405a00d, 0x11a00d, 0xbc03e00f, 0x358da14cf387381fe0d7065031803e00f, 0x3614013, 0x6f5c0b8035016808003a014, 0x6a682680ba05b02d00e803c01d00b4052014, 0x13209703300f905482640b2015, 0x12a015, 0xf907803601920c306082e015007003400e8048018, 0x3481a1308003801b00d506082e01400990440100068018, 0xf9064830c1700a004f0274098018, 0xcdd026010c018, 0xcc03601700a004c8250110018, 0xcc03541700a004c8258110018, 0xcc03601700a004c8258110018, 0x19bacc686601b00b705a8264110018, 0x19bacc686601ae0d505c0264110018, 0xcc03601ae0b804f8264128018, 0x7c83541860b50548280132018, 0xcc03541920b805a8280132018, 0x19bacc686601ae0c905c02d4132018, 0x492018, 0x37ae05e01b80bc03e019, 0x19ba0a0030010c08003f810406a019, 0x3e41860b80380164074019, 0x308164092019, 0x3081640ae019, 0x3c81840b2019, 0x4c825c12a019, 0x920132019, 0xcdd663413801c, 0x1e80d405a01d, 0x2080f406a01d, 0x28008002080f806a01d, 0x7882c406a01d, 0x30817409a01d, 0x5801c0080030817809a01d, 0x1ac60e603f41e20ca06201840ba01d, 0x3535a3f05d027807401e, 0x8741fe0f106181840be01f, 0x37af9ba05682a00d005001c00b4052020, 0xa002000fe04101e00e006e020, 0xb0038010006102f01700a0020, 0x1a9acdd0184074021, 0x1a80b4052025, 0x3280d4052025, 0x34819e705b02b8052027, 0x14e027, 0x19e8054028810c028, 0x4b2028, 0x9402a00d004902080d405a029, 0x2641240380062029, 0x1c80dc06a029, 0x2080e406a029, 0x2080e406e029, 0x36cc0c30348124074029, 0x7482a4112029, 0xd603b01780b005682a811802c, 0xd0a679c15802c, 0xd0a679c16202c, 0x4ba02c, 0xa0030010006102080e006a02d, 0x1bd708003f41f20e806c03541860b805000e806a02d, 0x2080f406a02d, 0x1bd7cdd66341aa09904a81f40c202d, 0xd0a679c15c02e, 0xa804c8258124033819802e, 0x6202f, 0xcf4030c150031, 0x69034262480e004001c00c105c0280080034, 0x3481a130da03f41f20b805902b4128034, 0x30c168034, 0xd20684c168034, 0x4ca034, 0x12e0104072035, 0xd20684c16c036, 0xd4d690016c036, 0xdeb83c01900b8038019c074038, 0x4a01860a803801a0074038, 0x3481a1305b02d0082039, 0xd4d07002000bc05c028008003a, 0x6a684901c008003f41c00c105c028008003a, 0xd4d030008003a, 0xd85033809c03a, 0x6181c00c003a, 0xdb367a01d408603501980c803a, 0xdb3830c0e003a, 0xd4d66ec17403a, 0xd4d690417403a, 0x38418603a, 0x17a03d, 0x1a4007f83e41ee0c305c018408203f, 0xd4d030010c040, 0x66eb31a2480e004001c00c105c026412e040, 0x2480e004001c00c105c0274132040, 0x2000f907403601aa0c105a82b4140040, 0x7002000c105f02e0140040, 0x1c907e83e41d00d806082e0140040, 0x1c907f03f01e40ea06082e0140040, 0x26412e09201c0040, 0x4081fc0c2041, 0xf006182040c2041, 0x1bd606182040c2041, 0x1b9307c02040c2041, 0x960182041, 0x974182041, 0x994182041, 0x6a68190048, 0x1840a2049, 0x3081640aa049, 0x3081640ae049, 0x3c81840b2049, 0x2000ff07c830c1700b504c81840b2049, 0x3ac10107f830c0c2049, 0x2c4152049, 0x7301aa0d0061827411804c, 0x6b183980ec06e032818804c, 0x6b1819804c, 0xd6307381bc0d0065031811c04e, 0x1840a204f, 0x7f8360186051, 0x6c281a8054, 0x3081640ae055, 0x6c281ac056, 0x30817c0b2057, 0x3c81840b2057, 0x4081e40c2059, 0x1b2059, 0x1ba05d, 0x1be05f, 0xff06182bc0e0061, 0xff06182e015e061, 0x1d2069, 0x18606b, 0x1b6508083c81e00c104301e00e4070, 0x6d941f00f207801e00e4070, 0x3781b6507903c00e4070, 0xfc078030c0f8070, 0x36ca10107c830410c070, 0x1bd607903c010c070, 0x1bd607c83a01920c305c02b4132070, 0x7c03d010007e83e01e20d0064030c150070, 0x4001fa0f907883a01b00d506802e015a070, 0x46010007f03f01e40f107402e8160070, 0x9904b02480f804001fe0f10740340160070, 0xf907403601ae0d5064830c170070, 0x7c83c41d00d8064830c170070, 0x7e02000f907803a01b00d706a830c170070, 0x36ca0fe07e03c81e0070, 0x542070, 0x6d98186073, 0x1ea075, 0x1ee077, 0x1b9308083c4182078, 0x36ca0fe07e03e01e4078, 0x1b9307f03f01f0078, 0x1bd6db283f81f0078, 0xde06e4c1f0078, 0x1f2079, 0x6f041fc07e, 0x22107a03601aa0a204a0248114086, 0x11083d01b80d806a8288114086, 0x353422107f03f0174086, 0xdc967a01d4086, 0x186087, 0x8c41a00b00500238118088, 0x7a03601aa0d0064830c128088, 0x19806b83541700b5050026412c088, 0x7201f20d00648318188088, 0x11a089, 0x2a4132089, 0x324132089, 0x1a2089, 0x18608b, 0x37413a08d, 0x27c12e08f, 0x186093, 0x10007c83a01b00d506182e016a094, 0x3a80fd06c0354186094, 0x7501b80d806a8348188094, 0x7501e80d806a8348188094, 0x6a8274132095, 0x6a82d4132095, 0x19406a02d0138095, 0x6d81ec0b805b82c814c096, 0x10007c83d81d00d706a830c170096, 0x7581bc0d806b834818c096, 0x7581ec0d806b834818c096, 0x5b827c132097, 0x6b827c132097, 0x6b82dc132097, 0x37c13e097, 0xcdd6634142099, 0x1f808003fc1f20f106b82e0152099, 0x10007c83d81b00d506182e016a099, 0x3ac0f906b830c16e099, 0x9743800f9078830417c099, 0x3900f106c0324186099, 0xcdd663413c09c, 0x37417a09d, 0x6e835419a09d, 0x7f830417e09f, 0x7581b00d7069031817e09f, 0x7f837c1ae09f, 0x1860a3, 0x7a01e00e907303901900a8, 0x4b20a8, 0x4421f808003f41f20e806c03541860a9, 0x7c83a41920a9, 0x7c83c41d20a9, 0x6a815c0ab, 0x4ba0ac, 0x7e83e41b00d5066830c1820ad, 0x1820b1, 0x6c81680b3, 0x6c816c0b3, 0x3e80fc07c03d41c80b4, 0x4ca0b4, 0x7c83d41aa0b5, 0x3ec0fe07c03dc1cc0b6, 0x19bacc6892438010007e83041700b7, 0x7c83dc1ae0b7, 0x7f83dc1ae0b7, 0x10007f83e41d00de06c035c1860b8, 0x7e02000f907b03a01aa0b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x43a0fe07e03c81d40ba, 0x4420fe07e03c81d40ba, 0x4580fe07e03c81d40ba, 0x4600fe07e03c81d40ba, 0x1860bb, 0x26412e09201c00c0, 0x18a0c3, 0x18e0c3, 0x1960c3, 0x1a60c3, 0x44210107f03601aa0c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1e60c3, 0x33180c3, 0x33cc0c3, 0x36160c3, 0x36c80c3, 0x3900e806c032418c0c4, 0x34419a0c9, 0x34419e0c9, 0x3c41a20c9, 0x7c83c41d20c9, 0x3d80fc07803b41c80cc, 0x7e83741aa0cd, 0x1f80fa03fc1f20e8072037c1b00d4, 0x7e83e41ea0d5, 0x7f83e41ee0d7, 0x3fc1ee0df, 0x8083e41e20e9, 0x7c83dc1ea0e9, 0x3f41ea0ed, 0x8083fc1f20f1, 0xdeb6e4c1fc0fc, 0x1fe0fd, 0x41a129, 0x428129, 0x37ae129, 0x37ae135, 0x37ae137, 0x37ae141, 0x37ae161, 0x442195, 0x438199, 0x440199, 0x444199, 0x450199, 0x45a199, 0x462199, 0x4421ab, 0x4421ad, 0x43a1b3, 0x4421b3, 0x4621b5, 0x4621b7, 0x4381c1, 0x4401c1, 0x4461c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4381c9, 0x4401c9, 0x4521c9, 0x4601c9, 0x4421cd, 0x43a1cf, 0x4521cf, 0x4381d5, 0x4421d5, 0x4601d5, 0x43a1d7, 0x4401d7, 0x45a1d7, 0x4601d7, 0x4381e9, 0x4401e9, 0x4601e9, 0x4421ed, 0x4401f1, 0x4521f1, 0x4421f5, 0x43a1f7, 0x4501f9, 0x4601f9, 0xa804b8258, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3615ac7, 0x37adbc1]
def ts : List Step := [⟨0x3e41e00c906183041700a803801a00b203a,44,0x5a025009600930270024802f002200c001140108081013e04280870153021801c803680af00de026005b802e01b2042c0620024006201c002480bd01ca05500ab007102ae0560086810000aa054807380ae⟩, ⟨0x7c83a41920c305c01c00b203a,53,0x7002e016c036008e02220440060813c025600a0032006000c4013c027006b02b4019c02a812202a40290024801101ce044c07480c402040394081810a0216054c086015402ac01c4057004400da02600170024006201c0080015702b0043405e809d⟩, ⟨0x24807c83c01d20d7064030c1700a804c81c007402d,46,0x4f805e00ea0134027806501b804e40a2014a0290010407300a4020e0420085010e02a604300390044015e01bc05b80d900e0042c04e8085010801b402480bd01ca05500ab007102ae0560086810001d8054807380ae⟩, ⟨0x12404001f20d806a830c1820b804c8100074034,21,0xb9026a033c079805e00c002f406300c901ca054c086007100e40364038010002ae0560086810b⟩, ⟨0x8841f20d806a830c16a099,7,0x2e406780f3017a031806480e5⟩, ⟨0xcdd08844180f406c035418609901a80b404000c,13,0x14007000dc04c80ce004002e805c80bd018c0324072810b⟩, ⟨0xe083e41d20d806b83541860ad05402640a003a01a80b4040008,44,0x7e006c06b011e01a8045c08d815f000a048009080410018013403280dc0288050009a0137026a040c082010502aa054c08600bc0212027402e801800e0011402480bd01ca05500ab007102ae05600868100⟩, ⟨0x4ba24807c83c41d20d806b83541860c105c02a013205001d00b4040008,26,0x7f014601c4038c06f807700d403740b0015d0102040c0828109021401c806c80700200055c0ac010d0216039c076011a⟩, ⟨0x1860a8034018409204101a80b4052020,11,0x1fc004812200b00138022804b001c004c00e010d⟩, ⟨0xf9074830c1700a8038016407402d,57,0x5f01e004c807e01300286050407b00cd01b6022406780f300c0058803581610234057007601520092039c08100e5020a04240850153021805500ab0071015c011004c002e004800c40380100017a027400700130038021404a008701240218042015b02ae0560036810d⟩, ⟨0x140078030c1800b605a018407402d,12,0xac01a003f006b00c2054c086007102ae05600868100⟩, ⟨0x3783a40078030c1820b605a01c00d006102080b4040008,21,0x9b01700034025004200b001a0040807e00c2054c0860122024a029008500bd00ca055c0ac010d⟩, ⟨0x7c83a41860b8038016407402d,53,0xdf01c601dc03c8165013e059006e0136028804a8094012500520284052002b018603a80b18103020a0428087007100e40110057806f013002dc01700d9004800c405e80700200042c04e800e0026007004a008701240218042015b02ae0560036810d⟩, ⟨0x3e41d20c305c01c00b203a,73,0x20040023806580ed015a000004d8004008e0028023006500dc037003301440284018c026007c02020488094012900c203c80520029005603a802880e700940548029805502cc024804a0086010e0038042015b013a0424085009e021c054c086001c002605500ab007100e402b8036806f013000b806c8024006202f4038010002ae0560086810b⟩, ⟨0xcdd03e41d00d806b83541860c105c02a40e0018,17,0xa801b403a00560151025a04a4014810a0216040007700a3021c030c01200bd⟩, ⟨0x1f20d506183041700ad038016408203a,48,0x7401d001b80ad019c03a007c802502a004b4092807e027804f409d80a50156043c0420087012805a0030802b0204040c0850153021801c4036809801b2042c0b380a3021c030c0738081004800c4038010002ae056008680bd⟩, ⟨0xf906183041700ad038016408203a,59,0x8003004600fc05880d001ac018403280fb004a009c01680dc02a004b40a20127024804f009e813a0276029408780940108024c043009202d20408081815502a60430038806d013000b806c810b02ce028c087000f0094030c0738081004800c4038010002ae056008680bd⟩, ⟨0x4c825c08003e41860b805481c00b205502080e805a029,40,0x3c0160058006101f4007c01680dc024605400968144014804f009e813a0156043c04a00840126021808101030214042c0a9810c00e201b404c0024006201c0080015702b0043405e8167⟩, ⟨0x7c830c1820b8038016408203a,47,0x164051002500ae04b4052013d0156043c0420087012801840b4002b012405ac029816a0186039c02500810106020808101030214054c086015600e201b404c00d9004800c4038010002ae0560086810b02ce028c05e810e⟩, ⟨0x4001d00d806a83241860c105c0100074018,20,0x4c01d80968139027a043c0620102020601c801700d9004802f4038010002ae0560086810b⟩, ⟨0x4901c008003e41d00d806b83541860c105c026408003a,22,0xa300fe01c6046006f80d200ee01a803b007902060414084810a00e40364038010002ae0560086810b⟩, ⟨0x9904b024811807c01f20f107403601aa0d00618304170070,12,0x150029c054810a020003b805180bd021c03b00a900ae⟩, ⟨0x7c83541860c105c01c00b203a,39,0xa4062812c02de02b00a8814d027204e009b816e01e401e0076015201ce05a004a0087010805b4057006d013000b806c8024006201c0080015702b004340858167014602f4087016c⟩, ⟨0x3e41860c105c01c00b203a,36,0x22c03e00a8014e00f601e809e013b021e02500420093010c02480b8016c0146041c081010302120428087006d013003640120031017a01c0080015702b004340858167⟩, ⟨0x3e41860b803801640aa03a,36,0x20201540790164005a0370092812d0288029009e813a0156043c04a00840126021808101030214042c039006d013000b8012003100e004000ab8158021a02f40b38171⟩, ⟨0x6182a00e004902080e806a02d,16,0x2c4014002480bd01ca05500ab0071008801b4038010002ae0560086806f⟩, ⟨0x78030c1800b605a01c007402d,6,0x928164014802f4085006d⟩, ⟨0x46022108003e41e20e806c035c1aa0c305c02a4132070,12,0x1500368074010a0200022c04200aa02ae05600868151⟩, ⟨0x23011083e41e20e806c035c1aa0c305c02a4132070,3,0x41808e8175⟩, ⟨0x7c83a01b00d706a830c1800b805a01c0074018,30,0x94817602e803700a2012d025000a4061817300aa040403080f20216054c086007100e400b80120070020002f403580840154055c0ac010d⟩, ⟨0x3e41d00d806b83541860c005c01c0074018,43,0x17c0b980f001f804c809800ec00aa03700450143028205480a280ca019a039c0af00cf01e600ac0bb80840154040808281090214054c0860071015c01b406c8024017a01c0080010b00d6055c0ac010d⟩, ⟨0x1f20c305c01c00b203a,40,0x1aa05d006f8055019c0404012802601e404b40af013d027602ac08780c40108021c04a0178012405c80b8816701b200900170031017a0408081810b00e004000ab8158021a01c80368098⟩, ⟨0x30c17009903801640ae03a,76,0xd201cc03e8015008600f805c01060166026c02d00070120006404780be01b0032001d80df006e03380100061004a00b0013012d027204fc09f0010024c04f409d013b02b2037808900c4016c02800490084012a02580498033010e04080818104021404380a9810c017805500ab0071017a0424039004400da02bc037809802f20364038010002ae0560086810b⟩, ⟨0x24911087d83ac1c007c03601ae0d506182e012c07803080e806a019,31,0x200018006b01ea03d005c01060166046406980d402060414084010a02160438038012502b202d805e015402ac01c40ab8158021a040005e8109⟩, ⟨0x8c44420d5064830c1700b404c81c00b203a,39,0x3c406580bf006a05ec0a781440274037808900a0006c00d001480c4020e0428085810e00e001b4057806f013005e404a017a0284053809c812d00c2054c086007102ae05600868100⟩, ⟨0x46222106a830c1700b404c81c00b203a,66,0x7b80b401a20120032006a00ec02c8005804d00ea0114033804b00aa01400a9012200ba01240738159018602d80500029005c0220019000e010805f0077806101ca042808701530218007000980bc02a8055803880bd021201c8057006d015e01bc0bc80d900e004000ab8158021602500bd010d026204e40968133⟩, ⟨0x7303300f806b83541860b805a82640c205902800e805e018,38,0xac8008016c006804600880092039c01f80df0108030c0610012018a00a80168029005c0394085815502a6043005e015402ac01c405e8109008801c0080015702b0043404c00cf⟩, ⟨0x23111083541860b804c81c00b203a,52,0x8000bc032803f01ae035809d00c002b2037806200b60140021001a003202fc0168048809c0176032c067817d025a0428087015502a6043005e015402ac01c405e810900da02bc037809802f20364038010002ae0560085809402f404340a1013e⟩, ⟨0x1c807c030c13207203801840b2019,11,0x3780500084006800c8085010e02ae05600868098⟩, ⟨0x87438016008003fc1f00f106e830c1700a004f01840a003a,25,0x80008601a402000e0007e037c085815502a6043005e015402ac01c405e810900e40110038010002ae05600868099⟩, ⟨0x7581fe0d806b830c13e099,5,0xd301c803580818105⟩, ⟨0x46021d0e003fc1f00f106e830c17009e04c81840b203a,25,0x12602b2060405b008a0110021006f00bc02a8055803880bd02120364038010002ae0560086810b027a051c0488098⟩, ⟨0x22106a830c1700b504c81c00b203a,64,0xa4014c02a0017000c004008a00a40306023800d00c701c2038001f80df030404d8095012802fc0170075805a0122027007f80cb0198033c08380bd02040414084810a021605540a9810c02ac01c402200700200055c0ac0098012805e80868142025c04bc09f014b028e060009e817f02f202bc037806d⟩, ⟨0x66e84421d607f83e01b00d706a830c168099,13,0xce0172037c0788182023e041c05e80c601920394085814e⟩, ⟨0x3e01e00e006181c80e006102f016409a01d,8,0x7a025c09300a0014802f4085010e⟩, ⟨0x9903900fe07e83e01c00dd06a830c13207203801840bc05901a808003a014,21,0x7c0072015400a801d016a022004200de030c00580470115013204380ab8158021a02600170180⟩, ⟨0x11083541860b804c81c00b203a,64,0xf800e402a8015003a02d4044008401bc061800b003c011a047005d01870134034c06b00df006e033801000cb01fa061403080f2030800b80c00147027a05fc09f0142017a040806300e50206041008281090214042c0870153021801c4039004400da01c0080015702b002bc037809802f202500bd010d⟩, ⟨0x6a830c17009f04c81c00b203a,50,0x3a80b202e6029803080b3019e06080150153021802f00aa015600e202f40848098028a05240a600c50140022004200c40214043802a815201ce030c0148180027605e4057806f00da02500bd010b00e004000ab8158021a04a40c400ae⟩]
def os : List (Nat × Nat) := [(346,0x3e41e00c906183041700a803801a00b203a), (347,0x7c83a41920c305c01c00b203a), (348,0x24807c83c01d20d7064030c1700a804c81c007402d), (349,0x12404001f20d806a830c1820b804c8100074034), (350,0x8841f20d806a830c16a099), (351,0xcdd08844180f406c035418609901a80b404000c), (352,0xe083e41d20d806b83541860ad05402640a003a01a80b4040008), (353,0x4ba24807c83c41d20d806b83541860c105c02a013205001d00b4040008), (354,0x1860a8034018409204101a80b4052020), (355,0xf9074830c1700a8038016407402d), (356,0x140078030c1800b605a018407402d), (357,0x3783a40078030c1820b605a01c00d006102080b4040008), (358,0x7c83a41860b8038016407402d), (359,0x3e41d20c305c01c00b203a), (360,0xcdd03e41d00d806b83541860c105c02a40e0018), (361,0x1f20d506183041700ad038016408203a), (362,0xf906183041700ad038016408203a), (363,0x4c825c08003e41860b805481c00b205502080e805a029), (364,0x7c830c1820b8038016408203a), (365,0x4001d00d806a83241860c105c0100074018), (366,0x4901c008003e41d00d806b83541860c105c026408003a), (367,0x9904b024811807c01f20f107403601aa0d00618304170070), (368,0x7c83541860c105c01c00b203a), (369,0x3e41860c105c01c00b203a), (370,0x3e41860b803801640aa03a), (371,0x6182a00e004902080e806a02d), (372,0x78030c1800b605a01c007402d), (373,0x46022108003e41e20e806c035c1aa0c305c02a4132070), (374,0x23011083e41e20e806c035c1aa0c305c02a4132070), (375,0x7c83a01b00d706a830c1800b805a01c0074018), (376,0x3e41d00d806b83541860c005c01c0074018), (377,0x1f20c305c01c00b203a), (378,0x30c17009903801640ae03a), (379,0x24911087d83ac1c007c03601ae0d506182e012c07803080e806a019), (380,0x8c44420d5064830c1700b404c81c00b203a), (381,0x46222106a830c1700b404c81c00b203a), (382,0x7303300f806b83541860b805a82640c205902800e805e018), (383,0x23111083541860b804c81c00b203a), (384,0x1c807c030c13207203801840b2019), (385,0x87438016008003fc1f00f106e830c1700a004f01840a003a), (386,0x7581fe0d806b830c13e099), (387,0x46021d0e003fc1f00f106e830c17009e04c81840b203a), (388,0x22106a830c1700b504c81c00b203a), (389,0x66e84421d607f83e01b00d706a830c168099), (390,0x3e01e00e006181c80e006102f016409a01d), (391,0x9903900fe07e83e01c00dd06a830c13207203801840bc05901a808003a014), (392,0x11083541860b804c81c00b203a), (393,0x6a830c17009f04c81c00b203a)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 346 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x39c9ca0e3a71b3849c1ce0a6fd3781b44d8c6b23579a78d026562fe17b0bca5e32f11748b945c92e19704b745822b6952ca784eb274928c91647f22110ec8063f41f88f9074639f1ca0db06d43641ab0d105e62df16d8b6059029914789e04ec24311e02a40d4010 else (if page<2 then 0x7503a7dd36e81732b991cc4e5571fb8edc5adfa6f7b56dab2d586a334b1a46d1e68133f59f8cdb648323d8e2c6e61c30a984cc255f9af0174eb5f5aead695e2aa3550aa81524a8f54629d14509bd4cd264531e9894aea5652208d145ea1e90e87da3e01e24ede766 else 0xa9c54869ff483a3bd152891437a10d07a83941ba0c50467ff3fa9f6cf1677b38a9c4ce227033779b4cd6669b334999ccca653324991cc2e5e526191c466e3231838b8c5562a715289c44de22709a83ec052016fd17be3d85eb0f567a9bd3de8cf3d76b3b55da8ea3)) else (if page<4 then 0xc6be35b1a78d2c5e62eb1658acc52628f135898c4761ff0fd875c3961bb09783ec1ae0bb04f819bfc5fcef1f734b96dcb2e2370fb795b7adb96d5b67db12d6767ab39d9c2cdf663b315986cb1636b19d8c2c31617b0b5852c155e5ada5652b03573ab955a6ab553b else (if page<5 then 0xdd5ee9b73db9cdcd6e67719b8bdc56e27711b87dbbedc76cfb66daded57683b40d9fecfb67bb3cd98ebef553a90d44e9a34cda64d216907463a2ad0ee86f3e19dcce9e71f343998cc665fb2f5979c9964c726192ec96e4b325792ac94e497247920c8d64672098dc else 0x3883c33e18f0bb85bc2ce15f043807c01dfc6fcf7dfbeddf0ef7f7b7bdade16f0777dbbddde6ee376fbae))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 7234 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 7234 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 7234 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 7234 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 7234 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 26, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 7234 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 346) : 0 ≤ seedRef (i) ∧ seedRef (i) < 7234 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 7234) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (i-0) := by
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7234, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) j)) : ∀ w ∈ ws, Sat f (val w) := by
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
theorem osLen : os.length = 48 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 48, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<48) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<48) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State1]
  by_cases h : i<7234
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7234 < 48 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7234) hj
    change Sat f (wantedMask (i-7234))
    rw [q]
    exact outGood f good _ hj
