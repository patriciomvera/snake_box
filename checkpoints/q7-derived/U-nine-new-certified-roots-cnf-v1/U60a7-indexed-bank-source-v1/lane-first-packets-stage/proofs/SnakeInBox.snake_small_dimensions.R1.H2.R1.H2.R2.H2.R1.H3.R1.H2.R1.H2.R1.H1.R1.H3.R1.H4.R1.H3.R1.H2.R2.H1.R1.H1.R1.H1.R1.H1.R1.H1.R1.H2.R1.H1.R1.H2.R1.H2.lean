import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x49802800c004, 0x10e004, 0x1680a404a005, 0xad810c006, 0x3380a404e007, 0x9402a00d00300148098048008, 0x9402a00d003801800a4048008, 0xae811400a, 0xa603300d805c028013409400c, 0xb08124012, 0xab03580ec05e02b814808c016, 0xcc03601700a004c8258110018, 0x492018, 0x3c80e4052019, 0x3c8104072019, 0xb3013801c, 0xb3813c01e, 0xa0030010004101e00e0060020, 0xb48144022, 0x3380bc052027, 0x1c80dc052027, 0xb60150028, 0x2080e406a029, 0x3c80e406a029, 0x3c80e406e029, 0x3c8104072029, 0x4ba02c, 0x5681b407a02d, 0x3881b409a02d, 0x5682ac11a02d, 0xd703b81600af055029811c02e, 0x3881bc0ce02f, 0xb803c010007103601a00a0030, 0xb803c010007103701a00a0030, 0xb803c010007103701b00d0030, 0xda03d01780b805a8290128034, 0xda03d01780b805a82c8148034, 0x4ca034, 0x3c8104072035, 0xba817403a, 0xe0030417c0bc05c02c0140040, 0xe004001820bc05c02c0140040, 0x4081e40e2041, 0xbc8184042, 0xe603b01b80d0066831011804c, 0x4fa04c, 0xbf819c04e, 0x4fe04e, 0x3881bc0ce04f, 0xc581cc066, 0xc681d406a, 0xf703f81e00ef075039819c06e, 0xc881e4072, 0x5b826412e087, 0x6b826412e087, 0x67832418e087, 0x708364192099, 0x7e82f415a09d, 0x4b20a8, 0x7483941920a9, 0x4ba0ac, 0x6082f416a0ad, 0x7e82f416a0ad, 0x7e830417a0ad, 0x4be0ae, 0x6082fc16e0af, 0x8083f41c20c1, 0x7883a41ca0c9, 0x7c83a41ca0c9, 0x7e83841ba0cd, 0x5420f0, 0x408129, 0x410129, 0x414129, 0x37ae129, 0x40412f, 0x37ae12f, 0x37ae141, 0x40814d, 0x40c14d, 0x37ae14d, 0x40414f, 0x37ae14f, 0x37ae157, 0x410171, 0x418171, 0x37ae171, 0x438199, 0x444199, 0x454199, 0x4341af, 0x43c1b5, 0x4381c1, 0x4401c1, 0x4481c1, 0x4581c1, 0x4381cd, 0x43c1cd, 0x4601cd, 0x4341ef, 0x40a203, 0x412207, 0x41a20b, 0x43a21b, 0x44221f, 0x44a223, 0x452227, 0x45a22b, 0x46222f, 0x15009f84f826412f09744b0248, 0x35b9ac7, 0x3615af5, 0xe005, 0x46005, 0x86005, 0x86007, 0xa4012007, 0xa4012005, 0xb401a005, 0x11e00f, 0x1a009, 0xa2021, 0x162031, 0xb601d, 0xb601f, 0xb6013, 0xb600b, 0xb603b, 0xc405a029, 0x1c406202d, 0x1c40a204f, 0x1c40a204d, 0xba05b, 0xbe05b, 0xb6053, 0xb604b, 0xce043, 0x1ca065, 0x1bc0ce027, 0x1dc0ce027, 0x19c08e027, 0xfa05b, 0xfe05b, 0xe605b, 0xd605b, 0x324112087, 0x324132089, 0x33415a08d, 0x27c11e087, 0x2bc11e087, 0x33c11e087, 0x16208d, 0x1a20b1, 0x12a093, 0x17609d, 0x17609f, 0x38414209f, 0x38414209d, 0x304142099, 0x384142099, 0x3841820a1, 0x3041620ad, 0x17e0bb, 0x1760b3, 0x34419a0c9, 0x3841a20c9, 0x1ce0e5, 0x1d60e5, 0x1e60e5, 0x1ca0c3, 0x1ca0a3, 0x3b41d20e5, 0x3d41d20e5, 0x3a41ca0c5, 0x3a41ca0a5, 0x1fa0bb, 0x12e017, 0x14e027, 0x172039, 0x1b605b, 0x1d2069, 0x202081, 0x6e436c6323, 0x6f041fc07e, 0x198e1618aec56e004, 0x69c34862eb, 0x35edacb, 0xd656a7419804c, 0x6b2b4e22f3, 0x679b3722d3, 0xcf466e45b22d3, 0x67a33762d3, 0xd0b66ec5b22d3, 0x685b37a2d3, 0x34259e7, 0xd0a679c15c02e, 0x34299e9, 0xd0b67a415c02e, 0x347da13, 0x3481a15, 0x3485a17, 0x34dda43, 0x69bb4822eb, 0x3535a6f, 0x3539a71, 0x6a734de2f3, 0x358da9b, 0x6b235362ff, 0x3591a9d, 0x6b2b53a2ff, 0x35e9ac9, 0xd7b6b241ac056, 0x3611add, 0x3645af7, 0x3669b09, 0x6cdb612315, 0x366db0b, 0x6ce3616315, 0x6d9366e31b, 0xdb26cd4636317, 0x6d9b67231b, 0xdb36cdc636317, 0x6e4b6ca323, 0x1b92db18c8c1e0070, 0x6e536ce323, 0x1b94db28c8c1e0070, 0x37adb9107f03e00fc078, 0xde06e4c1f0078, 0x4340c20510248114086, 0x10d031814c096047022010e006, 0x8801a00b00500238118088, 0x8901a00b00500238118088, 0x8981a00b00500238118088, 0x8a81a00b00500238118088, 0x8b81a00b00500238118088, 0x8b01fc0fc07903a81b40ba, 0x10f04001fa0f4076037017807c, 0x11404001fa0f4076037017807c, 0xd20684c168034, 0xd216854168034, 0xd916c2c1c0060, 0xd9b6c241c0060, 0x1b38d848c541c0060, 0xde06e4c1f807c, 0x37adb9107f03f00fc07c, 0x3781b9107e03e00f8078, 0xd20684c16c036, 0xd376904180040, 0x1a6ed1f8bac180040, 0x1a70d208bac180040, 0xc58628043, 0xa804b8258, 0x198c049022810c05b, 0x66e859e2cd, 0x6630130018, 0x12c04a00d00300148098048008, 0xcc60aec124086, 0x9601620af, 0x1b66d858c6c0cc064, 0xdb16c240d4064, 0xcdd663403c01c, 0x6a680ce05b, 0x6cdc17605b, 0x372a05b, 0x6c8c0c805b, 0x6e4b61231b07001c80c8060, 0x1b64cc68c6c0ce05b, 0xde06e4f66e32305881f00e006a, 0x337005b, 0xc586282f2, 0x6f5b72605b, 0x288084022009002800c004, 0x35342d31678b3408400a, 0x6cd01c0060, 0x6a685d605b, 0xbf829c0ce033816c0a000e, 0xd370b645a605b, 0x66e817605b, 0x1b6407282ec0b6004, 0xcdd0078038004, 0xe907283240c205b, 0xcdd033c11e05b, 0x14405b02100a4044009, 0x66f331e05b, 0x17583940b6023, 0x66e812605b, 0xd646a6c2980cc038816c05a00c, 0x1a6ecf38bac4b017009703c016207903881a00ce029, 0xff074839419205b, 0x9402a00f206801a80b4052008, 0x4a01500a2034019c0b604201c00b4052022, 0xe9072832411605b, 0x5301fa0f007603941c20c405882280d805b02180b4018004, 0xa604a01fa0f007603941c20c405882a0114079034016c052008]
def ts : List Step := [⟨0x5302500fd07803b01ca0e106202c415008a03c81a00b6029,50,0x1600450038047807080d200c0036c037806700620408072012401100000000811a00e801d403c01250112029805480aa003403ec023003a00fc00c804800a701c0041c01a008f0150025c04c011c01ac035003700ce0224009c057807f⟩, ⟨0x36c79e71918c6c5d62580a683c01cc0b103c81a00b6029,26,0x6800cd01a4047c086806f0062035c06c00db01b4037c06f005400960438032806400a0013c02700d601a801b80670112⟩, ⟨0xfd07803b01ca0e106202c415008a03c81a00b6029,46,0x6800cd01a4047c086806f0062035c06c00db01b4037c06f0055009604380330064009401240238126024e029801d0034011e02a001900a7017a004808e00aa0218035808180d400dc03380890027015e01fc0480089⟩, ⟨0xdb26c274de31b,10,0x6800cd01a4043403780d701b0036c06d00d6⟩, ⟨0x35382eb16c8b4c18405b,11,0x45c0600072019000ac05c80cd019801ec03e0114⟩, ⟨0x7e83c01d80e507083101620a804501e40d005b,76,0xda00940060026001c0044017802d0036020804180790044008400f80c50054032007c80b90178043406e810201b2036003780d201a004a802b004d021c038406f0129018e031008a00be002a04a0054801a0218037007001070068023c05400320120029c05d00d50210022403d00a1007803ec0230040020200e8009011c0154035003700ce0224009c057807f⟩, ⟨0xfe07e83e01e00ec07283841880b105402280d005b,56,0x403fc08b8013017e046806180c4002a031c08a00ca01f400c406b812901b6036806f004a01c6038809580b60206035806a00bd00dc0048067011c0224009c0578089014c02a800d00fb008c01ec03e007f021800d004780a80064024005380b7011c01e8080803a⟩, ⟨0x1a6ecf38bac4b00fe07e03e01e00e505881a00b6029,28,0x23e015802600f501e800c406f80b601b6040c06b00d400dc03380890089014c00c804800a701bc03cc04680b7011c00d004780a8⟩, ⟨0x69b85a60fe07e03e01e00e505882a00d005b,55,0x3fc025001301e800c405b00db0206035806a006e019c0440062800200ea01c805f8010001e045808a809b0134009c0968015022802f404480a6003403ec023007b00f801f803f810c00640240053807a020200e806f00f3011a02dc0470034011e02a006400c9⟩, ⟨0xdb203940b6023,5,0x27022c0470038807f⟩, ⟨0xfe07e03e01e00e505882a00d005b,20,0xdc03500670129019604b8009012f01bc03cc055008d0068023c05400320120029c05b808e⟩, ⟨0x7f03e01e00ec07283101620a804501a00c005b,50,0x8f80cd00ac013008680310216038c08700dd002a03c808480f10254035006800bd00dc034800900ce00de047008900f0004e04b00578130014c02a4055003a00fe023408601080112037007001070068023c05400320120029c05b808e⟩, ⟨0x3645a9bd0a679c64631b0a603c01cc0e006483041780b805b82c015a0a004381800b604001680a404e00c,25,0x5f00d600a00748041012a030c04980a40026047801880e101a4037406d006f01e203c0070010701a801b80670091⟩, ⟨0x6c8b4dc32318d8b4c57614c09403f41e00e606482f01600a803c81a00c005b,49,0x6900bc0160014800b008400e0099009e006a03e007f00f6003200340590014012200180028100000401d403b011d022e041005f80c40100031c00a80ca0228006801e00fb008c00e803d807c018c030805e810c0224009c057807f⟩, ⟨0xe907283601a00c905c02bc14c0a004c825810e06e02d80b8030006,32,0x3c00cc00e803701ce0394031805a00d2019c02c005700160298053801a007803ec023003a0262048c09001180088010c01d80ad015602d00490095⟩, ⟨0x1ac9d0a0b4c2ac0e907283841920b805301d80dc05b02300b8030006,27,0x34c0050036016004d001c009f020003f808e8104017e030c062007b00f8021404300d502100224003812300fc02f408600a5⟩, ⟨0x5a61560a604a01fa0e907283841920bc03c816c052005,81,0x80038020c05d804501d801a002e80290084028007c80c7026a022c046008a0026040803780d201a0006400680b20162033405e0006000a00ac001007500ec01c803800a901580210043808d01c002e806a808101c204a409981310240011005680ab000e048c03f01180210022405a00a601a801b80670112004e02bc03f80320120029c0838034011e02a000d00fb008c010c01d003b⟩, ⟨0x2880ce05b014809c044004,5,0x10f0008022003e807e⟩, ⟨0xd4e69bc5d62d315d83080b6004,15,0x2e0004811b000600000608073019000ac05c80cd019801f403f0001⟩, ⟨0x1b9316983a41ca0e106482d40b6029,85,0x230132016c072006800ce017402e00290084028007c80bc0032005c059010d0244022006e810201b2036003780d201a004e006380c4017e045c0008136015202a805600ae003401ec03e00dc01c0041c05d00d500a6047001380af00fe04cc01f003c01f6011801d00500094043807180f3011a02dc04701310240011005680ab000e048c03f0118006402400538034011e02a00840089008600ec05a00a6⟩, ⟨0x1acad4e853019807102e012805a00c,4,0x10007004180bb⟩, ⟨0xcdd0bf82e00f007603701a00cd06202c014008c04402000e206c034019c0b6030,10,0x3400e600c20464016002e010600c00100022⟩, ⟨0xcdd038414205b,7,0x3f4008000f0138027403d807c⟩, ⟨0x33742fe0b803f41e80f007603701a00cd06202f01600a00470230110071034019c0b602d,12,0x3804ec01600b500c203b4034006a01cc03a00468081⟩, ⟨0xdc98b4c1d20e5070832416a05b,91,0x208089802e012c01dc09e813c0126011409d009101f801d808e81170208030006400b90178043406e810201b2036003780d201a2034009500150272029405480ac003401ec03e0084010e037007000ba01aa014802b00e1025204cc01f003c01f6011801d0050009404380718131008802b40558007024601f808c0108011200ec05a00a601a801b80670112004e02bc079808d016e0480047007f006402400538043020e00d004780a8⟩, ⟨0x6e4c5a60e9072832416a05b,55,0x334068010d01a4037403780f201e203c009f013301a801b80670112004e00f805780500094038c079810e014c00f007d8046007401fc04681080112037007001070068023c05400320120029c05b808e000e01f80988123024004600220043007602b405580b4⟩, ⟨0x36c831b07303800c005b,9,0xce020a01b801880d401b603c408880da⟩, ⟨0x1bd7d0a679f3742fe07e83d01e00ec06e034019a0c405e02c01500a0044021c0e2068033816c052008,18,0x618095002604f4002805600940200001011700f601f000d0093007803ec023003a⟩, ⟨0x1b91d916b234dc32318d8b4c57614c07f03f41f00f407803b01cc0e106483101780b0054021c0e206803381800b6008,44,0x104044c017009600ee04f402a805100cc01900248047026603880a08093008a047801e008e017a043005280cf020a005408a013c00ec045c05f80c4018e032801380af00fe01ec03e001a01f6011801d0091⟩, ⟨0x16983f41d20e506482d40ce05b,94,0x9a0038006a030c07f00f60114004c058800d003002c80028122009003880328050009e050807e000200e004f008e8117017e031006380ca004e00f805780ac007801ec03e007f011c0420003807e0262048c0900044015a02ac05a00c2017a04300528140023002980850080003403ec023003a0234005408a00cd005602a406800d200de036006d0032014e00ec044012f01bc02a805b00df0206035003700ce020a02400448043027e00d004780a8⟩, ⟨0x69bb4279bacc603f81f80e506c02e014008a044016c06c018,16,0x1600d402c80f600d6032807e00eb004e047408a80a7015001fc05980fe⟩, ⟨0x7a030417c0bc05c02d41640b00520280080034,5,0x6800b601740120028⟩, ⟨0xb4c1d20e506482d40ce05b,81,0x3d028a028c051002701ee032806380c4017e051001c009f012403f800c800d003002c80908122009403d407a0143016c0468081801501a8045003700cd019c00ac08501050110022405480aa015802b800d003c01f6011801d007f011a02dc0470131024604800220043007602b405580b4018402f4086012f01a0034803780d801b4050006f013f0068023c05401180064024005380a6⟩, ⟨0x5a60e9072832416a05b,29,0x11000e400400078116013602680138112019c01b806a00d601b600c40a300de027e029803d807c00fc01fc01a008f015000c804800a7⟩, ⟨0xde003940b6023,11,0x3cc05780de004e04bc08e007f011a00d004780a8⟩, ⟨0xfe07c03941760b405401a00b602d,49,0x121009403d407a00b60206046806a001501de01b808a00c9019c0334088002b01a001c80690116018801bc06f00bf01b003cc008000f022a0418057809b01340224054807b00f801f804680900068023c0540012029002dc04700aa⟩, ⟨0xdc883f81f80f805401f80f806801a80b4052008,5,0x121009403d407a00b7⟩, ⟨0x1b91d916b234dc32318d8bac5a62bb07f03e01e80f007603981c20c906202c015008703c81c40d0067030016c06a008,53,0x6200d800b0075001c012804ec008002a01fa03e0007803f0072024c0228142023c0154027806600ca012402401210078031806100bd0218029404000cf022404f003b0117017e031006380ca00f601f0048814a002a0450047008d003403ec023003a⟩, ⟨0x36c80e907283240e205b,79,0x3e001f801602840488028004a01c4052c056003c0210001c03f0131015a02ac06301400230034803780d801f8047405f80c4018e048c0850031014c052808d00fa01ae036806d80d601dc032806100bd0218005408a01290064029c05b010301a801b80670112004e05240a38012029002dc055007f0120022401a008f01500480047008d003403ec02300430074011001d80b4⟩, ⟨0x1b64074839419205b,50,0x90804a01c6043806f814c023403b800a80fa0194045006b80db0252036801a008f015000c805380c2017a043006b010301a801b80670112004e05240a38012029002dc04700aa0240006807d8046008600e8022003b016801fc0480089⟩, ⟨0x1d20e5064816c084029,67,0xfc09b00f901e00064037800601a400080680117019a02fc06500c401dc03bc090811a007801ec03e0118018402f408600f3011a038c04080e1020e01280280053021c03780a68034011e02a005c80bc005602a405d00d5021002240138149028e00480a400b7011c02a8090001a01f60118021803a008800ec05a007f⟩, ⟨0x1a70d20e6e85fc2eb0b803f41e00ec06e034019a0c405e82c015a0a0044021c0f2071034019c0b602d,18,0x31006c005803a800e00940276004001500fd01f2003c01f803900f601f00408093⟩]
def os : List (Nat × Nat) := [(294,0x5302500fd07803b01ca0e106202c415008a03c81a00b6029), (295,0x36c79e71918c6c5d62580a683c01cc0b103c81a00b6029), (296,0xfd07803b01ca0e106202c415008a03c81a00b6029), (297,0xdb26c274de31b), (298,0x35382eb16c8b4c18405b), (299,0x7e83c01d80e507083101620a804501e40d005b), (300,0xfe07e83e01e00ec07283841880b105402280d005b), (301,0x1a6ecf38bac4b00fe07e03e01e00e505881a00b6029), (302,0x69b85a60fe07e03e01e00e505882a00d005b), (303,0xdb203940b6023), (304,0xfe07e03e01e00e505882a00d005b), (305,0x7f03e01e00ec07283101620a804501a00c005b), (306,0x3645a9bd0a679c64631b0a603c01cc0e006483041780b805b82c015a0a004381800b604001680a404e00c), (307,0x6c8b4dc32318d8b4c57614c09403f41e00e606482f01600a803c81a00c005b), (308,0xe907283601a00c905c02bc14c0a004c825810e06e02d80b8030006), (309,0x1ac9d0a0b4c2ac0e907283841920b805301d80dc05b02300b8030006), (310,0x5a61560a604a01fa0e907283841920bc03c816c052005), (311,0x2880ce05b014809c044004), (312,0xd4e69bc5d62d315d83080b6004), (313,0x1b9316983a41ca0e106482d40b6029), (314,0x1acad4e853019807102e012805a00c), (315,0xcdd0bf82e00f007603701a00cd06202c014008c04402000e206c034019c0b6030), (316,0xcdd038414205b), (317,0x33742fe0b803f41e80f007603701a00cd06202f01600a00470230110071034019c0b602d), (318,0xdc98b4c1d20e5070832416a05b), (319,0x6e4c5a60e9072832416a05b), (320,0x36c831b07303800c005b), (321,0x1bd7d0a679f3742fe07e83d01e00ec06e034019a0c405e02c01500a0044021c0e2068033816c052008), (322,0x1b91d916b234dc32318d8b4c57614c07f03f41f00f407803b01cc0e106483101780b0054021c0e206803381800b6008), (323,0x16983f41d20e506482d40ce05b), (324,0x69bb4279bacc603f81f80e506c02e014008a044016c06c018), (325,0x7a030417c0bc05c02d41640b00520280080034), (326,0xb4c1d20e506482d40ce05b), (327,0x5a60e9072832416a05b), (328,0xde003940b6023), (329,0xfe07c03941760b405401a00b602d), (330,0xdc883f81f80f805401f80f806801a80b4052008), (331,0x1b91d916b234dc32318d8bac5a62bb07f03e01e80f007603981c20c906202c015008703c81c40d0067030016c06a008), (332,0x36c80e907283240e205b), (333,0x1b64074839419205b), (334,0x1d20e5064816c084029), (335,0x1a70d20e6e85fc2eb0b803f41e00ec06e034019a0c405e82c015a0a0044021c0f2071034019c0b602d)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 294 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x3b89dc0ede76e3b11d68e186f331f98d4c685cf2d81674b0e4b125512a491c48a20b90147f63fa1e98e0c6fc37c1bd0d886c035f1a78d0865e3291938c845e02ef1768bb05ce2c31608a104c625311e87c03d41e30f006a02c20df065829414608f03f01940ae049 else 0x6d0b681b3cd9c6cc3639b14d826be35c1acad626a33509a82d3e68c343d630b135892c45620b0f5872c29612b085692a014f8a7b530a97d4bca5d520a8c93f49f84fb265d3269924a824e926893349724b52248e546fa3411988cb46521ad0107fd3fe1ef4ef2778) else (if page<3 then 0x869c34219f03380e4022002fef7dbbebdecaf5e7adbd3de96f487763b3dd9cecd7663b05d80ebf75f3af5d6ceb3754baa1d44e9974c3a5dd2ce9373bb9cdcd8e6a731b961caee5672ab935c96e1c70d3861c28e08703b815be4dea6f13785bc0ddf6edb761b92dc7 else (if page<4 then 0x935c9a24cb25f92048c244522190fc86a423210907482640f20590148063331978ca45962c91638b14586293143897c4b2251126892448a24111e88e446a225111887c43a217108882c4121ff0fe87dc3ea1f10f7879c3c21dd0e887243821bb0dc86cc3621ad0d4 else 0x277b3bc9dccede76d3b59d74eaa74f3a69d0ce6e70737c9b6cdb26d33689ad4d5e68f33c98b4c4261b30897ccb5e5ab2d39694b465a12ad94dca4a4e526f))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 3390 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 48, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 3390 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 112) : 0 ≤ seedRef (i) ∧ seedRef (i) < 3390 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (i)-0) := by
  by_cases hh64 : i<64
  · have h := origin0Pg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := origin0Pg64 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 3390) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg112 : ∀ k : Fin 61, 3390 ≤ seedRef (112+k.val) ∧ seedRef (112+k.val) < 3790 ∧ seedMask (112+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (112+k.val)-3390) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 112 ≤ i) (hi : i < 173) : 3390 ≤ seedRef (i) ∧ seedRef (i) < 3790 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-3390) := by
  have h := origin1Pg112 ⟨i-112,by omega⟩
  rw [show 112+(i-112)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 3390 ≤ i) (hi : i < 3790) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (i-3390) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 3390+(i-3390)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt1 (i-3390) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg173 : ∀ k : Fin 16, 3790 ≤ seedRef (173+k.val) ∧ seedRef (173+k.val) < 4190 ∧ seedMask (173+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (173+k.val)-3790) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 173 ≤ i) (hi : i < 189) : 3790 ≤ seedRef (i) ∧ seedRef (i) < 4190 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-3790) := by
  have h := origin2Pg173 ⟨i-173,by omega⟩
  rw [show 173+(i-173)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 3790 ≤ i) (hi : i < 4190) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (i-3790) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 3790+(i-3790)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt2 (i-3790) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg189 : ∀ k : Fin 49, 4190 ≤ seedRef (189+k.val) ∧ seedRef (189+k.val) < 4590 ∧ seedMask (189+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (189+k.val)-4190) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 189 ≤ i) (hi : i < 238) : 4190 ≤ seedRef (i) ∧ seedRef (i) < 4590 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-4190) := by
  have h := origin3Pg189 ⟨i-189,by omega⟩
  rw [show 189+(i-189)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4190 ≤ i) (hi : i < 4590) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (i-4190) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 4190+(i-4190)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt3 (i-4190) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg238 : ∀ k : Fin 29, 4590 ≤ seedRef (238+k.val) ∧ seedRef (238+k.val) < 4839 ∧ seedMask (238+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (238+k.val)-4590) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 238 ≤ i) (hi : i < 267) : 4590 ≤ seedRef (i) ∧ seedRef (i) < 4839 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-4590) := by
  have h := origin4Pg238 ⟨i-238,by omega⟩
  rw [show 238+(i-238)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4590 ≤ i) (hi : i < 4839) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (i-4590) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 4590+(i-4590)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt4 (i-4590) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg267 : ∀ k : Fin 13, 4839 ≤ seedRef (267+k.val) ∧ seedRef (267+k.val) < 4976 ∧ seedMask (267+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (267+k.val)-4839) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 267 ≤ i) (hi : i < 280) : 4839 ≤ seedRef (i) ∧ seedRef (i) < 4976 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-4839) := by
  have h := origin5Pg267 ⟨i-267,by omega⟩
  rw [show 267+(i-267)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4839 ≤ i) (hi : i < 4976) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (i-4839) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 4839+(i-4839)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt5 (i-4839) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg280 : ∀ k : Fin 2, 4976 ≤ seedRef (280+k.val) ∧ seedRef (280+k.val) < 5013 ∧ seedMask (280+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (280+k.val)-4976) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 280 ≤ i) (hi : i < 282) : 4976 ≤ seedRef (i) ∧ seedRef (i) < 5013 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (i)-4976) := by
  have h := origin6Pg280 ⟨i-280,by omega⟩
  rw [show 280+(i-280)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 4976 ≤ i) (hi : i < 5013) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6) (i-4976) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 4976+(i-4976)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt6 (i-4976) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg282 : ∀ k : Fin 12, 5013 ≤ seedRef (282+k.val) ∧ seedRef (282+k.val) < 5054 ∧ seedMask (282+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (282+k.val)-5013) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 282 ≤ i) (hi : i < 294) : 5013 ≤ seedRef (i) ∧ seedRef (i) < 5054 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (i)-5013) := by
  have h := origin7Pg282 ⟨i-282,by omega⟩
  rw [show 282+(i-282)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5013 ≤ i) (hi : i < 5054) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (i-5013) := by
  simpa only [show 5013+(i-5013)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt7 (i-5013) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5054, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State7) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs238 : i < 238
  · by_cases hs173 : i < 173
    · by_cases hs112 : i < 112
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
    · by_cases hs189 : i < 189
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
  · by_cases hs280 : i < 280
    · by_cases hs267 : i < 267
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
    · by_cases hs282 : i < 282
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 42 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 42, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<42) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<42) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State8]
  by_cases h : i<5054
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5054 < 42 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5054) hj
    change Sat f (wantedMask (i-5054))
    rw [q]
    exact outGood f good _ hj
