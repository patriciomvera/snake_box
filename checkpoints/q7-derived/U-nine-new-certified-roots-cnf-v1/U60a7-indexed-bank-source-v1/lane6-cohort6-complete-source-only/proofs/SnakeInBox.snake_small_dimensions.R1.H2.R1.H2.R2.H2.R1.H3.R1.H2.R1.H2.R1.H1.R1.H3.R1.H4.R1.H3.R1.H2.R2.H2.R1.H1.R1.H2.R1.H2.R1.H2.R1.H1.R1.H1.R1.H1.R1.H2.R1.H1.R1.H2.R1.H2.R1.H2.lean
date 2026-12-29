import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0xd85ea7342a0f806082e416c004, 0xe005, 0x64012005, 0xb401a005, 0x9402a005, 0x11402a005, 0xdeb83a01b00cd05481c4030005, 0x99026803b01a80a4032005, 0xa401e40ca04f02480a4032005, 0xdebe6e80ca05502200b4032005, 0xdeb82600ce06102480e0032005, 0x1bd704c02000f206702480e0032005, 0x68541820b905480ec032005, 0x5200f20680268124032005, 0x6f5c1300790328154032005, 0x1a80b404a005, 0x3280d404a005, 0x12400d404a005, 0x4900b403300ec04a005, 0x11404a005, 0x150019404a005, 0x25807103280ec05a005, 0x6c2c2580f003300ec05a005, 0xdeb83c00e2067026812405a005, 0x66302300980308154070005, 0x33d212c0560194076005, 0x342824809602b0076005, 0x34282a009602b0076005, 0x32815408a005, 0x290068026812408c005, 0x29006802b8134092005, 0x6bd353614808003941c20d805682800d006002c0140092005, 0x35e9ac70a403841b20680338140092005, 0x2900790388154092005, 0x1b66d8585200f206a0328184092005, 0xe806302bc1520a404b021c050006, 0xe806b83401920a604c823810e006, 0x331c14803401840b004900b8054014008, 0x198c12404600f206101c0064028008, 0xcc6046013005801c0080028008, 0x5200ce0580280124088008, 0x5200d0058028012408c008, 0x198e0248048014009, 0xdeb82a40c2009, 0x7600b, 0xa603300d805c028013408800c, 0x980430104042012, 0x76013, 0x9a02d007803801a80c8048014, 0x26c06701d80e006e016, 0x12e017, 0x2000f207883a01a00b805802a41440a004c8218050018, 0x980438190076018, 0x98043819c076018, 0x4c0218076018, 0xcf40260076018, 0x35381a9050821c080018, 0x6630130018, 0x492018, 0x104042019, 0x1b380700300042019, 0xbc02000f20740340160052019, 0x3c8164092019, 0x3c81840b2019, 0x33d00a805100a003c01c, 0x19ba04f027003c01c, 0xcdd663403c01c, 0x7601d, 0x7601f, 0x50018004101f00f0070020, 0x2800c003c8104076020, 0x1a4106001e4076020, 0x184082021, 0xcdd0260082021, 0xa2021, 0x19e805102600c2021, 0x142021, 0xcdd8300080022, 0xcf466ec144022, 0x76023, 0x4b00e204d01e00b4054024, 0x9a02d00f206501d80e006a024, 0xd0a84d016807903280ec070024, 0xd2004d016809804381e4076024, 0x4d80ec03e01c00dc064026, 0x33d20ae038819c076026, 0x3380dc05e027, 0x19c08e027, 0x1a40ce027, 0x14e027, 0x4620e8068031c15a0a9050021c05a028, 0x1b0b0540190076028, 0x54019c076028, 0x648224076028, 0x10007883941a00b805482200e0028, 0xdb302a010c028, 0xd4d02a010e028, 0x5c02a410e028, 0x6a01700a90530290110028, 0x66ec150028, 0x4b2028, 0x26c07903380ec06e029, 0x5c015207903881b00c2029, 0x5c82a4112029, 0x5c82c4152029, 0x7482e4152029, 0x960152029, 0x7602b, 0x4ba02c, 0x1c406202d, 0xd8583c41da0ad030815407602d, 0x19bb078021c07602d, 0xb803c00e2068033813c09a02d, 0x3881b409a02d, 0xd646a6c2980cc03281840aa02d, 0x3591a14047821c09c02e, 0xd0a679c15c02e, 0x3881bc0ce02f, 0x68502e012e07802b81000710338140076030, 0x1a1409702a414e087038819c076030, 0xa800e2031, 0x76033, 0x1a1305b02d006c034, 0xd20684c168034, 0xd20684c16c036, 0x685416c036, 0x350136074029010e07603380ec070037, 0x3c8104072037, 0x3c81dc0ce037, 0x2800c00400104076038, 0xd0a89202680b403c8194076038, 0x33760f806001c4076038, 0x690337413405a0260076038, 0x5e010007903b01a00b0038, 0x1a4107381e4082039, 0x172039, 0x7a03b, 0x7e03b, 0xd8587802000de06c03400c003b, 0xd8581980c803b, 0x68541820b905481e40ca03b, 0x33760f806082e40ca03b, 0x36160c105c82180cc03b, 0xcf4821c0ce03b, 0xd603b, 0x3727b0b07482a40e003b, 0x3440e203b, 0xe603b, 0xdc983e00f003b, 0xfa03b, 0xfe03b, 0x5001720a904c821810003b, 0x66e810c03b, 0xd85e7a010c03b, 0xcf4030414203b, 0x38414203b, 0x690337413406082e415203b, 0x1b9308083c418203b, 0xdb283841a203b, 0xdb283c01a203b, 0x1b9308083c41c203b, 0x6e4c1d603b, 0x1b93d2084041e203b, 0xdc983f81f803b, 0x331e03b, 0x33cc03b, 0x367203b, 0x36ce03b, 0x6f5b72603b, 0x1a14cf384b81520a7043819c09e03e, 0x6b2018e0c00438138090040, 0x1a9c0640300090040, 0x26412e09200c0040, 0x1b0bcdd830010c040, 0x7002000c105a8274132040, 0x6904180040, 0x6a68180040, 0x36160f004081e40e0041, 0x1b9307c02040e2041, 0x1b0b07c0380102041, 0x960182041, 0x1dc0ce047, 0x6904190048, 0x1840a2049, 0x1c40a2049, 0x3c81840b2049, 0x6f5c1e0079038819c0c2049, 0x36cdb0b03c81a80d2049, 0x192049, 0x1ac8078834409c04c, 0xd646a6c2000ec07283841b00d505682800c004c, 0x3c210007883901c20cf066832015a0a905002200e004c, 0xa804c8258124023c10e04c, 0x3591a9b0d483941a00ad054828010e04c, 0x3b01b80d006683101600a0047023011004c, 0x7301ca0cd065032415a04c, 0xd646a6c19804c, 0x1c40a204d, 0x9602e00f003881b80d004d, 0xa8419a04d, 0x35e9a9b070837c0ac04e, 0x1a907703a01ca0cf064822010e04e, 0xe707283900ee074039419e0c9063023811004e, 0xa804c8258124033015c04e, 0xd646a6c19c04e, 0x1af4d6387201d00d0064821c0ac054, 0x35e9ac707083640ac054, 0xd7a6b1c1a8054, 0xd7a6b1c1ac056, 0x35e9ac706b03500f2059, 0x1b2059, 0x1ba05d, 0x22d08003841b80d80680248114060, 0xf004001c20de06c0340140060, 0x4900e506002a414a060, 0xd9c6c2c1c0060, 0xdb36c2c1c0060, 0x1b9307c02040e2061, 0x9601c2061, 0xd9c6c2c1c8064, 0xce065, 0x1d40da065, 0x1b0b07301f80f8065, 0x1ca065, 0x1b66d9b83940d4066, 0x36cdb3707503980d4066, 0x1ce067, 0x36cdb0b03c81c40d4069, 0x1de06f, 0x6d941e40f003f01f00e4070, 0x2000f1074038419a0ad0500238110070, 0x46010007903c41d00e607082b4144070, 0xf804001e20e506802b4152070, 0xd484001e20e706802b4152070, 0xf804001e20ec074038415a070, 0x12c07c02000f10738334160070, 0xf803fc1e20ec0740340160070, 0xd8589904b02480f804001e40f10740340160070, 0x542070, 0xa801e2071, 0xd85828c0fc07c, 0x6bd40fc07c, 0x202081, 0x45a0d806802e01600a20500264110086, 0x1f106803341820b00470230110087, 0x2a4112087, 0x116087, 0x27c11e087, 0x11083b01780b0056829011e087, 0x29c11e087, 0x2bc11e087, 0x126087, 0x7201e20e70708324132087, 0x5782a414e087, 0x5b82a414e087, 0x7382a414e087, 0x1a9074039c1c80d50680324152087, 0x67832418e087, 0x6b832418e087, 0x118834015a0a9050027411c088, 0x9603500e80548298148088, 0x7201ca0d8068032418c088, 0x2a4132089, 0x33415a08d, 0x492098, 0x5c82d4152099, 0x5c82dc152099, 0x6082e4152099, 0x708364192099, 0x6082f415a09d, 0x70837c1ae09f, 0x11083f41d80e807283541920a4, 0x1a407202d01500a5, 0x5a82b41520a5, 0x7282b41520a5, 0x5c82d41520a5, 0x5b82bc1520a7, 0x9601620a9, 0x5c82dc16a0a9, 0x6082e416a0a9, 0x6082e416e0a9, 0x3900e5066832418c0a9, 0x36cdb0b07503a41920a9, 0x36cdb0b07883a81d20a9, 0x4ba0ac, 0x3c41620ad, 0x76839419a0ad, 0x7883b41ca0ad, 0x4ca0b4, 0x72835419a0c5, 0x3c41a20c9, 0x7083641ae0c9, 0x72819c0cb, 0x7083741aa0cd, 0x5420f0, 0x6d9b6160f3, 0x37ae119, 0x37ae12d, 0x37ae12f, 0x37ae135, 0x37ae137, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae171, 0x37ae179, 0x4421a5, 0x4381a9, 0x4401a9, 0x4441a9, 0x4581a9, 0x4621a9, 0x4621c1, 0x45a1c9, 0x4421cb, 0x4421cd, 0x43a1cf, 0x45a1e1, 0x4401f1, 0x4461f1, 0x4581f1, 0x4601f1, 0x9704b0248, 0xa844b8248, 0xa804b8258, 0x542259, 0x34259e7, 0x34299e9, 0x3481a15, 0x3535a41, 0x358da9b, 0x3591a9d, 0x35e9ac9, 0x366db0b, 0x36c9b0b, 0x3725b0b, 0xd8583841b209904301c40d003b, 0x4d80f205701f00dc064019, 0x3727b0bd2081a4076029, 0x6082e0152086, 0xdb36c2c39210007903c41a00c905802b4144070, 0x6e4c2800f80600104076020, 0x6a701d20e5054826009003b, 0x6c2c2000f107403801a00c0054821c08203b, 0x6c2c1f203b, 0xd85ea6f4839ba078830015a087032812407602d, 0x3617a9bcf4e6e84b0087033019409203b, 0x36160f106a82a0076028, 0x3617a9bcf4e6e84b00f10648304110087032815407602c]
def ts : List Step := [⟨0x3617a9bcf4e6e84b00f1064830415008804381940aa03b,48,0x22203e4057810e008403e009c813301ea050809f80ec021001bc03980d801fa00e80aa800a002c057405a80a7029a03c80788128015004c002180450088038006f8097012c028c0a48148023c006809500a902a0048c00e8000⟩, ⟨0x1b0b07882a0076028,45,0xfd02aa02d0059804a0104021c058004802bc03400ae0123023c028c0790128025c02540ac80df0034000009500a902a0052c02f00b702b6018403000a800ba0170032006502920520020804501e2025c04b0044⟩, ⟨0xd8582a0076028,13,0x6d028a005c093815f0000018002e80a8025402a40a80065⟩, ⟨0x36160c00388104076038,6,0x598082025c02a40a80159⟩, ⟨0x6b235362580e7072839017007803a01ca0c9060022010e071034019c09a040,14,0x6580ab00e8033403b00e500e2031c0368145024e052405800bd⟩, ⟨0x6b235362580e707303941c80b803c01d00e5064830015208703881a00ce040,10,0x81012502340310062816201ec04740a28127⟩, ⟨0x6c2c1e00c9060021c076028,50,0xb1813a027a04f009d8137026804d4082811b029a03c8051013101ec0390048809502b2044c06e0016014e047403c0149016004ac00b806d028a019409500a902a0000003c8127016205840730097025002a004a0096029e02200310160⟩, ⟨0x36160f0060021c076028,62,0x3b80fb01e6030c05f81260244042008f809c0042034006280d90172008800c00bb015805900a580b1029202c00b0814c029a03c8095812f0262045807b008800c40580050007901c8024404a8159023a005c06e001600da05140938065025402a40a8000001cc025c09400a8012802580a780a7⟩, ⟨0x1b0bd4d83c01ca0ad05002600ce04901d80e0032005,24,0x4003cc01080d9007e003005c80bb01e404bc05480e401cc025c0940094012c053c048809502b20540054014b⟩, ⟨0x1b0b078021c076028,57,0xca019a039403880c7018404140ab80b702cc01e000680350294043004d809d02ca044c04800dc00e0005c00b011d00da039003c814501cc028009380910128029c0a6014d01e4025c04b014f025002a0095012b025804c4054809502b20540032800001ec02200310160⟩, ⟨0x36160c104381c4076028,88,0x248035406880d401b20548017002700f602dc00a0005002000380390051019003180a580c2026e0528082809d008601e004d804f001a000c0480113006a023006e001600dc039004980f0008801140488089011401e803600a700a0051c053014d01e403c404b8096025204a8095812c025a04bc09800a9012a056407b80fc01ec022008e00a20150046004f016702a0046408e800400da050c084810c00c405800328000⟩, ⟨0x6c2c1920c1043819c076028,48,0x19802a807f011a020a016c09c014201dc0554091808a014c03c404b8096025004ac054811601ec047005100a8013c059c0a80121023001b407781680136024000680360000044c06e00dd014e04740a18109021801880328160⟩, ⟨0x36160c1043819c076028,47,0x39c06080c501b2003800580bc016e05a40a5009d0136013c01b0090012201400a680f201e2025c04b012c025e02a404a8159000003d8044011c014402a004f016702a0048408c011d02860424086006202c001940778168⟩, ⟨0xd85ea6c4c825812404001e20e8050022010e0700328124076019,22,0x7380c1018a036400700bc00460244054014d01e4025c04b012f015202540ac8150000004740a180ef⟩, ⟨0x1b0b060821c076028,58,0xaa80ce024602dc0b5800f0296054804d803a029401ec0a4004300a80148046808e002602300b50168023a050c08481210232043004f011800880114045007a01e4051c05300f1012e0258094012c025a02a404a8159022c019400000f60110018808e0167014405400b000a8⟩, ⟨0xd8584001920870380198076028,48,0x1fa01280ac00b00090013c03e014800a4014c08a010502aa03a80280147014c03c404b8096025004b0054809502b2045807b008800c404700b6011d028a019400a808c01de000008000e2014405400a700a8012205800918167⟩, ⟨0x6c2f4800b403280ec070024,9,0x7c00a4051c053012c015202540ac8150⟩, ⟨0x6c2c1920870380198076028,50,0x8080d0020a0064089010a02dc052c02180b1009c036004100a1014603cc0b6812300880114053805001e4025c04b0129025c02a407b008800c404700b3816c023a051403280e1002a02300778000020003880510150029c02a00488160⟩, ⟨0x1b0b08083c41900c003280ec070005,20,0x4602b006c0082014203cc04880a7015005300a680f2012e0258097012f015202540ac8150⟩, ⟨0x6c2c1900c00328184076005,17,0x49008e02b00118091015005300a680f2012e0258097012f015202540ac8150⟩, ⟨0x36160870380198076028,46,0xad004f016e05280a4016e00a6045008280ea013e03640b8817002de040000a80e201180244028014e029e03c404b8096025802a404a8159000003d804400620238059c051015002c002a00b6006d023a05140778065⟩, ⟨0x1b0bd2087802000e1066030013e0670300124076005,24,0x21e022c0688021003e012c062814b009005280a680f2012e025809780a9013e053c05e009502b205400540091⟩, ⟨0x1b0b0d403a014808703380ec070037,7,0x1fc040812d015202540ac8150⟩, ⟨0x6c2c1c20c804381c0076028,53,0x173016e01f40ba004201ce041007f80fa020a04f809c014101d003ac05080db0138027c0220045028e02980a78128000003d80440062023802880a800a802d8038c027809001e2025c04b00500240059c08980dc01ba05c8053811d028a03bc0328160⟩, ⟨0x1a4106001e40c203b,3,0x1240580048⟩, ⟨0x6c2f3d00e006403001720a903380ec042005,41,0x26006400c400900ba017801f403e00ac0216042801d8049009800f40168091011201e805400a5028e02980a6014d01e403c404b8096025804b40978088005802a40bb00d8014e02540ac8150⟩, ⟨0x36160c804381c0076028,53,0x10b00fa00a002a8006016c0160014802a017002e805e00ac008c05dc0bb002c01b005d40488089011401e805380a8028e02980a6014d01e404a4096812e025e02a404a815902a00000044006202c005b0021804f012005c80788097012c01400228044⟩, ⟨0x690337413405c82dc15203b,4,0x10a045c0858088⟩, ⟨0x3617a4004381c0076028,68,0x162052c04100d20220021808180a401e6009007680e900ea050002b8059026c04d4019805502e800c8040807d02f20524045007a01e4051c053012c025a04b809900a9012a056408b000200000220031011c01440540054016c009e02400788097012c0140090011301b803740b900a7023a0514077806502c0048c0bc0167⟩, ⟨0x1b0b04381c0076028,42,0x2d8106028404340ac015501d2012802680a3016001200bd012302f0013c06e009001ba05c808e806d028a03bc053805001e2025c04b0128012a056408b006501ec04700b380a202a00580054016c⟩, ⟨0x6c2c1920ad043819c076028,65,0x1200a201f003680c20214050c01c8038007605480688103004805d0089808900d805300a680f2012e025809500650004000008e0167014402a0049814b0162052006e00dd014e00cc019007500ae01540408095011404b403d007d02f202100ac812c015205400a38149016005840bd808800c405800b600a6⟩, ⟨0x36160c9043819c076028,47,0x3440128152021200ec00d817c01e4025c04b012a0004000008e0167014402a0049814b0162016807d807500ae01540408095011404b403d007d02f202100ac812c015205400a38149016005840bd808800c405800b600a6⟩, ⟨0x1b0b043819c076028,50,0x3803f01a60314015001e017200ac056017d00b001540408030005a022803d00a5029805340790097012c04b409780000238059c05100e40122025405400b100fa05e40420159025802a40a800b002c205ec044006202c005b00a380a6⟩, ⟨0xd85821c076028,25,0x1100f805b80850109028801b400b008c02fc02c00b080f002f605b00b3808800c400000a380a6025402a40a80160⟩, ⟨0x1b0b0608198076028,4,0x11e05500b0017f⟩, ⟨0xd858198076028,45,0x10a0068020c04f8092016403cc01d80d9005e01340b080820078021c0bb0048015c0600071008c006002440a7014f01e2025c04b012801500288096012e015202540ac8150022c058003280990292052004d017f⟩, ⟨0x1b0b05c8104076028,51,0x168082805502700204074009200fc02c8079808402160260044008a00f403c404b8096025004b404c80e301b202a0083802f0060035c0bb0149029002680bf809501b803740c080a702c004740a1803b007805580ac80b5025c02a40a80065⟩, ⟨0x1b0b0380104076028,33,0xa300be039804b0097012804a006e00dd0302029c083802f02ac04b8054803002c0027c06c8176016a01940a48148013405fc04a815902a002a00a78182⟩, ⟨0xd858104076028,48,0xac045402d0063026e01f807a008002a2021007201830304027c06b810701b200ec017804d02ec00f00ab00b500600244054014f01e2025c04b012e015202540ac8150022c058003280990292052004d017f01b803740c080a7⟩, ⟨0x6c2c076028,19,0x3401b8001023204300aa00ae0308052004c809a02fe05800a6014d01e4025c04b0159⟩, ⟨0x36160b9054821808003b,14,0x3f00660232023c0a400ae0132026809680a9012a05640a80185⟩, ⟨0x68541820b9054821c0f203b,5,0x35001a0234000010c⟩, ⟨0x6c2c4c824805481c40d006502000ec032005,16,0x1bc00f8020006701b402b40368016025404c409900a9012a05640a80185⟩, ⟨0xd85eb1c2000e806482c015a08703801580a803b,12,0x2aa033809180f201e2039804b81280150025004b014f⟩, ⟨0x36160c105c82a408003b,70,0x6b00c0019e031406480cd017c03640070009004602dc0c480a301cc0620007808c01c20548033014b00f6054c0a50008013a00e004d804f003805200c381210212046008c810c01220250045007a00a0051c053014d01e405380a780f1012e025809400a8025404b0096812f015202540ac8150028c01ac034806a00d006140000186⟩]
def os : List (Nat × Nat) := [(350,0x3617a9bcf4e6e84b00f1064830415008804381940aa03b), (351,0x1b0b07882a0076028), (352,0xd8582a0076028), (353,0x36160c00388104076038), (354,0x6b235362580e7072839017007803a01ca0c9060022010e071034019c09a040), (355,0x6b235362580e707303941c80b803c01d00e5064830015208703881a00ce040), (356,0x6c2c1e00c9060021c076028), (357,0x36160f0060021c076028), (358,0x1b0bd4d83c01ca0ad05002600ce04901d80e0032005), (359,0x1b0b078021c076028), (360,0x36160c104381c4076028), (361,0x6c2c1920c1043819c076028), (362,0x36160c1043819c076028), (363,0xd85ea6c4c825812404001e20e8050022010e0700328124076019), (364,0x1b0b060821c076028), (365,0xd8584001920870380198076028), (366,0x6c2f4800b403280ec070024), (367,0x6c2c1920870380198076028), (368,0x1b0b08083c41900c003280ec070005), (369,0x6c2c1900c00328184076005), (370,0x36160870380198076028), (371,0x1b0bd2087802000e1066030013e0670300124076005), (372,0x1b0b0d403a014808703380ec070037), (373,0x6c2c1c20c804381c0076028), (374,0x1a4106001e40c203b), (375,0x6c2f3d00e006403001720a903380ec042005), (376,0x36160c804381c0076028), (377,0x690337413405c82dc15203b), (378,0x3617a4004381c0076028), (379,0x1b0b04381c0076028), (380,0x6c2c1920ad043819c076028), (381,0x36160c9043819c076028), (382,0x1b0b043819c076028), (383,0xd85821c076028), (384,0x1b0b0608198076028), (385,0xd858198076028), (386,0x1b0b05c8104076028), (387,0x1b0b0380104076028), (388,0xd858104076028), (389,0x6c2c076028), (390,0x36160b9054821808003b), (391,0x68541820b9054821c0f203b), (392,0x6c2c4c824805481c40d006502000ec032005), (393,0xd85eb1c2000e806482c015a08703801580a803b), (394,0x36160c105c82a408003b)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 350 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2e915fcab6557292945c93c49c24c926092c481239912c7d03cd1e48cd85e42cd15a0a204fc22010e075030c1700a5851428413f09d04d8260124091848023211008504241a40d0067833819a0cb05902b41580ab055029014209c047823411607102b00a4050025 else (if page<2 then 0x5842c15608ac6532a9854aea3f51ea8b142c9dd4d5268532e9854c225b52c492048aa44d222909474a1e508083a40d204d02480f4039fdcfec7f53f61f94fc27e03eb9edcf6877a3bb1dcced074f3a51cf0e3a7173891c28e0a6c73629ab8cf463c308983cc105ea else 0x70537fdbd0dd86e5b6f1b5adac6d1362da7ad2a68bb4299d0ce7657b289924c7b63c319189cc4d626312d894c4862130fd87ac3c61db0d585ec2c615b099848c2060fb079838c1960c3051824c0f605b02580ac015fc2f8d7c4b725acad19650b27592ac8d634b0f)) else (if page<4 then 0x9a34d166613109854c266113069774baa5a128294049ba4cd224900c6fa3791b88d9c66e3351978c0c5ae2d312688fc4021ff0fc87cc3ca1d30e6858c2120d50698284122024fc57dd3ee1f18f767b83d7ddb2ed475e3aa9d38e9673fb9c9cc4e52711387dc3ae13 else (if page<5 then 0xcfee7a33799b7cd8e6bb33b966cb2e58f2c5961cabe4fb2558dfc6962ff14d89fc49622f0d784fc21de76f1f780bbe5d32d63681b3f59c2cdf661b2cd936c7d637b1ad8d2c295edaf5d7aabcf5e1abb553aa57511a87d43a9e94159e44ede73d3819afcd7a6a7349 else 0x3a8dd44ea1f503a6fcb4e3171778a7ae8d73eb33595a42d20e903477a39d1c68db46ba33d19688b441a1bd0d68074019fe))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6728 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6728 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6728 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6728 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6728 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 17, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6728 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 337) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6728 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6728) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg337 : ∀ k : Fin 2, 6832 ≤ seedRef (337+k.val) ∧ seedRef (337+k.val) < 6884 ∧ seedMask (337+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (337+k.val)-6832) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 337 ≤ i) (hi : i < 339) : 6832 ≤ seedRef (i) ∧ seedRef (i) < 6884 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-6832) := by
  have h := origin3Pg337 ⟨i-337,by omega⟩
  rw [show 337+(i-337)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6832 ≤ i) (hi : i < 6884) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh3) (i-6832) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 6832+(i-6832)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt3 (i-6832) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg339 : ∀ k : Fin 2, 6884 ≤ seedRef (339+k.val) ∧ seedRef (339+k.val) < 6945 ∧ seedMask (339+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (339+k.val)-6884) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 339 ≤ i) (hi : i < 341) : 6884 ≤ seedRef (i) ∧ seedRef (i) < 6945 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-6884) := by
  have h := origin4Pg339 ⟨i-339,by omega⟩
  rw [show 339+(i-339)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6884 ≤ i) (hi : i < 6945) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh4) (i-6884) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 6884+(i-6884)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt4 (i-6884) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg341 : ∀ k : Fin 3, 7231 ≤ seedRef (341+k.val) ∧ seedRef (341+k.val) < 7316 ∧ seedMask (341+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (341+k.val)-7231) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 341 ≤ i) (hi : i < 344) : 7231 ≤ seedRef (i) ∧ seedRef (i) < 7316 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (i)-7231) := by
  have h := origin10Pg341 ⟨i-341,by omega⟩
  rw [show 341+(i-341)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 7231 ≤ i) (hi : i < 7316) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10) (i-7231) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 7231+(i-7231)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt10 (i-7231) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg344 : ∀ k : Fin 1, 7316 ≤ seedRef (344+k.val) ∧ seedRef (344+k.val) < 7360 ∧ seedMask (344+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh11) (seedRef (344+k.val)-7316) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 344 ≤ i) (hi : i < 345) : 7316 ≤ seedRef (i) ∧ seedRef (i) < 7360 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh11) (seedRef (i)-7316) := by
  have h := origin11Pg344 ⟨i-344,by omega⟩
  rw [show 344+(i-344)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 7316 ≤ i) (hi : i < 7360) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh11) (i-7316) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  simpa only [show 7316+(i-7316)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt11 (i-7316) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg345 : ∀ k : Fin 5, 7455 ≤ seedRef (345+k.val) ∧ seedRef (345+k.val) < 7495 ∧ seedMask (345+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh14) (seedRef (345+k.val)-7455) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 345 ≤ i) (hi : i < 350) : 7455 ≤ seedRef (i) ∧ seedRef (i) < 7495 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh14) (seedRef (i)-7455) := by
  have h := origin14Pg345 ⟨i-345,by omega⟩
  rw [show 345+(i-345)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 7455 ≤ i) (hi : i < 7495) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh14) (i-7455) := by
  simpa only [show 7455+(i-7455)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt14 (i-7455) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7495, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State14) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs341 : i < 341
  · by_cases hs337 : i < 337
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs339 : i < 339
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs344 : i < 344
    · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin10Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs345 : i < 345
      · obtain ⟨lo,hi,eq⟩ := origin11Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin11Lift (seedRef i) lo hi, ← eq] at v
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
theorem osLen : os.length = 45 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh15) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 45, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<45) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<45) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State15]
  by_cases h : i<7495
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7495 < 45 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7495) hj
    change Sat f (wantedMask (i-7495))
    rw [q]
    exact outGood f good _ hj
