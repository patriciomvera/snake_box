import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x198e009002800c004, 0x10e004, 0xe005, 0x6f5c08802400a0030010005, 0x6f5c09e04d0178080010005, 0x4a01500790148098010005, 0xb401a005, 0x37ae04401680a4028005, 0x37ae06502680a4028005, 0x2a80d402a005, 0xdeb89701d00d806681c4030005, 0x6d9b671b0b09402a00f206a01680a4032005, 0x37afb0b15089700f206101d80a4032005, 0x342a0b401d80a4032005, 0xa401e40ca04f02480a4032005, 0x6f5c1300790328154032005, 0x248014809c04a005, 0x3280a404a005, 0x11404a005, 0x150019404a005, 0x49012806001a00c003801800a404c005, 0x9401a00ca03801800a404c005, 0x4a00f206701b80b4052005, 0x4b00ca04d01d80b4052005, 0x25806c01d80b4052005, 0x15c0ac01d80b8052005, 0xa802500a803400e0052005, 0x342812c05600ec052005, 0x19e905600ec052005, 0xd2085200e406102a8124052005, 0x25807103280ec05a005, 0x6c2c2580f003300ec05a005, 0x34282a009602b0076005, 0x2a812408a005, 0x35e9a9b06a033008a005, 0x5200d0065028012408c005, 0x5200f206502c0140092005, 0x2900790388154092005, 0x1b66d8585200f206a0328184092005, 0x116839c19e0a604b022010e006, 0x1b80a404e007, 0x3380a404e007, 0x67a73760ae01d80c0052007, 0x8c02600b0038010006402c008, 0x9401a00700300148098048008, 0x9402a00d00300148098048008, 0x4a015006801b80a4048008, 0x4a015006801c00a4048008, 0x9402a00d003801800a404c008, 0x33760a803400e004c008, 0x9402a00f206801a80b4052008, 0x9402a00f206803380dc052008, 0xcdd89202500a803c8194070008, 0x5200d00500248118088008, 0xa401e40ce05702a8124088008, 0x290110048014009, 0xdb36ce361612805401e40ce02d014806402400a, 0x7600b, 0x19e905701b807600e, 0x4200f, 0x980430104042012, 0x76013, 0x9a01d007803801a80c8048014, 0x9a02d007803801a80c8048014, 0x9940ea015, 0x12a015, 0x12e017, 0x35399ba0600260042018, 0x980438190076018, 0x36160980438190076018, 0x98043819c076018, 0x4c0218076018, 0xcf40260076018, 0x2000f107703a01a00b8058028814009904402180e0018, 0x3e20d005c02c01440a004c822010c018, 0xcc606601b00a004b025010e018, 0x54012807283601a00c905c02c01520a4050026410e018, 0x8b41c20d505c026410e018, 0xcc02e014009904b0250110018, 0xcc03541700a004c8258110018, 0xcc03601700a004c8258110018, 0x492018, 0x9402a00d006501a80c0052019, 0x3c80e4052019, 0x28009902080ec052019, 0x2800c002080ec052019, 0x96028004101f00f0052019, 0x2800790388104076019, 0x3c8164092019, 0x1440a104c810003c01c, 0xcdd663403c01c, 0x7601d, 0x7601f, 0x50010004101f00f0070020, 0x2800c003c8104076020, 0xcdd0260082021, 0xa2021, 0x142021, 0xcf466ec144022, 0x76023, 0x1a9b09602b411a06501d80c005a024, 0x6d942580f002680ec05a024, 0xe5064831c18a08703380a404e025, 0x5480a404e025, 0x3280b4052025, 0x14a025, 0x1b80bc052027, 0x3380bc052027, 0x1dc0de056027011c052027, 0x1bc0ce027, 0x14e027, 0x4b015807103280ec05a029, 0x960062029, 0x26c07903380ec06e029, 0xbc01e40e806802c015c06e029, 0x3c8104072029, 0x68542680b403c8194076029, 0x19bb056021c076029, 0x500180079030810407c029, 0xbc02000f207603a01a0082029, 0x3c81a40ca029, 0x3c81a40ce029, 0x5c82a414e029, 0x960152029, 0x56021807602c, 0x4001d80c105f02f01700ad052028011802c, 0x67a415802c, 0x4ba02c, 0x21d0da02e016a0ad055821806802d, 0xcdd82b80ca02e, 0x4001e20e8073834017c0af05302380e002e, 0x35c0ee05f02bc11602e, 0x97015e02f, 0x82031, 0x76033, 0x1a1305b02d006c034, 0x6d01780b805a8290126034, 0x6854168034, 0x4ca034, 0x3c81d40ca035, 0xd20684c16c036, 0x685416c036, 0x2800c00400104076038, 0x9904b81400600104076038, 0xd0a89202680b403c8194076038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x1a4107381e4082039, 0x7a03b, 0x7e03b, 0x33741c008003041700b7056828008003b, 0x2800c103c818408203b, 0xd8581980c803b, 0x36160fe07883b40c803b, 0x6e4f42a0b905b82a40ca03b, 0xcf4821c0ce03b, 0xd603b, 0x3727b0b07482a40e003b, 0x1b650f804001e40ee07403400e003b, 0x3440e203b, 0xe603b, 0xdc983e00f003b, 0xfa03b, 0xfe03b, 0x198d0e0828810c03b, 0x66e810c03b, 0xd85e7a010c03b, 0x38414203b, 0x1b93080838418203b, 0xdb283841a203b, 0x6e4c1d603b, 0x1b93d2084041e203b, 0xdc983f81f803b, 0x331e03b, 0x33cc03b, 0x367203b, 0x36ce03b, 0x6f5b72603b, 0x7002000c105e02dc140040, 0x7001820be05e02e0140040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0x6904180040, 0x36160f004081e40e0041, 0x1b9307c02040e2041, 0x304142041, 0x924182041, 0x974182041, 0x1bc0ce047, 0x1ac80788344098048, 0x6904190048, 0xd4e6904190048, 0x1af4d6384001ce0e106c034019a0a6050027c11008703c81800b2049, 0xa804c825812402b809c04c, 0x8003b01c20dc06c034019c0cd05002300c004c, 0xa804c8258124023c10e04c, 0xd646a6c19804c, 0x9602e00f003881b80d004d, 0xd646a6c19c04e, 0x5c01e008003881a00ce04f, 0x96419e04f, 0x5c01e008003881b00d0050, 0x5c01e008003881b80d0050, 0xd7a6b1c1a8054, 0xd7a6b1c1ac056, 0x3c81dc0b2057, 0x1b2059, 0x8b03c00f207883a81d00e106c02800e0060, 0x25c12402e4132060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0xd9c6c2c1c0060, 0xdb36c2c1c0060, 0xd9c6c2c1c8064, 0x1d40da065, 0x1b0b07301f80f8065, 0x1ca065, 0x36cdb3707503980d4066, 0xcf486b817c0aa04701c40de067, 0x1dc0de067, 0x6d9b6162a012e01e40d4069, 0x1da06d, 0x3e00f1074034010206f, 0x6d941e40f003f01f00e4070, 0x2000f1074038419a0ad0500238110070, 0x4001e20ec07403401700a90530290110070, 0x46010007903c41d00e607082b4144070, 0xf804001e20e506802b4152070, 0xd484001e20e706802b4152070, 0xf804001fe0f10738340152070, 0xf804001e20ec073838415a070, 0xd8589904b02480f804001e40f10740340160070, 0x23007903c41dc0ea0740384160070, 0x7c02000f107603a01a0070, 0x542070, 0xa801e2071, 0xd85828c0fc07c, 0x372610107883040fc07c, 0x1b0b07303900fc07c, 0x6bd40fc07c, 0x202081, 0x45a0d806802e01600a20500264110086, 0x22d0510248114086, 0x1f106803341820b00470230110087, 0x1a907083401980b00560270110087, 0x264112087, 0x2a4112087, 0x324112087, 0x970112087, 0xf883401600ad04f026411c087, 0x8b41ce0d7054827c11c087, 0x27c11e087, 0x2bc11e087, 0x4f826412e087, 0x5b826412e087, 0x1c1070833416a0b00568280132087, 0x1108278138087, 0x5b82a414e087, 0x7382a414e087, 0x12c08a038010006082f8170087, 0x8881d00e706a8340192087, 0x8a41a00b00500238118088, 0x118834015a0a9050027411c088, 0xd403a01700b00548298148088, 0x7201ca0d8068032418c088, 0x2a4132089, 0x970192089, 0x11e08b, 0x2b413a08d, 0x33413a08d, 0x33415a08d, 0xa803e20ee07382bc15808e, 0x36c0e705f02e016e093, 0x5a8274132095, 0x492098, 0x5c82d4152099, 0x5c82dc152099, 0x708364192099, 0x7083641aa099, 0x7083641ae099, 0x6082f416a09d, 0x37c17e09f, 0x7002000c105f02f01700a0, 0xd6039419a0bc05802b41540a4, 0x5a82b41520a5, 0x7282d41520a5, 0x7282d415a0a5, 0x4b20a8, 0x3c41620a9, 0x36cdb0b07503a41920a9, 0x4ba0ac, 0x6082f416a0ad, 0x4921c0080030416a0ad, 0x7883b41ca0ad, 0x7e83c41da0ad, 0x1620af, 0x6082fc16e0af, 0x7883bc1ce0af, 0x1820b1, 0x4ca0b4, 0x7f830417e0b7, 0x9703900e806c03401920c4, 0x34419a0c9, 0x12e03a41ca0c9, 0x7883a41ce0c9, 0x7083741aa0cd, 0x7883b41ca0cd, 0xa803e010007e83c41d00cd, 0x7883bc1ce0cf, 0x1ce0e5, 0x5420f0, 0x6d9b6160f3, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae12f, 0x37ae135, 0x37ae137, 0x37ae141, 0x37ae149, 0x37ae171, 0x37ae179, 0x444199, 0x45a199, 0x462199, 0x4441a9, 0x4621a9, 0x4421ad, 0x4521af, 0x4421b5, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4461c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4521c9, 0x4601c9, 0x4401e1, 0x4461e1, 0x45a1e1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x9704b0248, 0xa844b8248, 0xa804b8258, 0x542259, 0x34259e7, 0x34299e9, 0x3481a15, 0x3535a41, 0x358da9b, 0x3591a9d, 0x35e9ac9, 0x366db0b, 0x36c9b0b, 0x3725b0b, 0x6e4f6cdb0b0b803c01c808003881a80d004d, 0x3727b0bd2081a4076029, 0x15087242000f207883a81ca0d0064830415a087, 0x3e01cc0c105f02f01700b7053028013e08e044021c080006, 0x198c11086d01d80bc05c02d41600ad052028810c034, 0x33d39bb0d702f81540a804700ec04e007, 0x36179bbcc607042000c105c02dc15009903280ec05a027, 0x685025c08f043819c076029, 0x6c2c1f203b, 0xd85ea6f4839ba078830015a087032812407602d, 0x36160c00388104076038, 0x6c2c076028, 0x3617a40080034015207003280ec030005, 0x520250079038819c0920300148064010005, 0xd8582a408003b, 0xd8582a4076004, 0x1b0b06082a410c03b, 0x1b0b06082e415203b, 0x4001e20e807283401700ad0548298110070, 0x36cdb0b08003c41ce0e106803241600ad051026410e070, 0x1b66d858a802000f107503941a00b805682a414c088, 0x1b0bd0a030415203b, 0x4001e20e8073834016a0ad0548298132070, 0xd85e8542000e807082e016a0ae0560298140099044021c0e006501d809c030005]
def ts : List Step := [⟨0x6c2c1820a904c81c00ca03b,46,0x87809e025203f00c0017f00a802e405480a801a8025c09f00f602f400540bc008501b802ec04e015e00f604e4048017e00e605d00508171017405dc09e00b10204035c0bc80df014604dc05800a00144059c04e8168⟩, ⟨0x6c2c3e20c105481c00ca03b,60,0x84009c01580c600b0003805f01040196003c02f804800ea007008e0107028c055c0ad015902ca03bc09c013f006e018c01c803d000405e009500a901a8025c09f00b002ce03d80bd016302c40584048017e00e605d00508171017405dc09e00b10204035c05180a202f202740b40181⟩, ⟨0x36160c105481c00ca03b,49,0x400be031000c80750266049806300ac026804a4072809e01d206080c0809d01be02800b280ef026e00dc0318039007a057803d817402f002a40b380a801a8025c0508171027c02c40bb80b002d005e40b1016102fc035c05180a2⟩, ⟨0x1b0b06082a40ca03b,74,0x80010d02a6030806880c8026201b006580c00046009405f012100140338066809100ee035806e80c901940310030016900ba015c07580b80306040800a80d701b0025004a816501de028c05100aa027204fc0a00141010a01cc0bc00b901b802ec04e015e00f605d005481670150035004b80a102e204f80588177016005a007b017902c605880b0817e⟩, ⟨0x1b0b06082a40e203b,63,0x2fc0260035019c004803480920058036c03680bc01940180022805d00ae03ac05c0094012a05900b280ef0146028809c813f0280050401b8063007200f4042807302f004a805c80dc017602700af007b02e802a406a0097014205c409f00b102d005dc058016702f205e80b0817e01aa02bc04c0184⟩, ⟨0x1e40f107503a01c20d805c028013209604401c00c0018,5,0xcf02a8050c0a10050⟩, ⟨0x3617a4107402e016e0a0044021c0e006403000ec030005,34,0x1b0021019802f80658117022a04580c300fe008a03bc055013f016202840b88168006e05d00318039007a03500b181620130037c0518137016002800510167⟩, ⟨0xd85830415203b,53,0x118023403d0096014d026402640a280e1020e0474006818702fa027406f818502020234038809801aa06100b0817e02f403d80bc80a80152035004b80b90254028805180a0015e059c09b80b0015404f409f00b1014205c40b4015e00f605d00bb8178⟩, ⟨0x6c2c1700b7054821c0c803b,33,0x1b02c205ec0c380d5015e04e80bc005500c2017807800b7011c02740b980730152035003b018802ee04f80588174014205c40b400950160059c07b0101⟩, ⟨0x6c2f4280b805b82a410e03b,48,0x19c00900c300be01fc05f0024002002c003b009b80aa027404fc0af007b00c0018402f009d024002dc07b00d7014602880ba81890152035003b00950160059c02a817301e002380c4013e016201cc0bb80a102e205a00ba0178⟩, ⟨0x8003c41d00e706802e016a0ad0548298110070,4,0x20e04700720120⟩, ⟨0x36160b805b82a410e03b,58,0x8b00cb030c002401f008b01fc0228024008f003804880c580900314058c0b101750026035c0c481010128021807780a3014404dc055013c02bc01ec0bc006100bc014402a80f0016e023804e817300e602a406a0076031005dc09f00b102e802840b88168012a02c00b380f6⟩, ⟨0x6c2f42a0b8054821c0ca03b,46,0x4f010f025203f000c806a0316023404801370278057803d805100aa03c005b808e013a05cc05480d400ec062009f00950160059c07b018c002a05e0042807800e605dc050817102e804e405881680204035c05180a2⟩, ⟨0x36160b8054821c0ca03b,47,0x1fc0b9008f017c04ac0be018b009001880100160031a0588081017501ae018c07600a3014404e80af007b02f00154078009d0152035003b00950160059c09000b7011c04f80588173031001cc050817102d005d00bb80f6⟩, ⟨0x1b0b05c02a410e03b,42,0xbe806e00400050046807900e2026006a818e031802bc0550139027404f40af007b010a05e0028805501e002dc047017300e602a406a0076031005dc09f00b102e802840b88168012a02c00b380f6⟩, ⟨0x1b0b054821c0c803b,77,0x116009603f40658041028803e40b18009007e0388071805a00ce05880b800870244018800a008c011a045008980d0013601e40388135008a026006a805b00b8025004300af00c603bc0af80ae01d8028c0510137027204ec09e013d010a05e0030805e00a20154078009d0152035003b00950160059c09000b7011c04f80588173031001cc050817102d005d00bb818f⟩, ⟨0x1b0bd0a02a410e03b,44,0x2e401fc05f00d002f80120031002002c0018c076013a02bc01ec0288120016e063c06b80a3014405880ba81900152035003b00950160059c02a817301e002380c4013e016201cc0bb80a102e205a00ba0178⟩, ⟨0xd8582a410e03b,80,0x19c01c802000d20198023c08c80fa00fe04000aa8008002e04180ac8156018803a004f00e0010404a407e008100ea01a8021808d02260268048019102c605880ba801500f0035c0c8007a031e03d80b2016501de028c0510137015404e409d013c028202140bc006100bc014402a80f0013a02a406a0076012a02c00b38120016e023809f00b102e6062003980a102e205a00ba0177⟩, ⟨0xd8582e415203b,29,0x98002c023403a007f0228044c0680139027805e003b009500a201540ba003c00bc06200508171027c02c40b40177007a05800530192⟩, ⟨0x6c2c15203b,54,0x1d012901dc0378024817d0094064c037001402d40584084801c02c000f00530192024002a404e80b701e003500288061007605cc047007600aa01780c4017800e602140bb815e00f600f404a80b002ce03b005180a2015404e409f00b1014205c40b40174⟩, ⟨0x6c2c38210007603041700b705a82b413208601d80d005a027,15,0x47806a816d02de029005280af01d8028c05101940254048c0a4814c⟩, ⟨0x3617a9b0e083841820b805b82d415a09901d80d005a005,36,0x82001c027002201fe03f807a804d032a03bc05180a2000a00dc0318039007a002c05800a102e202bc04e01940272037400c013a016205d009500a7015005a00a1814f⟩, ⟨0x1b0bd4d83841820b805b82d415a04001d80d005a005,30,0x73001f003c035c0230044008e06580ac014e016802a005380a20146002c05800a102e202bc04e01940272037400c013a016205a00ba0123⟩, ⟨0x6c2f48224804c0184076005,57,0xf301ee039c0558130017e02f406200c301d4007c0130064002e007806b80460088011c0b2016501de028c0510137027404fc03801620244002c05800af01380228019007f02b6047c09500b600e600bc008000502d404e4058803700c600e401e8194014205c40b40174⟩, ⟨0x6c2f4821c105c02d415a09904b021c0c203b0120060018005,48,0x20a043809700fb004402fc0800003003a044402080cb009c013c0a1814f029c0530050016402ca03bc09f816302c404a805b005900b603b005180a200e600bc0b50139016200dc0318039007a0650050817102d005d002e00f5⟩, ⟨0x6c2c4901c006082f01700b705001a0076005,39,0x31c0608065003e037c09b012801da03c005980b20144028c0500167026e02c009d014000e600bc0080005011400c803f815b023e065009c80b1006e018c01c803d014205c40b40174⟩, ⟨0x6c2f4821c105c02dc16a0ad04c821c0c203b0120060018005,2,0xcc80fe⟩, ⟨0x3617a1512402e0076005,61,0x1e01aa037c08f00ed02da0654052019b029205300cd00590330034c0cb8123025402d806e8089011a01cc0058018000c00c8017002f024401fc008015b00b6017004e00a0015e059c07600a3014404dc058013a023e05880b50161000a02840b88194027202c40b4003702e8018c01c803d⟩, ⟨0x24908003601a00c105c02d41440a0044021807602c,6,0xa7812401e201f0089012a⟩, ⟨0x9703900e506c034019208703380a404e025,5,0x66025a0420085012f⟩, ⟨0x1b0bd0a82e0076005,70,0x940019020605400b5815102a406780ce81150214023405f806b006603500558176013e026006a800c026c03a8008807f016c00680178059001a002c02b0053022401440ce000500b6017004e0094012a02bc0b2016501de03b005180a2026e02c00550139027c04fc05880a102e200dc0318039007a01c008f819402d405840ba0168⟩, ⟨0xd85e7a415803b,22,0x4c003800de0144075015c02ba01f8091003d007202bc0580139027402c4050817102d005d008f8194⟩, ⟨0x1b0b03400ec05a019,18,0x340098005e00e002980af016004e405880a102e205a001b817400c600e401e8194⟩, ⟨0x6c2f42a0b804c819407602d,56,0x21603c80b70110010005280a40149029e052c0a7014c016604a0091808d00b202d8016802e012600d003400d700b6017007600a3014400a800000ad014a01c008f81a0014c00040cf80890064065009c80b1006e018c01c803d014205c402881a102d405840ba0168⟩, ⟨0x3617a1505c026407602d,73,0xda018a042c06f80c401e4049408d808802da02000a40149028e02900a7814b029c053005981280246016405b0073006202340148033023c026006a81a2011200c802d805c014002bc0b280ef02ce03b005180a2026e02c009c8140016202840b8803700c605880b5016102d0049c0150000007202b401e80a500e0047c0ca017403400298000819f⟩, ⟨0x1b0bd0a82e013203b,69,0xf2010602200a40149029e05380a60123016a04a402900740250036404c008d005200a00348030005e016405b00530156015c028813601d402100ae015d00fe068c02d805c013802c00b300ec014602880550139027804f805880a102e200dc031816a02c205a00150000007202b401e80a500e0047c0ca017403400298000819f⟩, ⟨0xd85e85417003b,14,0x3f81a102b6011c08901a40002067c0b5016102d005d008f8194⟩, ⟨0x3539a4115089702000f207503941c20d0056821c0ce04802000a404e025,8,0x33c04540b580bf016c04d8089015c⟩, ⟨0x66e82000f807603981820b805b82d415e0ad053029014008e043810007602c,12,0x21804000a6007d02d8048c04b01280004000407c007f⟩]
def os : List (Nat × Nat) := [(385,0x6c2c1820a904c81c00ca03b), (386,0x6c2c3e20c105481c00ca03b), (387,0x36160c105481c00ca03b), (388,0x1b0b06082a40ca03b), (389,0x1b0b06082a40e203b), (390,0x1e40f107503a01c20d805c028013209604401c00c0018), (391,0x3617a4107402e016e0a0044021c0e006403000ec030005), (392,0xd85830415203b), (393,0x6c2c1700b7054821c0c803b), (394,0x6c2f4280b805b82a410e03b), (395,0x8003c41d00e706802e016a0ad0548298110070), (396,0x36160b805b82a410e03b), (397,0x6c2f42a0b8054821c0ca03b), (398,0x36160b8054821c0ca03b), (399,0x1b0b05c02a410e03b), (400,0x1b0b054821c0c803b), (401,0x1b0bd0a02a410e03b), (402,0xd8582a410e03b), (403,0xd8582e415203b), (404,0x6c2c15203b), (405,0x6c2c38210007603041700b705a82b413208601d80d005a027), (406,0x3617a9b0e083841820b805b82d415a09901d80d005a005), (407,0x1b0bd4d83841820b805b82d415a04001d80d005a005), (408,0x6c2f48224804c0184076005), (409,0x6c2f4821c105c02d415a09904b021c0c203b0120060018005), (410,0x6c2c4901c006082f01700b705001a0076005), (411,0x6c2f4821c105c02dc16a0ad04c821c0c203b0120060018005), (412,0x3617a1512402e0076005), (413,0x24908003601a00c105c02d41440a0044021807602c), (414,0x9703900e506c034019208703380a404e025), (415,0x1b0bd0a82e0076005), (416,0xd85e7a415803b), (417,0x1b0b03400ec05a019), (418,0x6c2f42a0b804c819407602d), (419,0x3617a1505c026407602d), (420,0x1b0bd0a82e013203b), (421,0xd85e85417003b), (422,0x3539a4115089702000f207503941c20d0056821c0ce04802000a404e025), (423,0x66e82000f807603981820b805b82d415e0ad053029014008e043810007602c)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 385 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x1f40f9c79a3c91ce8e085e42d91588a084f027313389804bc25d12b09544a024d11386f03681b30c1052c28a14109b84d425612408504242000fa07c83d81dc0e8073038c1b00d706903401920c4059028414009e04d024011808103f81c409e04901880a404a002 else (if page<2 then 0x4b1257527e92d48aa43d1e28ed45d22c515c8a8448a1f10f28694279f94fc47c93e09f00f4e78a3c39e14ed876a3a79d28e3a7123851b14d5a67a31e1844c145d22df15e8af05772b89598a4a50228013d89d04d826912ec96e49c24c926092e49623d11cc870437 else 0x6d1b689b24d8a69f34f1a66d17685339d99eccd665332589cc4d626312d894c4862130fd876c346163099848c2160fb079838c1960c3059828c12607b021804c015f4af997c6be25acad1968ab255922c8d60ab045722b2958ea87532a98549ea394fb278d3c096f)) else (if page<5 then (if page<4 then 0x9924c6662f30a9834c0a5f92ed9764baa5d12e09684a4650528093749a64d126691248063d51c28df46c634919b8cd465e30d1818b5c5a22c112788cc4622010fc87cc3ca1cd06a834c12208d01c7f9bee9f24f8c7bb3c51e24f007743b65cfee6270eb81dbeedb9 else 0xc6962ff14d89fc49622f0fd86bc27e10f00f7afbd25e86f3b787bc35ddee696d1b58da86d2b68eb46da12d03675b39d9becb3633b16d7d6bdd5eaaebd5f6ae5550a9854baa5750fa8753d291145da1d505680f4059f14f527913b79cece066f93679ad4d2668d333) else (if page<6 then 0xee6f733b83dbbedcf6dbb6bdb4ed8f6a7b31d6eea57503a6fd0ce4172078f7c63e2beb9f4bba42d20e903477a39d1c68db46ba33d19688b441a1bd0d68074019ffcff67f73d19e6cf2e6bf35b99dcce666f335999ccc6617301976cb7659b2c7956caae54f27d92a else 0x1dcf))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 41, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6728 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 361) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6728 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6728) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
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
theorem origin1Pg361 : ∀ k : Fin 1, 6728 ≤ seedRef (361+k.val) ∧ seedRef (361+k.val) < 6781 ∧ seedMask (361+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (361+k.val)-6728) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 361 ≤ i) (hi : i < 362) : 6728 ≤ seedRef (i) ∧ seedRef (i) < 6781 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-6728) := by
  have h := origin1Pg361 ⟨i-361,by omega⟩
  rw [show 361+(i-361)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 6728 ≤ i) (hi : i < 6781) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh1) (i-6728) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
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
  simpa only [show 6728+(i-6728)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt1 (i-6728) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg362 : ∀ k : Fin 1, 6884 ≤ seedRef (362+k.val) ∧ seedRef (362+k.val) < 6945 ∧ seedMask (362+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (362+k.val)-6884) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 362 ≤ i) (hi : i < 363) : 6884 ≤ seedRef (i) ∧ seedRef (i) < 6945 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-6884) := by
  have h := origin4Pg362 ⟨i-362,by omega⟩
  rw [show 362+(i-362)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6884 ≤ i) (hi : i < 6945) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh4) (i-6884) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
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
theorem origin10Pg363 : ∀ k : Fin 5, 7231 ≤ seedRef (363+k.val) ∧ seedRef (363+k.val) < 7316 ∧ seedMask (363+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (363+k.val)-7231) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 363 ≤ i) (hi : i < 368) : 7231 ≤ seedRef (i) ∧ seedRef (i) < 7316 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (i)-7231) := by
  have h := origin10Pg363 ⟨i-363,by omega⟩
  rw [show 363+(i-363)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 7231 ≤ i) (hi : i < 7316) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10) (i-7231) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 7231+(i-7231)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt10 (i-7231) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg368 : ∀ k : Fin 1, 7408 ≤ seedRef (368+k.val) ∧ seedRef (368+k.val) < 7455 ∧ seedMask (368+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh13) (seedRef (368+k.val)-7408) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 368 ≤ i) (hi : i < 369) : 7408 ≤ seedRef (i) ∧ seedRef (i) < 7455 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh13) (seedRef (i)-7408) := by
  have h := origin13Pg368 ⟨i-368,by omega⟩
  rw [show 368+(i-368)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 7408 ≤ i) (hi : i < 7455) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh13) (i-7408) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  simpa only [show 7408+(i-7408)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt13 (i-7408) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg369 : ∀ k : Fin 2, 7455 ≤ seedRef (369+k.val) ∧ seedRef (369+k.val) < 7495 ∧ seedMask (369+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh14) (seedRef (369+k.val)-7455) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 369 ≤ i) (hi : i < 371) : 7455 ≤ seedRef (i) ∧ seedRef (i) < 7495 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh14) (seedRef (i)-7455) := by
  have h := origin14Pg369 ⟨i-369,by omega⟩
  rw [show 369+(i-369)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 7455 ≤ i) (hi : i < 7495) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh14) (i-7455) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
  simpa only [show 7455+(i-7455)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt14 (i-7455) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg371 : ∀ k : Fin 2, 7495 ≤ seedRef (371+k.val) ∧ seedRef (371+k.val) < 7540 ∧ seedMask (371+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh15) (seedRef (371+k.val)-7495) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 371 ≤ i) (hi : i < 373) : 7495 ≤ seedRef (i) ∧ seedRef (i) < 7540 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh15) (seedRef (i)-7495) := by
  have h := origin15Pg371 ⟨i-371,by omega⟩
  rw [show 371+(i-371)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 7495 ≤ i) (hi : i < 7540) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh15) (i-7495) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited16 i (by omega)]
  simpa only [show 7495+(i-7495)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt15 (i-7495) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Pg373 : ∀ k : Fin 1, 7540 ≤ seedRef (373+k.val) ∧ seedRef (373+k.val) < 7585 ∧ seedMask (373+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh16) (seedRef (373+k.val)-7540) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Eq (i : Nat) (hl : 373 ≤ i) (hi : i < 374) : 7540 ≤ seedRef (i) ∧ seedRef (i) < 7585 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh16) (seedRef (i)-7540) := by
  have h := origin16Pg373 ⟨i-373,by omega⟩
  rw [show 373+(i-373)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Lift (i : Nat) (hl : 7540 ≤ i) (hi : i < 7585) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh16) (i-7540) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited17 i (by omega)]
  simpa only [show 7540+(i-7540)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt16 (i-7540) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Pg374 : ∀ k : Fin 11, 7585 ≤ seedRef (374+k.val) ∧ seedRef (374+k.val) < 7632 ∧ seedMask (374+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh17) (seedRef (374+k.val)-7585) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh17]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Eq (i : Nat) (hl : 374 ≤ i) (hi : i < 385) : 7585 ≤ seedRef (i) ∧ seedRef (i) < 7632 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh17) (seedRef (i)-7585) := by
  have h := origin17Pg374 ⟨i-374,by omega⟩
  rw [show 374+(i-374)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Lift (i : Nat) (hl : 7585 ≤ i) (hi : i < 7632) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh17) (i-7585) := by
  simpa only [show 7585+(i-7585)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt17 (i-7585) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7632, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State17) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs368 : i < 368
  · by_cases hs362 : i < 362
    · by_cases hs361 : i < 361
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
    · by_cases hs363 : i < 363
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin10Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs371 : i < 371
    · by_cases hs369 : i < 369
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
    · by_cases hs373 : i < 373
      · obtain ⟨lo,hi,eq⟩ := origin15Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin15Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs374 : i < 374
        · obtain ⟨lo,hi,eq⟩ := origin16Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin16Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin17Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin17Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 39 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh18) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 39, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh18]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<39) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<39) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State18]
  by_cases h : i<7632
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7632 < 39 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7632) hj
    change Sat f (wantedMask (i-7632))
    rw [q]
    exact outGood f good _ hj
