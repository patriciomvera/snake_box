import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0x6f5c0ca0550120064018005, 0x37af9bacc602600880350120078018005, 0x5401a005, 0x2d807c03801b401a005, 0x37ae04401680a4028005, 0x37ae06502680a4028005, 0x1a806402a005, 0x2a806402a005, 0x2a80d402a005, 0x11402a005, 0xdeb83a01b00cd05481c4030005, 0xdeb89701d00d806681c4030005, 0x37af9ba03401940aa0490220090032005, 0xa401e40ca04f02480a4032005, 0x5200ca06102480a4032005, 0x37ae06502680d4032005, 0x5200f20680268124032005, 0x5200f20710328124032005, 0x6f5c1300790328154032005, 0x150019404a005, 0x4b00ca04d01d80b4052005, 0x49012807001e40d004001b80bc052005, 0x342812c05600ec052005, 0x19e905600ec052005, 0x5200ca0580278124052005, 0x25807103280ec05a005, 0x66302300980308154070005, 0x34282a009602b0076005, 0x32812408a005, 0x32815408a005, 0x35900cc064019408a005, 0x35e9a9b06a033008a005, 0x29006802c0134092005, 0x5200f206502c0140092005, 0x2900790388154092005, 0x2900710328160092005, 0x1b66d8585200f206a0328184092005, 0x10e831814c096047022010e006, 0x114831814c096047022010e006, 0x118831814c096047022010e006, 0x8c016007002000c8058028008, 0x8c02600b0038010006402c008, 0x4601b209701c0080032008, 0x3591a9b0a4039c18e0870340194092008, 0x290110048014009, 0x7600b, 0x76013, 0x9a01d007803801a80c8048014, 0x5500e805802a8148088014, 0x12a015, 0x3b815c0a6017, 0x12e017, 0xcf40260076018, 0x1a9c0600260080018, 0x6bd358e19806c02e016a09904381580a8018, 0x8003841b80d806802e014009904a02200c0018, 0x22311086601700b504c823c10e018, 0xd806302e014c0a004f826410e018, 0x11883601700b5050026410e018, 0xcc02e014009904b0250110018, 0xcc03541700a004c8258110018, 0xcc03601700a004c8258110018, 0x39c1b00d0064831816a0a90500264128018, 0x492018, 0x184042019, 0x1b380700300042019, 0x3c80e4052019, 0xbc02000f20740340160052019, 0x3c8164092019, 0x2a00bc02000f207103681940b0019, 0x3c81840b2019, 0x1440a104c810003c01c, 0x19ba050826403c01c, 0x19ba04f027003c01c, 0xcdd663403c01c, 0x7601d, 0x7601f, 0xa2021, 0x3841440a103c80e4052022, 0xcf466ec144022, 0x76023, 0x6f5c0e806c0340194088024, 0x3c80e406a029, 0x6f5c0f206c032811006a029, 0x3c80e406e029, 0x26c07903380ec06e029, 0x25c03c8180072029, 0x25c07001e4072029, 0x68542680b403c8194076029, 0x19bb056021c076029, 0x5c01e0080038819409a029, 0x5c015207903881b00c2029, 0x3c81a40ca029, 0x5c82a4112029, 0x5c82a414e029, 0x5c82c4152029, 0x7482e4152029, 0x960152029, 0x1ac8d4d83b01a00bc05802b41480a0043813809802c, 0x2290d606a81a00cd05e02c015a0a9052028010e02c, 0x11083b01780b005702b414802c, 0xd0a679c16202c, 0x4ba02c, 0xd0a679c15c02e, 0x76033, 0xda03d01780b805a8290128034, 0xd20684c168034, 0x4ca034, 0x3c81d40ca035, 0x5a829412a035, 0xd20684c16c036, 0x5e00f207603a01a00b0038, 0x5e010007903a01a00b0038, 0x2a012e03800f2039, 0x172039, 0x7a03b, 0x7e03b, 0x337614006002000c203b, 0xd8581980c803b, 0x36160fe07883b40c803b, 0xcf4821c0ce03b, 0xd603b, 0x3727b0b07482a40e003b, 0x1b650f804001e40ee07403400e003b, 0x3440e203b, 0xe603b, 0xdc983e00f003b, 0xfa03b, 0xfe03b, 0x1b93cf4028810c03b, 0x66e810c03b, 0xcf4030414203b, 0x38414203b, 0x33740c105f82f416a03b, 0x1b93080838418203b, 0x1b9308083c418203b, 0xdb283841a203b, 0x1b9308083c41c203b, 0x6e4c1d603b, 0x1b93d2084041e203b, 0xdc983f81f803b, 0x33cc03b, 0x367203b, 0x36ce03b, 0x6f5b72603b, 0x1a9c0640300090040, 0x26412e09200c0040, 0x4c824808003f41e20e807383801a00c105c02800e0040, 0x88c2000ff07883a01a00c105c02800e0040, 0x8b02000ff07883a01a00c105c02800e0040, 0x1a9c073830010c040, 0x11407002000c105f02e010e040, 0x4001d00c105e02d41520a60520280110040, 0x2000e806082d415a0a90530280110040, 0x4b810007603341820b505682a4140040, 0xe004001820b505682a4140040, 0xe004001fa0c105c02b4140040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0x66ec180040, 0x6904180040, 0x6a68180040, 0x26412e09201c0040, 0x18a045, 0x1ac80788344098048, 0x6904190048, 0x6a68190048, 0x3c81640ae049, 0xdc9852014407903881940c2049, 0x3c210007883901c20cf066832015a0a905002200e004c, 0x3591a9b0d483941a00ad054828010e04c, 0x23007603901a00ce066832011804c, 0xd646a6c19804c, 0x3881b40ca04d, 0x96419a04d, 0x35e9a9b070837c0ac04e, 0xd646a6c19c04e, 0x96419e04f, 0x5480ac053, 0x1af4d6387201d00d0064821c0ac054, 0x35e9ac707083640ac054, 0xd7a6b1c1a8054, 0x3c81d40ca055, 0xd7a6b1c1ac056, 0x1b2059, 0x22d08003841b80d80680248114060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0xd9c6c2c1c0060, 0xdb36c2c1c0060, 0x1b9307c02040e2061, 0x2a011603c81e20e80708304170061, 0xd9c6c2c1c8064, 0x1d40da065, 0x1b0b07301f80f8065, 0x1ca065, 0x1b66d9b83940d4066, 0x36cdb3707503980d4066, 0x1da06d, 0x6d941e40f003f01f00e4070, 0x9742000f107403401600a50500238110070, 0x2000f1074038419a0ad0500238110070, 0x46010007903c41d00e607082b4144070, 0xf804001e20e506802b4152070, 0xd484001e20e706802b4152070, 0xf804001e20ec074038415a070, 0x23007903c41dc0ea0740384160070, 0x7c02000f107603a01a0070, 0xa801e2071, 0x1ea075, 0xd85828c0fc07c, 0x372610107883040fc07c, 0x6bd40fc07c, 0x202081, 0x1a906802c015a0a004f0238110087, 0x1c807883a01ce0d50680324110087, 0x2a4112087, 0x116087, 0x8a41a00b0050025c118087, 0xe806302dc1600a9052026411c087, 0x25c11e087, 0x11083b01780b0056829011e087, 0x2bc11e087, 0x33c11e087, 0x126087, 0x5b826412e087, 0x43a0c6053027c132087, 0xdb03d817c0b805b82a4132087, 0x7201e20e70708324132087, 0x1108278138087, 0x1140278138087, 0x1140304142087, 0x7382a414e087, 0xd403a01ca0b805b82b4152087, 0x37ae1a907802e0152087, 0x1a9074039c1c80d50680324152087, 0x73832418e087, 0x73835c18e087, 0x8881d00e706a8340192087, 0x8881d00e706c0340192087, 0x3900f10738360192087, 0xd403a01700b00548298148088, 0x7201d00d00648318188088, 0x7201d00d8068032418c088, 0x2a4132089, 0x221070833416a0ad04f026412408a, 0x2b413a08d, 0x33415a08d, 0x8b42020ff050027c12c08e, 0x492098, 0x6a01d00b505682a414c099, 0x5c82d4152099, 0x6c8354192099, 0x6c835c192099, 0x708364192099, 0x7083641aa099, 0x6082f415a09d, 0x37417a09d, 0x5f82dc15e09f, 0x7f830417e09f, 0x1a20a1, 0x5a82b41520a5, 0x7282b41520a5, 0x3c41620a9, 0x74839c1920a9, 0x36cdb0b07503a41920a9, 0x4ba0ac, 0x6082f416a0ad, 0x7883b41ca0ad, 0x1820b1, 0x4ca0b4, 0x4041fa0bd, 0x7d81fc0f807b83981b20c7, 0x3a41ce0c7, 0x3c41a20c9, 0x7083641aa0c9, 0x7083741aa0cd, 0x7883bc1ce0cf, 0x1ce0e5, 0x6d9b6160f3, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae12f, 0x37ae135, 0x37ae137, 0x37ae141, 0x37ae149, 0x40a153, 0x37ae155, 0x40816d, 0x37ae171, 0x37ae179, 0x440199, 0x45a199, 0x4381a9, 0x4401a9, 0x4441a9, 0x4521a9, 0x4581a9, 0x4621a9, 0x4421ab, 0x4421ad, 0x4421b5, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4461c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4381c9, 0x4521c9, 0x45a1c9, 0x4461e1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x43a1f7, 0x542259, 0x34259e7, 0x34299e9, 0x3481a15, 0x3535a41, 0x358da9b, 0x3591a9d, 0x35e9ac9, 0x366db0b, 0x36c9b0b, 0x3725b0b, 0x1b9312403c41d00e106c03401820b8038018008003b, 0x4d80f205701f00dc064019, 0x6082e0152086, 0xdb36c2c39210007903c41a00c905802b4144070, 0xd85e7a43500e805c02c015a0a904380ec06c034, 0x685025c08f043819c076029, 0x6c2c1f203b, 0x6c2f4800b403280ec070024, 0x1b0b08083c41900c003280ec070005, 0x6c2c1900c00328184076005, 0x690337413405c82dc15203b, 0x6c2c076028, 0x36160b9054821808003b, 0x6c2c4c824805481c40d006502000ec032005, 0xd85eb1c2000e806482c015a08703801580a803b, 0x36160c105c82a408003b]
def ts : List Step := [⟨0xd8584001a00b905481c008003b,65,0xbd015602b805880b2016c0218009000f017e024c0ab015b02420184031005f028e028c00e81450238031803d814a00bc053803b006a002800dc0a4014901ac03f40aa00150284018c000015900f0015c0380157014402840ae011e0286023c08f815800e802480400153029803240410119012201fc040814b⟩, ⟨0x6c2c1a00b905481c008003b,75,0x9c0700035027201a40158048016a005c02180be02aa022c0ae8090023604680170052005e00c0031006000be00040a2805e01f6005007780b9029c00dc07e8154002a0508031800000f001d00a4014900ec01a80a380a301ac031c02b807002ae0288050815c023c050c047811f012405600400153011805300a5007b02b203240410119012201fc040814b⟩, ⟨0x36160b905481c008003b,31,0x2f80ab008a022805780648081010401fc048014b02320244000015900f0015c0380157014402840ae011e0286023c08f809202b002000a9814c⟩, ⟨0x1b0b05c82a408003b,40,0x620020037006d02b4057c01b80fb01fa055000a805e00f0015c0380157014402840ae000002b201d003a806a0286023c0a4014901ac0208040811e023e02480400153029805080318158⟩, ⟨0x1b0b06002a40e206502000ec032005,35,0x3cc0850107012605500098044024202000a9801501b403b0069016001d402600a4014901ac03100410081003a0508031815800ce0514051001b023802480a6008f⟩, ⟨0x1b0b06002d41520710328100076005,59,0x2b807b8127015e00ec01c005500da02d805480250048007804a00bf01260558089810b01f8024404601210100054c034001b01b6038807600d202c003a804c01480292035806200820102051c051801d0284018c0ac011c01240530020804a006c05840a2014501440284027004d⟩, ⟨0xd8583001520710328100076005,14,0x2a015400d805880510143011e02000a9814c002a05080318158⟩, ⟨0xd200a80258100076039c1820a9050021c08003b01b00d0030005,22,0x1400df0226038c09b0134013600d804e810d020e00740a2006c00e005140a1808f0002043c06d00ea⟩, ⟨0xd8582a40e206502000ec072005,47,0x54400c80360200003408500ae014e05180b200c800b8022002800aa00ba030003980580088015002b00520292035806a0121024a02000a980c401040204034001b0238043c076014f02c603480a1006302b00580049014c⟩, ⟨0x37afb93d6469044c825c07c039c1520a203c81c40ca04001c00a4030005,21,0xba001a042803900ae014e030c02e00aa00ba030004a004102420494093005e01a405080318146⟩, ⟨0x37262a00bc03e00f207103681940c2019,3,0x11c02400c0⟩, ⟨0x36160e807383401920c105c0298132088043818008003b,23,0x3a008180e40178027c09d0139027804d407a80f10200022005f8091029803b8024804d01a80208040804e⟩, ⟨0x1b0bd2089901520710328100076005,36,0x2ce01740b4010a01f6029c0ad001302cc052406b00d402420494093014200c60178040015302b001f8034001b023802480a600da01d4053c0b18160018802080408165⟩, ⟨0x1bd7dc9e9041f00e706682a414407903a01c40d006503080e0030005,9,0xc021402e80538072015403000908126⟩, ⟨0xd85e9041520710328100076005,58,0x1c81010006013002d809c022c022004300bf02d402b805780c8016e015400500080008002c019803100dc04400368169028e0518026804e00ea01a8048814901ac035008f00c40104020402f008002a600540a1006302b001f8034001b023802480a600da029e058c0b00165⟩, ⟨0x1b0b12e034018c0c105a82b41520a004c81940c004001d80e0048018,35,0x37007c003d01ce00cc09400e4006204dc0998136026801b804e806d0110025005f807500d4024408f00920100054c0a6010f01b403a80a78160018802080408041⟩, ⟨0x36179e806082d415a0a9038819408003b01c00b0048018,52,0x15a00f007c80b3017402b803200720150030c064005c01540174060016c006c052406b00d40242049409300c500bc02000a9807e00d00214086810b0118024408980f3020e036807600d20284018c0ac0092029803a80a78160021e03100410081⟩, ⟨0x6e4c2f017007c02a40f20710328184052019,4,0x2ce01740a10063⟩, ⟨0x6c2c1520710328100076005,63,0x34c0358053006600440578007015c00800328131026004bc09b0134013a022005f816e0150004c0b6810b01e604340838085003a05100aa014502d6059407500ec01b4053c087816301a4006c03f009102920358046011c02420494093009202c00310041008100bc02000a9814c002a05080318158⟩, ⟨0x3591a9b0a404001e20e807082b414008804381e40e006502480a4032005,7,0x32c07080ae01640048007805e⟩, ⟨0x36160c105682a40ca06002000ec032005,43,0x2dc06c801402a005a00538170028e05180aa009b0292035806a0121012400540a1006300f8042402201580100054c0450086011602fc064816f0232024403f814b02980368075014f02c003100410081⟩, ⟨0xd85eb1c1d00c906082e014c08804381c00ca06002000ec032005,21,0x115016e053400a00fb02d00358049008002a6053006200c90104046403f8081011402fc048814b⟩, ⟨0x1b0b06082a40ca06002000ec032005,69,0xbb005804fc01480d000fa045802780e1022e02dc0570023016400380090046001e00b400f00a702e4051c0a301450030016c0b880ea01b4038806d814f02920358046011a02380484049002e00a400bc01801600002031002f00150284018c03e01090088056004001530114022c05f80c902de020808c809100fe02040a5814c⟩, ⟨0xd8582a40ca06002000ec032005,39,0x3cc0670107003a05500a280ea01b4028804c01730116022805f81480292035808e009202c0031000a814200c601f008480c902de020808c809100fe02040a5804402b002000a9814c⟩, ⟨0xd85830015206502000ec032005,49,0xb8008a02dc06b80ed019c03cc083801d0228051c0aa014501d403680ab00a3014402600a4014901ac0470093009202c00314062005e002a0508031807c021203240b780820232024403f8081029601100ac004802e802000a9814c⟩, ⟨0x1b0b08003401700ad054821c0e006503080ec032005,65,0x34017200c801500ff00e2002400e00b8014a02dc02600f401b203c8028815001dc051c0a200a7028c01680aa010701e60338026804e01ac035008d011e024604980170052005e00c002f00150284018c03e010901920464048807f0296011000801580242024802100480100054c0a600da01d403100410081⟩, ⟨0x37ae07c03c81c00d006502c01540700240100064010005,16,0x244049005a0034000a00c8015007100a60008004801f017004680918126⟩, ⟨0xd85834015206502000ec032005,53,0x87013e028009a80f0016e051c053814600b4051404280180032016c0bb00d602380478062007c002004840a78160011205d406480820232024403f814b02ee01200210174008805bc00a814200c60178017015800a400bc018008002a602480a60081⟩, ⟨0x6c2c15206502000ec032005,37,0x9b003a05500a280a7022804180bc00ea01b402240a78175002005d0022011c02420248040015302c0031000a814200c6056006480820232024403f8081029601f00b7814c⟩, ⟨0x1b0b06883041520650240100076005,37,0x1100136029000e8068028a005805380a601140450083014901ac0470049014200c6056003e004102f20224064816f0232024403f814b02980368075014f02c003100410081⟩, ⟨0x3617a4005a0194076024,9,0x5400d805500a1808f0100054c0a60158⟩, ⟨0x1b0b06082b41520650240100076005,55,0xf4019812801bc001804b80ca00d002380520095014a039807a015001dc029c0bd8036010a051002d0110020e03cc06700d4023c02480400153002a0508031815800f804240208179011203240b78119012201fc0a5814c01b403a80a7816001880208040817a⟩, ⟨0xd85eb1c4b80e0068032418c0b505482941400990328100076005,27,0x3f805b8040001401bc018806e00da0164052007500d4035808f00920100054c0a600c40104020400a814200c605600208179⟩, ⟨0x15003c81e20e807383841920c105c026410e061,3,0x4ec07300c1⟩, ⟨0xd8583041520650308100076005,52,0x13204d4043812c02560268079817d02fc03b80a380a7028c01680a28036010a006000c805b021805f00bd00ea01b402240a7811c023c0508031815802c0031003e0109019205bc041011900fe02040a58179004c02440400153024202480a6007b⟩, ⟨0x6c2c1520650308100076005,48,0x74036009400e4025604b4094812a01f80074024811401dc05ec0a280ea01b400dc0ab00a2013005fc026804e0290052406b00d4023802480b000c4002a0508031815800f8053008480c902de020808c809100fe02040a58179⟩, ⟨0x3617a40080034015207003280ec030005,26,0x7e00ea019c00d8041801d028805ec0a280d40238024806200150284018c0ac00c901040464048807f0102052c03e014c⟩, ⟨0x6c2f58e0d905601940c004001d8090030005,25,0xa016e00c4037010100da00d802c00940032043003a806a01ac0208040811e012402000a9814c02b0010405f8091⟩, ⟨0x36160a90328100076005,45,0xcb01c202b80590022003405f00c100ba01b405340a78147014405180c0808b010c022805f8180008205e403e00c902de005402f007f029203580410081029604640488121012402000a9814c0284018c0ac0160⟩, ⟨0x6c2c4501c0080030415a0a9050019c08003b,18,0x82804b00a20238081007a013c027c04c814f009a0138029014c01a802080408160⟩, ⟨0x1b0b07883a01c20ad054819008003b,36,0x1d601c004200a2014206100970138027c0330067808b010c050c04780d40104020408c809102c0046002b8078023e02480400153029803480a1006302b004380610090⟩, ⟨0x3500e807283001700ad0548100076036,7,0x3ac0380084014402840a1808f⟩, ⟨0x361610007883a01a00ad054819008003b,23,0x3a40c2014f030c04b809c013e028003340b000c20120015c03c011f012402000a9814c01a405080318158⟩, ⟨0x36160f1074034015a0a902000ec030005,69,0x66020800180728111006604480470021007e00f407d003e01b003740580128028204c80718152015804b4094812a009203d80420070028a061801b80a300ee023406a80d7030e02f80c2810e021001340270143011e05200a480d601a80208040811d0240018c0b001180184024002b80780306047c04901580100054c0a60109⟩, ⟨0x1b0b11184001e20e806803041700a0038019008003b,4,0xf2034404b013d⟩]
def os : List (Nat × Nat) := [(349,0xd8584001a00b905481c008003b), (350,0x6c2c1a00b905481c008003b), (351,0x36160b905481c008003b), (352,0x1b0b05c82a408003b), (353,0x1b0b06002a40e206502000ec032005), (354,0x1b0b06002d41520710328100076005), (355,0xd8583001520710328100076005), (356,0xd200a80258100076039c1820a9050021c08003b01b00d0030005), (357,0xd8582a40e206502000ec072005), (358,0x37afb93d6469044c825c07c039c1520a203c81c40ca04001c00a4030005), (359,0x37262a00bc03e00f207103681940c2019), (360,0x36160e807383401920c105c0298132088043818008003b), (361,0x1b0bd2089901520710328100076005), (362,0x1bd7dc9e9041f00e706682a414407903a01c40d006503080e0030005), (363,0xd85e9041520710328100076005), (364,0x1b0b12e034018c0c105a82b41520a004c81940c004001d80e0048018), (365,0x36179e806082d415a0a9038819408003b01c00b0048018), (366,0x6e4c2f017007c02a40f20710328184052019), (367,0x6c2c1520710328100076005), (368,0x3591a9b0a404001e20e807082b414008804381e40e006502480a4032005), (369,0x36160c105682a40ca06002000ec032005), (370,0xd85eb1c1d00c906082e014c08804381c00ca06002000ec032005), (371,0x1b0b06082a40ca06002000ec032005), (372,0xd8582a40ca06002000ec032005), (373,0xd85830015206502000ec032005), (374,0x1b0b08003401700ad054821c0e006503080ec032005), (375,0x37ae07c03c81c00d006502c01540700240100064010005), (376,0xd85834015206502000ec032005), (377,0x6c2c15206502000ec032005), (378,0x1b0b06883041520650240100076005), (379,0x3617a4005a0194076024), (380,0x1b0b06082b41520650240100076005), (381,0xd85eb1c4b80e0068032418c0b505482941400990328100076005), (382,0x15003c81e20e807383841920c105c026410e061), (383,0xd8583041520650308100076005), (384,0x6c2c1520650308100076005), (385,0x3617a40080034015207003280ec030005), (386,0x6c2f58e0d905601940c004001d8090030005), (387,0x36160a90328100076005), (388,0x6c2c4501c0080030415a0a9050019c08003b), (389,0x1b0b07883a01c20ad054819008003b), (390,0x3500e807283001700ad0548100076036), (391,0x361610007883a01a00ad054819008003b), (392,0x36160f1074034015a0a902000ec030005), (393,0x1b0b11184001e20e806803041700a0038019008003b)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 349 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x28114009ec4dd26a93409624ab25012708e646e21c0ff47ce3cd1790ac456023311388282fc17c0bd852c28e1450a084f026a13209804b024811908483f81f40f907783981a40b205882b41500a2050825012008f046823010c08504081fc0ea06e0348198052025 else (if page<2 then 0x60cb06182cc14609303d804c015fdaf8d7c4b725b8ad15686b04575ab91594ac6548a98542c9624b0255527693448aa44d22290f484a3b51d28da45722a113a89743ca1e10e286f3c09d3ce9472438919e8c786113079834c145ea2f31748afe5712ad9564a4a511 else 0x83541a60910468093ee9f18f857bb3dc1ebef537803b65d38e9373d3989c76e1f709b729b70da46d13649ae4ce9674339d9caccf666b31197ccbd65532a594eca164c325d92ac9263db13989ac4c625b121884c3f61eb0ed86ac3461930b1856c24611b07d83cc1c)) else (if page<4 then 0xa9554a6a1d50ca7a50b682b4059ebcf227713af9cecdba6d53679b1cd826a73509a7cd2667d334999ccc264f32198ccc4261d30a9844c165fb2f19774baa5cd2da94049ba4d126691e48923d51c28d9c66e3351978c0c6022d716088043fe1f90f9879439a14b084 else (if page<5 then 0xd0067ff3fd9e6cd766b735599dcce666f335999ccc661730196ecb4659b2cb964cb1e58b2c3955ca964fb255918c78e39b1a58bfc53627f12588bc3f61af09f807bd7de76efd77cbb65daee216b1b50da06ce766fb2cd962c675ebaf55656ae1569aa9d53aa5d52b else 0x1d73eb975c7adfd6eeb1756bab3d57e9bf433967c53d746b33585a42d20e903477a39d1c68db46ba33d19688b411a01))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 13, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6728 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 333) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6728 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6728) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (i-0) := by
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
theorem origin3Pg333 : ∀ k : Fin 2, 6832 ≤ seedRef (333+k.val) ∧ seedRef (333+k.val) < 6884 ∧ seedMask (333+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (333+k.val)-6832) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 333 ≤ i) (hi : i < 335) : 6832 ≤ seedRef (i) ∧ seedRef (i) < 6884 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-6832) := by
  have h := origin3Pg333 ⟨i-333,by omega⟩
  rw [show 333+(i-333)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6832 ≤ i) (hi : i < 6884) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh3) (i-6832) := by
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
  simpa only [show 6832+(i-6832)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt3 (i-6832) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg335 : ∀ k : Fin 1, 6884 ≤ seedRef (335+k.val) ∧ seedRef (335+k.val) < 6945 ∧ seedMask (335+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (335+k.val)-6884) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 335 ≤ i) (hi : i < 336) : 6884 ≤ seedRef (i) ∧ seedRef (i) < 6945 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-6884) := by
  have h := origin4Pg335 ⟨i-335,by omega⟩
  rw [show 335+(i-335)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6884 ≤ i) (hi : i < 6945) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh4) (i-6884) := by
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
theorem origin10Pg336 : ∀ k : Fin 1, 7231 ≤ seedRef (336+k.val) ∧ seedRef (336+k.val) < 7316 ∧ seedMask (336+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (336+k.val)-7231) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 336 ≤ i) (hi : i < 337) : 7231 ≤ seedRef (i) ∧ seedRef (i) < 7316 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (i)-7231) := by
  have h := origin10Pg336 ⟨i-336,by omega⟩
  rw [show 336+(i-336)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 7231 ≤ i) (hi : i < 7316) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10) (i-7231) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 7231+(i-7231)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt10 (i-7231) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg337 : ∀ k : Fin 1, 7316 ≤ seedRef (337+k.val) ∧ seedRef (337+k.val) < 7360 ∧ seedMask (337+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh11) (seedRef (337+k.val)-7316) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 337 ≤ i) (hi : i < 338) : 7316 ≤ seedRef (i) ∧ seedRef (i) < 7360 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh11) (seedRef (i)-7316) := by
  have h := origin11Pg337 ⟨i-337,by omega⟩
  rw [show 337+(i-337)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 7316 ≤ i) (hi : i < 7360) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh11) (i-7316) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  simpa only [show 7316+(i-7316)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt11 (i-7316) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg338 : ∀ k : Fin 1, 7408 ≤ seedRef (338+k.val) ∧ seedRef (338+k.val) < 7455 ∧ seedMask (338+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh13) (seedRef (338+k.val)-7408) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 338 ≤ i) (hi : i < 339) : 7408 ≤ seedRef (i) ∧ seedRef (i) < 7455 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh13) (seedRef (i)-7408) := by
  have h := origin13Pg338 ⟨i-338,by omega⟩
  rw [show 338+(i-338)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 7408 ≤ i) (hi : i < 7455) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh13) (i-7408) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  simpa only [show 7408+(i-7408)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt13 (i-7408) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg339 : ∀ k : Fin 1, 7455 ≤ seedRef (339+k.val) ∧ seedRef (339+k.val) < 7495 ∧ seedMask (339+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh14) (seedRef (339+k.val)-7455) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 339 ≤ i) (hi : i < 340) : 7455 ≤ seedRef (i) ∧ seedRef (i) < 7495 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh14) (seedRef (i)-7455) := by
  have h := origin14Pg339 ⟨i-339,by omega⟩
  rw [show 339+(i-339)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 7455 ≤ i) (hi : i < 7495) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh14) (i-7455) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
  simpa only [show 7455+(i-7455)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt14 (i-7455) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg340 : ∀ k : Fin 9, 7495 ≤ seedRef (340+k.val) ∧ seedRef (340+k.val) < 7540 ∧ seedMask (340+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh15) (seedRef (340+k.val)-7495) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 340 ≤ i) (hi : i < 349) : 7495 ≤ seedRef (i) ∧ seedRef (i) < 7540 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh15) (seedRef (i)-7495) := by
  have h := origin15Pg340 ⟨i-340,by omega⟩
  rw [show 340+(i-340)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 7495 ≤ i) (hi : i < 7540) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh15) (i-7495) := by
  simpa only [show 7495+(i-7495)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt15 (i-7495) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7540, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State15) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs337 : i < 337
  · by_cases hs335 : i < 335
    · by_cases hs333 : i < 333
      · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin0Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs336 : i < 336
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
  · by_cases hs339 : i < 339
    · by_cases hs338 : i < 338
      · obtain ⟨lo,hi,eq⟩ := origin11Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin11Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin13Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin13Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs340 : i < 340
      · obtain ⟨lo,hi,eq⟩ := origin14Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin14Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin15Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin15Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 45 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh16) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 45, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh16]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State16]
  by_cases h : i<7540
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7540 < 45 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7540) hj
    change Sat f (wantedMask (i-7540))
    rw [q]
    exact outGood f good _ hj
